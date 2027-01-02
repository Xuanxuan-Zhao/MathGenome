import Mathlib.Analysis.Calculus.LagrangeMultipliers
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Extension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCrossingChart
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCancelScalar

noncomputable section
namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set Filter Topology QuadraticData
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C}
  {a b c : ℝ} {k q : ℕ}

namespace Piece
variable (P : Piece H a b k q)

def corePoint (x : Disk k) : block k q P.size :=
  ⟨(x.val,0), by
    have h := pow_le_pow_left₀ (norm_nonneg x.val) x.property 2
    simp only [block, mem_ofPred_eq, f, r, norm_zero, mem_Icc]
    have := P.pos
    constructor
    · constructor <;> nlinarith [sq_nonneg ‖x.val‖]
    · nlinarith⟩

def cocorePoint (x : Disk q) : block k q P.size :=
  ⟨(0,x.val), by
    have h := pow_le_pow_left₀ (norm_nonneg x.val) x.property 2
    simp only [block, mem_ofPred_eq, f, r, norm_zero, mem_Icc]
    have := P.pos
    constructor
    · constructor <;> nlinarith [sq_nonneg ‖x.val‖]
    · nlinarith⟩

def coreDisk (x : Disk k) := P.inner (P.corePoint x)
def cocoreDisk (x : Disk q) := P.inner (P.cocorePoint x)

theorem coreTime (x : Disk k) :
    H.h (P.coreDisk x) = a + (b-a)*((1-‖x.val‖^2)/2) := by
  rw [coreDisk, P.time]
  simp only [f,corePoint,norm_zero]
  ring

theorem cocoreTime (x : Disk q) :
    H.h (P.cocoreDisk x) = a + (b-a)*((1+‖x.val‖^2)/2) := by
  rw [cocoreDisk, P.time]
  simp only [f,cocorePoint,norm_zero]
  ring

theorem coreBoundary (x : Disk k) (hx : ‖x.val‖ = 1) :
    P.coreDisk x = P.foot (⟨x.val,hx⟩, Crossing.disk 0) := by
  obtain ⟨z,hz,e⟩ := P.low (⟨x.val,hx⟩, Crossing.disk 0)
  rw [← e, coreDisk]
  apply congrArg P.inner
  apply Subtype.ext
  rw [hz]
  simp [corePoint,QuadraticData.bottom,Crossing.disk]

theorem cocoreBoundary (x : Disk q) (hx : ‖x.val‖ = 1) :
    P.cocoreDisk x = P.free (⟨x.val,hx⟩, Crossing.disk 0) := by
  obtain ⟨z,hz,e⟩ := P.high (⟨x.val,hx⟩, Crossing.disk 0)
  rw [← e, cocoreDisk]
  apply congrArg P.inner
  apply Subtype.ext
  rw [hz]
  simp [cocorePoint,QuadraticData.bottom,Crossing.disk]

theorem coreEmbedding : IsEmbedding P.coreDisk := by
  apply P.emb.comp (f := P.corePoint)
  exact IsEmbedding.of_comp (g := Subtype.val) (by unfold corePoint; fun_prop)
    continuous_subtype_val (IsEmbedding.of_comp (g := Prod.fst)
      (by unfold corePoint; fun_prop) continuous_fst IsEmbedding.subtypeVal)

theorem cocoreEmbedding : IsEmbedding P.cocoreDisk := by
  apply P.emb.comp (f := P.cocorePoint)
  exact IsEmbedding.of_comp (g := Subtype.val) (by unfold cocorePoint; fun_prop)
    continuous_subtype_val (IsEmbedding.of_comp (g := Prod.snd)
      (by unfold cocorePoint; fun_prop) continuous_snd IsEmbedding.subtypeVal)

end Piece

namespace Cancellation
variable (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q)

theorem crossingBoundary (x : Disk (q+1)) (y : Disk (k+1))
    (e : P.cocoreDisk x = Q.coreDisk y) :
    ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 := by
  have ex := pow_le_pow_left₀ (norm_nonneg x.val) x.property 2
  have ey := pow_le_pow_left₀ (norm_nonneg y.val) y.property 2
  have h := congrArg H.h e
  rw [P.cocoreTime,Q.coreTime] at h
  have hx : 0 ≤ (b-a)*(1-‖x.val‖^2) :=
    mul_nonneg (sub_nonneg.mpr P.interval.2.1.le) (by linarith)
  have hy : 0 ≤ (c-b)*(1-‖y.val‖^2) :=
    mul_nonneg (sub_nonneg.mpr Q.interval.2.1.le) (by linarith)
  constructor
  · have h1 := (mul_eq_zero.mp (show (b-a)*(1-‖x.val‖^2) = 0 by linarith)).resolve_left
      (sub_pos.mpr P.interval.2.1).ne'
    nlinarith [norm_nonneg x.val]
  · have h1 := (mul_eq_zero.mp (show (c-b)*(1-‖y.val‖^2) = 0 by linarith)).resolve_left
      (sub_pos.mpr Q.interval.2.1).ne'
    nlinarith [norm_nonneg y.val]

def edge {n : ℕ} (x : Sphere n) : Disk n := ⟨x.val,x.property.le⟩

theorem uniqueCrossing (ho : Once P Q) :
    ∃ v : Sphere (q+1), ∃ t : Sphere (k+1),
      ∀ x y, P.cocoreDisk x = Q.coreDisk y ↔ x = edge v ∧ y = edge t := by
  obtain ⟨e,_,unique,_⟩ := ho
  obtain ⟨v,hv⟩ := (unique (e.symm 0)).2 rfl
  refine ⟨v,e.symm 0,fun x y => ⟨fun he => ?_,?_⟩⟩
  · obtain ⟨hx,hy⟩ := crossingBoundary P Q x y he
    rw [P.cocoreBoundary x hx,Q.coreBoundary y hy] at he
    have ht := (unique ⟨y.val,hy⟩).1 ⟨_,he⟩
    rw [ht,← hv] at he
    exact ⟨Subtype.ext (congrArg (fun z => z.1.val) (P.right.1.injective he)),
      Subtype.ext (congrArg (fun z : Sphere (k+1) => z.val) ht)⟩
  · rintro ⟨rfl,rfl⟩
    rw [P.cocoreBoundary (edge v) v.property,Q.coreBoundary (edge (e.symm 0)) (e.symm 0).property]
    exact hv

def disks : Set C.W.X := range P.cocoreDisk ∪ range Q.coreDisk

private theorem diskCompact (n : ℕ) : CompactSpace (Disk n) := by
  apply isCompact_iff_compactSpace.mp
  have h := isCompact_closedBall (0 : V n) 1
  simp only [Metric.closedBall,dist_zero_right] at h
  exact h

theorem disksCompact : IsCompact (disks P Q) := by
  let := diskCompact (q+1)
  let := diskCompact (k+1)
  exact (isCompact_range P.cocoreEmbedding.continuous).union
    (isCompact_range Q.coreEmbedding.continuous)

theorem disksInterior : disks P Q ⊆ H.h ⁻¹' Ioo a c := by
  have hab := P.interval.2.1
  have hbc := Q.interval.2.1
  rintro z (⟨x,rfl⟩|⟨y,rfl⟩)
  · change H.h _ ∈ Ioo a c
    rw [P.cocoreTime]
    have h := pow_le_pow_left₀ (norm_nonneg x.val) x.property 2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg ‖x.val‖)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le)
        (show 0 ≤ 1-‖x.val‖^2 by linarith)]
  · change H.h _ ∈ Ioo a c
    rw [Q.coreTime]
    have h := pow_le_pow_left₀ (norm_nonneg y.val) y.property 2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hbc.le)
        (show 0 ≤ 1-‖y.val‖^2 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hbc.le) (sq_nonneg ‖y.val‖)]

theorem criticalInDisks (x : C.W.X) (hx : x ∈ slab H.h a c)
    (h : IsCritical C.W.smooth H.h x) : x ∈ disks P Q := by
  rcases le_total (H.h x) b with hxb|hbx
  · obtain ⟨z,hz,_,uniq⟩ := P.critical
    rw [(uniq x ⟨hx.1,hxb⟩).mp h]
    left
    exact ⟨⟨0,by simp⟩,congrArg P.inner (Subtype.ext hz.symm)⟩
  · obtain ⟨z,hz,_,uniq⟩ := Q.critical
    rw [(uniq x ⟨hbx,hx.2⟩).mp h]
    right
    exact ⟨⟨0,by simp⟩,congrArg Q.inner (Subtype.ext hz.symm)⟩

open Crossing Surgery.CrossingProof
set_option maxHeartbeats 800000 in
theorem normalCoordinates (ho : Once P Q) :
    ∃ e : Coordinates k, Chart e ∧
      (∀ t, (∃ v, P.free (v,Crossing.disk 0) = Q.foot (t,Crossing.disk 0)) ↔ t = e.symm 0) ∧
      ∀ᶠ u in 𝓝 (0 : V k), ∃ v, P.free (v,Crossing.disk u) =
        Q.foot (e.symm u,Crossing.disk 0) := by
  classical
  obtain ⟨e,he,unique,X,hX,hs⟩ := ho
  obtain ⟨v,hv⟩ := (unique (e.symm 0)).2 rfl
  obtain ⟨p,hp,ep⟩ := hX.self_of_nhds
  have x0 : X 0 = 0 := by
    rw [ep,P.right.1.injective (hp.trans hv.symm)]
    exact disk_zero
  let A := {u | ∃ p, P.free p = Q.foot (e.symm u,Crossing.disk 0) ∧ X u = p.2.val}
  have ha : A ∈ 𝓝 (0 : V k) := hX
  obtain ⟨g,hg,eg⟩ := fromTests A (mem_of_mem_nhds ha) X (by
    intro n S l y hy hl h
    have ht : Tendsto l (𝓝 y) (𝓝 0) := by simpa only [hy] using h.cont.tendsto
    have hc : ContinuousAt (e.symm ∘ l) y :=
      (show ContinuousAt e.symm (l y) by rw [hy]; exact e.continuousAt_symm he.1).comp h.cont
    have hm : (e.symm ∘ l) y ∈ e.source := by
      rw [Function.comp_apply,hy]; exact e.map_target he.1
    have hu : Germ y (fun t => (e.symm (l t)).val) :=
      (he.2 _ y hc hm).mpr (h.replace
        ((ht.eventually (e.open_target.eventually_mem he.1)).mono fun _ hz => (e.right_inv hz).symm))
    have hz : Germ y (fun _ => (Crossing.disk (0 : V q)).val) :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => _,contDiffOn_const,EventuallyEq.rfl⟩
    let j := fun t => (e.symm (l t),Crossing.disk (0 : V q))
    have hj := (Q.left.2.2 _ n S j y rfl).mp (hu.pair hz)
    choose w hw using (show ∀ t, ∃ p, P.free p = Q.foot (j t) ∧ X (l t) = p.2.val from hl)
    have eq : Q.foot ∘ j = P.free ∘ w := funext fun t => (hw t).1.symm
    rw [eq] at hj
    have hw' : Germ y (fun t => ((w t).1.val,(w t).2.val)) :=
      (P.right.2.2 _ n S w y rfl).mpr hj
    exact hw'.snd.replace (Eventually.of_forall fun t => (hw t).2.symm))
  have eq : g =ᶠ[𝓝 0] X := (eg.and hX).mono fun _ h => h.1 h.2
  have inj : Function.Injective (fderiv ℝ g 0) := by
    rw [eq.fderiv_eq]
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ X 0).toLinearMap)).mpr hs
  obtain ⟨i,hi,ei,_,inv⟩ := normalChart he (eq.eq_of_nhds.trans x0) hg inj
  refine ⟨i,hi,by rw [ei]; exact unique,?_⟩
  have ht : Tendsto (fun u => e (i.symm u)) (𝓝 0) (𝓝 0) := by
    have h := (e.continuousAt (show i.symm 0 ∈ e.source by rw [ei]; exact e.map_target he.1)).comp
      (i.continuousAt_symm hi.1)
    have hh := h.tendsto
    simp only [Function.comp_apply,ei,e.right_inv he.1] at hh
    exact hh
  filter_upwards [inv,ht.eventually hX,ht.eventually eq] with u hu hx heq
  obtain ⟨w,hw,ew⟩ := hx
  have ew' : u = w.2.val := hu.2.symm.trans (heq.trans ew)
  refine ⟨w.1,?_⟩
  rw [hu.1,← hw]
  have hh : Crossing.disk u = w.2 := by
    rw [ew']
    simp [Crossing.disk,w.2.property]
  rw [hh]

/-- No other branches of the attaching sphere enter a sufficiently thin
normal disk about the belt. The radius is uniform over the entire belt. -/
theorem thinCrossing (ho : Once P Q) :
    ∃ e : Coordinates k, Chart e ∧
      ∀ᶠ u in 𝓝 (0 : V k), ∀ t,
        (∃ v, P.free (v,Crossing.disk u) = Q.foot (t,Crossing.disk 0)) ↔ t = e.symm u := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Sphere (k+1)) := Surgery.Radial.sphereCompact
  let := diskCompact k
  obtain ⟨e,he,unique,hcross⟩ := normalCoordinates P Q ho
  obtain ⟨U,hU,hoU,h0⟩ := mem_nhds_iff.mp (show {u | ∃ v, P.free (v,Crossing.disk u) =
    Q.foot (e.symm u,Crossing.disk 0)} ∩ {u : V k | ‖u‖ < 1} ∈ 𝓝 (0 : V k) from
      inter_mem hcross ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)))
  let T := e.source ∩ e ⁻¹' U
  have ht : IsOpen T := e.isOpen_inter_preimage hoU
  have ht0 : e.symm 0 ∈ T := ⟨e.map_target he.1,by
    change e (e.symm 0) ∈ U
    rwa [e.right_inv he.1]⟩
  let D := Wall (q+1) k × Sphere (k+1)
  let B : Set D := {z | P.free z.1 = Q.foot (z.2,Crossing.disk 0)} ∩ Prod.snd ⁻¹' Tᶜ
  have hb : IsCompact B := ((isClosed_eq (P.right.1.continuous.comp continuous_fst)
    (Q.left.1.continuous.comp (continuous_snd.prodMk continuous_const))).inter
      (ht.isClosed_compl.preimage continuous_snd)).isCompact
  let proj := fun z : D => z.1.2.val
  have hc := (hb.image (show Continuous proj by unfold proj; fun_prop)).isClosed
  have hnot : (0 : V k) ∉ proj '' B := by
    rintro ⟨⟨⟨v,w⟩,t⟩,⟨heq,hn⟩,hw⟩
    have ew : w = Crossing.disk 0 := Subtype.ext (hw.trans disk_zero.symm)
    change P.free (v,w) = Q.foot (t,Crossing.disk 0) at heq
    rw [ew] at heq
    exact hn (((unique t).1 ⟨v,heq⟩).symm ▸ ht0 : t ∈ T)
  refine ⟨e,he,?_⟩
  filter_upwards [hc.isOpen_compl.eventually_mem hnot,disk_near,hcross] with u hu hd h t
  refine ⟨?_,fun ht => ht.symm ▸ h⟩
  rintro ⟨v,hv⟩
  have hm : t ∈ T := by
    by_contra hn
    exact hu ⟨((v,Crossing.disk u),t),⟨hv,hn⟩,hd⟩
  obtain ⟨⟨w,hw⟩,hlt⟩ := hU hm.2
  rw [e.left_inv hm.1] at hw
  have eq := congrArg (fun p => p.2.val) (P.right.1.injective (hw.trans hv.symm))
  have hh : e t = u := by
    change ‖e t‖ < 1 at hlt
    change (Crossing.disk (e t)).val = (Crossing.disk u).val at eq
    rw [hd] at eq
    simpa [Crossing.disk,hlt.le] using eq
  rw [← hh,e.left_inv hm.1]

/-- Local data for a surgery on the scalar function. Nondegeneracy and
separation outside the compact set will follow from the old height. -/
structure Change (H : Height C) (a c : ℝ) where
  support : Set C.W.X
  compact : IsCompact support
  inside : MapsTo H.h support (Ioo a c)
  g : C.W.X → ℝ
  smooth : IsSmoothReal C.W.smooth g
  same : EqOn g H.h supportᶜ
  values : MapsTo g support (Ioo a c)
  nonsingular : ∀ x ∈ support, ¬IsCritical C.W.smooth g x

namespace Change
variable (D : Change H a c)

theorem sameLevel {t : ℝ} (ht : t ∉ Ioo a c) : level D.g t = level H.h t := by
  ext x
  change D.g x = t ↔ H.h x = t
  by_cases hx : x ∈ D.support
  · exact iff_of_false (fun e => ht (e ▸ D.values hx)) (fun e => ht (e ▸ D.inside hx))
  rw [D.same hx]

theorem sameSlab : slab D.g a c = slab H.h a c := by
  ext x
  change D.g x ∈ Icc a c ↔ H.h x ∈ Icc a c
  by_cases hx : x ∈ D.support
  · exact iff_of_true (Ioo_subset_Icc_self (D.values hx)) (Ioo_subset_Icc_self (D.inside hx))
  rw [D.same hx]

theorem germ {x} (hx : x ∉ D.support) : D.g =ᶠ[𝓝 x] H.h := by
  let := C.W.smooth.topologicalManifold.hausdorff
  filter_upwards [D.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact D.same hy

theorem oldCritical {x} (hx : IsCritical C.W.smooth D.g x) :
    x ∉ D.support ∧ IsCritical C.W.smooth H.h x := by
  have h : x ∉ D.support := fun m => D.nonsingular x m hx
  obtain ⟨e,g,⟨he,hm,U,ho,hu,hg,eq⟩,hz⟩ := hx
  exact ⟨h,e,g,⟨he,hm,U,ho,hu,hg,eq.trans (D.germ h)⟩,hz⟩

theorem isMorse : IsMorse C.W.smooth D.g := by
  refine ⟨D.smooth,fun x hx => ?_⟩
  obtain ⟨h,old⟩ := D.oldCritical hx
  obtain ⟨e,g,T,⟨⟨⟨he,hm,U,ho,hu,hg,eq⟩,hz⟩,ht⟩,hn⟩ := H.morse.2 x old
  exact ⟨e,g,T,⟨⟨⟨he,hm,U,ho,hu,hg,eq.trans (D.germ h).symm⟩,hz⟩,ht⟩,hn⟩

/-- Conditions on the extended flow along unchanged germs and marked collars. -/
structure Extension (D : Change H a c) where
  flow : Flow C D.g
  localEq : ∀ x ∉ D.support, ∀ᶠ t in 𝓝 (H.h x), flow.move x t = H.flow.move x t
  width : Radius
  small : width.val ≤ H.width.val
  left : ∀ x (s : Ico (0:ℝ) C.left.width), s.val < width.val →
    C.left.j (x,s) ∉ D.support ∧ flow.move (C.lo x) s.val = H.flow.move (C.lo x) s.val
  right : ∀ x (s : Ico (0:ℝ) C.right.width), s.val < width.val →
    C.right.j (x,s) ∉ D.support ∧ flow.move (C.hi x) (1-s.val) = H.flow.move (C.hi x) (1-s.val)
  side : ∀ p : C.S.X × Radius, p.2.val < width.val → ∀ t : unitInterval,
    C.side (p,t) ∉ D.support ∧ ∀ s : unitInterval,
      flow.move (C.side (p,t)) s.val = H.flow.move (C.side (p,t)) s.val

def height (F : D.Extension) (ha : 0 ≤ a) (hc : c ≤ 1) : Height C where
  h := D.g
  morse := D.isMorse
  bounds x := by
    by_cases hx : x ∈ D.support
    · exact ⟨ha.trans (D.values hx).1.le,(D.values hx).2.le.trans hc⟩
    rw [D.same hx]
    exact H.bounds x
  bottom := (D.sameLevel (fun h => ha.not_gt h.1)).trans H.bottom
  top := (D.sameLevel (fun h => hc.not_gt h.2)).trans H.top
  finite := H.finite.subset fun _ h => (D.oldCritical h).2
  distinct := by
    intro x hx y hy e
    obtain ⟨mx,ox⟩ := D.oldCritical hx
    obtain ⟨my,oy⟩ := D.oldCritical hy
    rw [D.same mx,D.same my] at e
    exact H.distinct ox oy e
  interior x hx := H.interior x (D.oldCritical hx).2
  flow := F.flow
  width := F.width
  ends t ht := by
    obtain ⟨l,r⟩ := H.ends t (ht.trans_le F.small)
    constructor
    · intro x s e
      obtain ⟨m,f⟩ := F.left x s (e.trans_lt ht)
      rw [D.same m,f]
      exact l x s e
    · intro x s e
      obtain ⟨m,f⟩ := F.right x s (e.trans_lt ht)
      rw [D.same m,f]
      exact r x s e
  side p hp t := by
    obtain ⟨m,f⟩ := F.side p hp t
    obtain ⟨e,r,s⟩ := H.side p (hp.trans_le F.small) t
    exact ⟨(D.same m).trans e,fun h => r (D.oldCritical h).2,fun u => (f u).trans (s u)⟩

theorem fixed (F : D.Extension) (ha : 0 ≤ a) (hc : c ≤ 1) :
    Fixed H (D.height F ha hc) a c := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨r,hr⟩ := C.escape D.support D.compact
  exact ⟨D.supportᶜ,D.compact.isClosed.isOpen_compl,
    fun _ hx h => hx (D.inside h),⟨r,hr⟩,D.same,F.localEq⟩

end Change

theorem assemble (D : Change H a c) (F : D.Extension)
    (covers : ∀ x ∈ slab H.h a c, IsCritical C.W.smooth H.h x → x ∈ D.support)
    (ha : 0 ≤ a) (hc : c ≤ 1) :
    ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c := by
  refine ⟨D.height F ha hc,D.fixed F ha hc,?_,D.sameSlab,
    D.sameLevel (fun h => lt_irrefl _ h.1),D.sameLevel (fun h => lt_irrefl _ h.2)⟩
  intro x hx h
  have hh : x ∈ slab H.h a c := D.sameSlab ▸ (show x ∈ slab D.g a c from hx)
  exact (D.oldCritical h).1 (covers x hh (D.oldCritical h).2)

private def radial {n : ℕ} (v : Sphere n) (r : ℝ) : Disk n :=
  ⟨min 1 (Real.sqrt r) • v.val, by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)),
      v.property,mul_one]
    exact min_le_left _ _⟩

private theorem radial_cont {n : ℕ} (v : Sphere n) : Continuous (radial v) := by
  unfold radial
  fun_prop

private theorem radial_one {n : ℕ} (v : Sphere n) : radial v 1 = edge v := by
  apply Subtype.ext
  simp [radial,edge]

private theorem radial_sq {n : ℕ} (v : Sphere n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖(radial v r).val‖^2 = r := by
  change ‖min 1 (Real.sqrt r) • v.val‖^2 = r
  rw [min_eq_right (Real.sqrt_le_one.mpr hr.2),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),v.property,mul_one,Real.sq_sqrt hr.1]

/- A continuous section on the full interval between the two critical
values, following the radial axes of the two pieces. -/
set_option maxHeartbeats 800000 in
theorem connectingArc (ho : Once P Q) :
    ∃ j : Icc ((a+b)/2) ((b+c)/2) → C.W.X, IsEmbedding j ∧
      range j ⊆ disks P Q ∧ (∀ t, H.h (j t) = t.val) ∧
      ∀ x ∈ slab H.h a c, IsCritical C.W.smooth H.h x → x ∈ range j := by
  obtain ⟨v,w,meet⟩ := uniqueCrossing P Q ho
  have hab := P.interval.2.1
  have hbc := Q.interval.2.1
  have hp := sub_pos.mpr hab
  have hq := sub_pos.mpr hbc
  let I := Icc ((a+b)/2) ((b+c)/2)
  let L := fun t : I => P.cocoreDisk (radial v ((2*t.val-a-b)/(b-a)))
  let R := fun t : I => Q.coreDisk (radial w ((b+c-2*t.val)/(c-b)))
  let j := fun t : I => if t.val ≤ b then L t else R t
  have cont : Continuous j := by
    have hl : Continuous L := P.cocoreEmbedding.continuous.comp
      ((radial_cont v).comp (show Continuous (fun t : I => (2*t.val-a-b)/(b-a)) by fun_prop))
    have hr : Continuous R := Q.coreEmbedding.continuous.comp
      ((radial_cont w).comp (show Continuous (fun t : I => (b+c-2*t.val)/(c-b)) by fun_prop))
    apply hl.if_le hr continuous_subtype_val continuous_const
    intro t ht
    change t.val = b at ht
    unfold L R
    rw [ht,show 2*b-a-b = b-a by ring,show b+c-2*b = c-b by ring,
      div_self hp.ne',div_self hq.ne',radial_one,radial_one]
    exact (meet _ _).2 ⟨rfl,rfl⟩
  have sectionEq (t : I) : H.h (j t) = t.val := by
    obtain ⟨h1,h2⟩ := t.property
    unfold j L R
    split
    · rw [P.cocoreTime,radial_sq v ⟨div_nonneg (by linarith) hp.le,
        (div_le_one hp).mpr (by linarith)⟩]
      field_simp
      ring
    · rw [Q.coreTime,radial_sq w ⟨div_nonneg (by linarith) hq.le,
        (div_le_one hq).mpr (by linarith)⟩]
      field_simp
      ring
  refine ⟨j,?_,?_,sectionEq,?_⟩
  · have ch : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
      (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
    apply IsEmbedding.of_comp cont ch
    rw [show H.h ∘ j = Subtype.val from funext sectionEq]
    exact IsEmbedding.subtypeVal
  · rintro _ ⟨t,rfl⟩
    unfold j
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · intro x hx crit
    rcases le_total (H.h x) b with h|h
    · obtain ⟨z,hz,_,uniq⟩ := P.critical
      rw [(uniq x ⟨hx.1,h⟩).mp crit]
      refine ⟨⟨(a+b)/2,le_rfl,by linarith⟩,?_⟩
      dsimp only [j,L]
      rw [ite_eq_left (show (a+b)/2 ≤ b by linarith),show 2*((a+b)/2)-a-b = 0 by ring]
      apply congrArg P.inner
      apply Subtype.ext
      rw [hz]
      simp [Piece.cocorePoint,radial]
    · obtain ⟨z,hz,_,uniq⟩ := Q.critical
      rw [(uniq x ⟨h,hx.2⟩).mp crit]
      refine ⟨⟨(b+c)/2,by linarith,le_rfl⟩,?_⟩
      dsimp only [j,R]
      rw [ite_eq_right (show ¬(b+c)/2 ≤ b by linarith),show b+c-2*((b+c)/2) = 0 by ring]
      apply congrArg Q.inner
      apply Subtype.ext
      rw [hz]
      simp [Piece.corePoint,radial]

/-- The entire pair of disks has room for a compactly supported change,
even on a region from which the marked side has been deleted. -/
theorem supportNeighborhood :
    ∃ L : Set C.W.X, IsCompact L ∧ disks P Q ⊆ interior L ∧ MapsTo H.h L (Ioo a c) ∧
      ∃ r : Radius, r.val ≤ H.width.val ∧
        (∀ p, p.1.2.val < r.val → C.side p ∉ L) ∧
        (∀ x (s : Ico (0:ℝ) C.left.width), s.val < r.val → C.left.j (x,s) ∉ L) ∧
        (∀ x (s : Ico (0:ℝ) C.right.width), s.val < r.val → C.right.j (x,s) ∉ L) := by
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace C.W.smooth.topologicalManifold
  have ch : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
  obtain ⟨L,hl,hd,hi⟩ := exists_compact_between (disksCompact P Q)
    (isOpen_Ioo.preimage ch) (disksInterior P Q)
  obtain ⟨w,hw⟩ := C.escape L hl
  have ne : L.Nonempty := ⟨_,interior_subset (hd (Or.inl
    (mem_range_self (f := P.cocoreDisk) (⟨0,by simp⟩ : Disk (q+1)))))⟩
  obtain ⟨x,hx,low⟩ := hl.exists_isMinOn ne ch.continuousOn
  obtain ⟨y,hy,high⟩ := hl.exists_isMaxOn ne ch.continuousOn
  have h1 : 0 < H.h x := P.interval.1.trans_lt (hi hx).1
  have h2 : 0 < 1-H.h y := sub_pos.mpr ((hi hy).2.trans_le Q.interval.2.2)
  obtain ⟨r,hr,sm⟩ := exists_between (lt_min H.width.property.1
    (lt_min w.property.1 (lt_min h1 h2)))
  simp only [lt_min_iff] at sm
  obtain ⟨u,v,l,h⟩ := sm
  have rr := u.trans H.width.property.2
  refine ⟨L,hl,hd,hi,⟨r,hr,rr⟩,u.le,fun p hp => hw p (lt_trans hp v),?_,?_⟩
  · intro z s hs m
    have e := ((H.ends ⟨s.val,s.property.1,(hs.trans rr).le⟩ (hs.trans u)).1 z s rfl).1
    exact (hs.trans l).not_ge ((low m).trans_eq e)
  · intro z s hs m
    have e := ((H.ends ⟨s.val,s.property.1,(hs.trans rr).le⟩ (hs.trans u)).2 z s rfl).1
    have hh := e.symm.trans_le (high m)
    linarith


namespace Transport
open SmoothManifolds.ModelData Surgery.CrossingProof

universe v
variable {h : C.W.X → ℝ} {I J : Set ℝ}
  {m n : C.W.X → ℝ → C.W.X}

structure Laws (h : C.W.X → ℝ) (I : Set ℝ) (m : C.W.X → ℝ → C.W.X) : Prop where
  stay : ∀ x, h x ∈ I → m x (h x) = x
  time : ∀ x, h x ∈ I → ∀ t ∈ I, h (m x t) = t
  comp : ∀ x, h x ∈ I → ∀ t ∈ I, ∀ r ∈ I, m (m x t) r = m x r

def Varies {X : Type v} [TopologicalSpace X] (h : C.W.X → ℝ)
    (I : Set ℝ) (m : C.W.X → ℝ → C.W.X) (z : X)
    (W : (X → C.W.X) → Prop) (T : (X → ℝ) → Prop) : Prop :=
  ∀ (p : X → C.W.X) (t : X → ℝ), W p → T t →
    (∀ᶠ y in 𝓝 z, h (p y) ∈ I ∧ t y ∈ I) → W (fun y => m (p y) (t y))

structure Band (h : C.W.X → ℝ) (I : Set ℝ) (m : C.W.X → ℝ → C.W.X)
    : Prop extends Laws (C := C) h I m where
  cont : ∀ {X : Type u} [TopologicalSpace X] (z : X),
    Varies (C := C) h I m z (fun p => ContinuousAt p z) (fun t => ContinuousAt t z)
  smooth : ∀ {l : ℕ} {S : Set (Euclidean l)} (z : S),
    Varies (C := C) h I m z (fun p => charts C.W.smooth S p z) (Germ z)

def ProductAt (C : Region d) (h : C.W.X → ℝ) (I : Set ℝ)
    (m : C.W.X → ℝ → C.W.X) (r : ℝ) : Prop :=
  let j := fun p : level h r × I => m p.1.val p.2.val
  IsEmbedding j ∧ range j = h ⁻¹' I ∧
    ∀ z, matchesAt (pair (plotsOn C (level h r)) (ambient Subtype.val))
      (charts C.W.smooth) j z

private theorem charts_congr {l : ℕ} {S : Set (Euclidean l)} {z : S}
    {p q : S → C.W.X} (hp : charts C.W.smooth S p z) (e : p =ᶠ[𝓝 z] q) :
    charts C.W.smooth S q z := by
  refine ⟨hp.1.congr e,fun c hc hm => ?_⟩
  rw [← e.eq_of_nhds] at hm
  obtain ⟨U,ho,hu,g,hg,eq⟩ := hp.2 c hc hm
  refine ⟨U,ho,hu,g,hg,eq.trans ?_⟩
  filter_upwards [e] with y hy
  simp only [Function.comp_apply,hy]

private theorem restrictTest {X : Type v} [TopologicalSpace X] {z : X}
    (p : X → C.W.X) (t : X → ℝ) (ok : ∀ᶠ y in 𝓝 z, h (p y) ∈ I ∧ t y ∈ I) :
    ∃ (f : X → C.W.X) (s : X → ℝ), p =ᶠ[𝓝 z] f ∧ t =ᶠ[𝓝 z] s ∧
      ∀ y, h (f y) ∈ I ∧ s y ∈ I := by
  classical
  let w := fun y => if h (p y) ∈ I ∧ t y ∈ I then y else z
  have e : ∀ᶠ y in 𝓝 z, w y = y := ok.mono fun y hy => ite_eq_left hy
  refine ⟨p ∘ w,t ∘ w,e.mono (fun y hy => congrArg p hy.symm),
    e.mono (fun y hy => congrArg t hy.symm),fun y => ?_⟩
  simp only [Function.comp_apply,w]
  split
  · assumption
  · exact ok.self_of_nhds

private theorem coordinates (L : Laws (C := C) h I m) {r : ℝ} (hr : r ∈ I) {X : Type v} (p : X → C.W.X) (t : X → ℝ)
      (ok : ∀ y, h (p y) ∈ I ∧ t y ∈ I) :
      let j := fun p : level h r × I => m p.1.val p.2.val
      ∃ (u : X → level h r) (s : X → I) (b : X → I), (∀ y, (s y).val = t y) ∧
      j ∘ (fun y => (u y,b y)) = p ∧
      j ∘ (fun y => (u y,s y)) = fun y => m (p y) (t y) := by
    dsimp only
    refine ⟨fun y => ⟨m (p y) r,L.time _ (ok y).1 r hr⟩,
      fun y => ⟨t y,(ok y).2⟩,fun y => ⟨h (p y),(ok y).1⟩,fun _ => rfl,?_,?_⟩
    · exact funext fun y => (L.comp _ (ok y).1 _ hr _ (ok y).1).trans (L.stay _ (ok y).1)
    · exact funext fun y => L.comp _ (ok y).1 _ hr _ (ok y).2

theorem ofProduct (L : Laws (C := C) h I m) {r : ℝ} (hr : r ∈ I)
    (prod : ProductAt C h I m r) : Band (C := C) h I m := by
  let j := fun p : level h r × I => m p.1.val p.2.val
  obtain ⟨emb,_,test⟩ := prod
  refine ⟨L,?_,?_⟩
  · intro X inst z p t hp ht ok
    obtain ⟨f,s,ef,es,hfs⟩ := restrictTest (C := C) p t ok
    obtain ⟨u,w,b,ew,eb,eq⟩ := coordinates L hr f s hfs
    have hc : ContinuousAt (fun y => (u y,b y)) z :=
      emb.isInducing.continuousAt_iff.mpr (eb.symm ▸ hp.congr ef)
    have hw : ContinuousAt w z := IsInducing.subtypeVal.continuousAt_iff.mpr
      ((ht.congr es).congr (Eventually.of_forall fun y => (ew y).symm))
    have hj : ContinuousAt (j ∘ fun y => (u y,w y)) z :=
      emb.continuous.continuousAt.comp (hc.fst.prodMk hw)
    change (j ∘ _) = _ at eq
    rw [eq] at hj
    exact hj.congr ((ef.and es).mono fun y hy => by dsimp only; rw [hy.1,hy.2])
  · intro l S z p t hp ht ok
    obtain ⟨f,s,ef,es,hfs⟩ := restrictTest (C := C) p t ok
    obtain ⟨u,w,b,ew,eb,eq⟩ := coordinates L hr f s hfs
    have hb := (test _ l S (fun y => (u y,b y)) z rfl).mpr
      (charts_congr hp (ef.trans (EventuallyEq.of_eq eb.symm)))
    have hw : Germ z (fun y => (w y).val) := ht.replace
      (es.trans (Eventually.of_forall fun y => (ew y).symm))
    have hj := (test _ l S (fun y => (u y,w y)) z rfl).mp ⟨hb.1,hw⟩
    change charts C.W.smooth S (j ∘ _) z at hj
    change (j ∘ _) = _ at eq
    rw [eq] at hj
    apply charts_congr hj
    exact (ef.and es).mono fun y hy => by dsimp only; rw [hy.1,hy.2]

theorem Band.product (B : Band (C := C) h I m) (hs : IsSmoothReal C.W.smooth h)
    {r : ℝ} (hr : r ∈ I) : ProductAt C h I m r := by
  let j := fun p : level h r × I => m p.1.val p.2.val
  have hp (x : level h r) : h x.val ∈ I := (show h x.val = r from x.property).symm ▸ hr
  have time (p : level h r × I) : h (j p) = p.2.val := B.time _ (hp _) _ p.2.property
  have back (p : level h r × I) : m (j p) r = p.1.val := by
    have e := B.stay _ (hp p.1)
    rw [show h p.1.val = r from p.1.property] at e
    exact (B.comp _ (hp _) _ p.2.property _ hr).trans e
  refine ⟨?_,?_,?_⟩
  · let f : level h r × I → ↥(h ⁻¹' I) := fun p => ⟨j p,show h (j p) ∈ I from (time p).symm ▸ p.2.property⟩
    let g : ↥(h ⁻¹' I) → level h r × I := fun x =>
      (⟨m x.val r,B.time _ x.property _ hr⟩,⟨h x.val,x.property⟩)
    have cf : Continuous f := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      apply continuous_iff_continuousAt.mpr
      intro z
      exact B.cont z (fun p => p.1.val) (fun p => p.2.val)
        (continuous_subtype_val.comp continuous_fst).continuousAt
        (continuous_subtype_val.comp continuous_snd).continuousAt
        (Eventually.of_forall fun p => ⟨hp _,p.2.property⟩)
    have ch : Continuous h := continuous_iff_continuousAt.mpr fun x =>
      (continuous_apply (0 : Fin 1)).continuousAt.comp (hs x).1
    have cg : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ContinuousAt.prodMk
        (IsInducing.subtypeVal.continuousAt_iff.mpr (B.cont z Subtype.val (fun _ => r)
          continuousAt_subtype_val continuousAt_const (Eventually.of_forall fun y => ⟨y.property,hr⟩)))
        (IsInducing.subtypeVal.continuousAt_iff.mpr (ch.comp continuous_subtype_val).continuousAt)
    have e : IsEmbedding f := IsEmbedding.of_comp cf cg (by
      rw [show g ∘ f = id from funext fun p => Prod.ext (Subtype.ext (back p)) (Subtype.ext (time p))]
      exact IsEmbedding.id)
    exact IsEmbedding.subtypeVal.comp e
  · ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact show h (j p) ∈ I from (time p).symm ▸ p.2.property
    · intro hx
      exact ⟨(⟨m x r,B.time _ hx _ hr⟩,⟨h x,hx⟩),
        (B.comp x hx _ hr _ hx).trans (B.stay x hx)⟩
  · intro p l S f z _
    constructor
    · rintro ⟨hf,ht⟩
      exact B.smooth z (fun y => (f y).1.val) (fun y => (f y).2.val) hf ht
        (Eventually.of_forall fun y => ⟨hp _,(f y).2.property⟩)
    · intro hf
      have hm := B.smooth z (j ∘ f) (fun _ => r) hf
        ⟨univ,isOpen_univ,mem_univ _,fun _ => r,contDiffOn_const,EventuallyEq.rfl⟩
        (Eventually.of_forall fun y => ⟨show h (j (f y)) ∈ I from
          (time (f y)).symm ▸ (f y).2.property,hr⟩)
      have ht : Germ z (h ∘ j ∘ f) := RegularSlab.scalarPlot hs hf
      exact ⟨charts_congr hm (Eventually.of_forall fun y => back (f y)),
        ht.replace (Eventually.of_forall fun y => time (f y))⟩

theorem ofFlow (F : Flow C h) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (reg : regular C h a b) : Band (C := C) h (Icc a b) F.move := by
  obtain ⟨law,prod⟩ := F.travel _ _ ha hb reg
  exact ofProduct ⟨fun x _ => F.stay x,fun x hx t ht => (law x hx t ht).1,
    fun x hx t ht => (law x hx t ht).2⟩ (left_mem_Icc.mpr hab) (prod _ (left_mem_Icc.mpr hab))

variable {s l r : ℝ}

def chooseMove (s : ℝ) (m n : C.W.X → ℝ → C.W.X) (t : ℝ) :=
  if t ≤ s then m else n

def splice (h : C.W.X → ℝ) (s : ℝ) (m n : C.W.X → ℝ → C.W.X) (x : C.W.X) (t : ℝ) :=
  if h x ≤ s then
    if t ≤ s then m x t else n (m x s) t
  else
    if t ≤ s then m (n x s) t else n x t

structure Overlap (h : C.W.X → ℝ) (I : Set ℝ) (s l r : ℝ)
    (m n : C.W.X → ℝ → C.W.X) : Prop where
  left : Band (C := C) h (I ∩ Iic r) m
  right : Band (C := C) h (I ∩ Ici l) n
  mem : s ∈ I
  low : l < s
  high : s < r
  agree : ∀ x, h x ∈ I → h x ∈ Icc l r → ∀ t ∈ I, t ∈ Icc l r → m x t = n x t

namespace Overlap
variable (A : Overlap (C := C) h I s l r m n)
include A

theorem through (x) (hx : h x ∈ I) (t) (ht : t ∈ I) :
    splice (C := C) h s m n x t =
      chooseMove (C := C) s m n t (chooseMove (C := C) s m n (h x) x s) t := by
  have hs := A.mem
  unfold splice chooseMove
  by_cases e : h x ≤ s <;> by_cases f : t ≤ s <;> simp only [e,f,↓reduceIte]
  · exact (A.left.comp x ⟨hx,e.trans A.high.le⟩ s ⟨hs,A.high.le⟩ t ⟨ht,f.trans A.high.le⟩).symm
  · exact (A.right.comp x ⟨hx,A.low.le.trans (le_of_not_ge e)⟩ s ⟨hs,A.low.le⟩ t
      ⟨ht,A.low.le.trans (le_of_not_ge f)⟩).symm

theorem toCut (x) (hx : h x ∈ I) :
    h (chooseMove (C := C) s m n (h x) x s) = s ∧
      chooseMove (C := C) s m n (h x) (chooseMove (C := C) s m n (h x) x s) (h x) = x := by
  unfold chooseMove
  split
  · next e =>
      have hm : h x ∈ I ∩ Iic r := ⟨hx,e.trans A.high.le⟩
      have hs : s ∈ I ∩ Iic r := ⟨A.mem,A.high.le⟩
      exact ⟨A.left.time _ hm _ hs,(A.left.comp _ hm _ hs _ hm).trans (A.left.stay _ hm)⟩
  · next e =>
      have hm : h x ∈ I ∩ Ici l := ⟨hx,A.low.le.trans (le_of_not_ge e)⟩
      have hs : s ∈ I ∩ Ici l := ⟨A.mem,A.low.le⟩
      exact ⟨A.right.time _ hm _ hs,(A.right.comp _ hm _ hs _ hm).trans (A.right.stay _ hm)⟩

theorem fromCut (x) (hx : h x = s) (t) (ht : t ∈ I) :
    h (chooseMove (C := C) s m n t x t) = t ∧
      chooseMove (C := C) s m n t (chooseMove (C := C) s m n t x t) s = x := by
  unfold chooseMove
  split
  · next e =>
      have hm : t ∈ I ∩ Iic r := ⟨ht,e.trans A.high.le⟩
      have hs : h x ∈ I ∩ Iic r := by rw [hx]; exact ⟨A.mem,A.high.le⟩
      refine ⟨A.left.time _ hs _ hm,?_⟩
      rw [← hx]
      exact (A.left.comp _ hs _ hm _ hs).trans (A.left.stay _ hs)
  · next e =>
      have hm : t ∈ I ∩ Ici l := ⟨ht,A.low.le.trans (le_of_not_ge e)⟩
      have hs : h x ∈ I ∩ Ici l := by rw [hx]; exact ⟨A.mem,A.low.le⟩
      refine ⟨A.right.time _ hs _ hm,?_⟩
      rw [← hx]
      exact (A.right.comp _ hs _ hm _ hs).trans (A.right.stay _ hs)

theorem laws : Laws (C := C) h I (splice (C := C) h s m n) := by
  constructor
  · intro x hx
    rw [A.through x hx _ hx]
    exact (A.toCut x hx).2
  · intro x hx t ht
    rw [A.through x hx _ ht]
    exact (A.fromCut _ (A.toCut x hx).1 _ ht).1
  · intro x hx t ht u hu
    obtain ⟨e,f⟩ := A.fromCut _ (A.toCut x hx).1 _ ht
    rw [A.through x hx _ ht,A.through _ (show _ ∈ I from e.symm ▸ ht) _ hu,
      e,f,A.through x hx _ hu]

variable {X : Type v} [TopologicalSpace X] {z : X}
  {W : (X → C.W.X) → Prop} {T : (X → ℝ) → Prop}

private theorem pick
    (wl : Varies (C := C) h (I ∩ Iic r) m z W T)
    (wr : Varies (C := C) h (I ∩ Ici l) n z W T)
    (wc : ∀ f g, W f → f =ᶠ[𝓝 z] g → W g)
    (p : X → C.W.X) (t u : X → ℝ) (hp : W p) (ht : T t) (hu : ContinuousAt u z)
    (ok : ∀ᶠ y in 𝓝 z, u y ∈ I ∧ (h (p y) = u y ∨ h (p y) = s) ∧
      (t y = u y ∨ t y = s)) :
    W (fun y => chooseMove (C := C) s m n (u y) (p y) (t y)) := by
  have mem {y} (ey : u y ∈ I) {x : ℝ} (ex : x = u y ∨ x = s) :
      x ∈ I ∧ (u y ≤ r → x ≤ r) ∧ (l ≤ u y → l ≤ x) := by
    rcases ex with rfl|rfl
    · exact ⟨ey,id,id⟩
    · exact ⟨A.mem,fun _ => A.high.le,fun _ => A.low.le⟩
  by_cases hz : u z ≤ s
  · have ev := hu.eventually (gt_mem_nhds (hz.trans_lt A.high))
    refine wc _ _ (wl p t hp ht ?_) ?_
    · filter_upwards [ok,ev] with y hy ey
      have h1 := mem hy.1 hy.2.1
      have h2 := mem hy.1 hy.2.2
      exact ⟨⟨h1.1,h1.2.1 ey.le⟩,h2.1,h2.2.1 ey.le⟩
    · filter_upwards [ok,ev] with y hy ey
      dsimp only [chooseMove]
      split
      · rfl
      · next hn =>
          have h1 := mem hy.1 hy.2.1
          have h2 := mem hy.1 hy.2.2
          have e := A.low.le.trans (le_of_not_ge hn)
          exact A.agree _ h1.1 ⟨h1.2.2 e,h1.2.1 ey.le⟩ _ h2.1 ⟨h2.2.2 e,h2.2.1 ey.le⟩
  · have ev := hu.eventually (lt_mem_nhds (lt_of_not_ge hz))
    refine wc _ _ (wr p t hp ht ?_) ?_
    · filter_upwards [ok,ev] with y hy ey
      have h1 := mem hy.1 hy.2.1
      have h2 := mem hy.1 hy.2.2
      exact ⟨⟨h1.1,h1.2.2 (A.low.le.trans ey.le)⟩,h2.1,h2.2.2 (A.low.le.trans ey.le)⟩
    · filter_upwards [ev] with y ey
      simp only [chooseMove,not_le.mpr ey,↓reduceIte]

private theorem varies
    (wl : Varies (C := C) h (I ∩ Iic r) m z W T)
    (wr : Varies (C := C) h (I ∩ Ici l) n z W T)
    (wc : ∀ f g, W f → f =ᶠ[𝓝 z] g → W g)
    (wh : ∀ p, W p → ContinuousAt (h ∘ p) z)
    (tc : ∀ t, T t → ContinuousAt t z)
    (ts : T (fun _ => s)) :
    Varies (C := C) h I (splice (C := C) h s m n) z W T := by
  intro p t hp ht ok
  have first := A.pick wl wr wc p (fun _ => s) (h ∘ p) hp ts (wh p hp)
    (ok.mono fun _ hy => ⟨hy.1,Or.inl rfl,Or.inr rfl⟩)
  have second := A.pick wl wr wc _ t t first ht (tc t ht)
    (ok.mono fun y hy => ⟨hy.2,Or.inr (A.toCut _ hy.1).1,Or.inl rfl⟩)
  exact wc _ _ second (ok.mono fun y hy => (A.through _ hy.1 _ hy.2).symm)

theorem band (ch : Continuous h) : Band (C := C) h I (splice (C := C) h s m n) := by
  refine ⟨A.laws,?_,?_⟩
  · intro X inst z
    exact A.varies (A.left.cont z) (A.right.cont z) (fun _ _ h e => h.congr e)
      (fun _ hp => ch.continuousAt.comp hp) (fun _ h => h) continuousAt_const
  · intro l S z
    exact A.varies (A.left.smooth z) (A.right.smooth z) (fun _ _ h e => charts_congr h e)
      (fun _ hp => ch.continuousAt.comp hp.1) (fun _ h => h.cont)
      ⟨univ,isOpen_univ,mem_univ _,fun _ => s,contDiffOn_const,EventuallyEq.rfl⟩

end Overlap

theorem Band.restrict {g : C.W.X → ℝ} (B : Band (C := C) h I m)
    (sub : J ⊆ I) (eq : ∀ x, g x ∈ J → g x = h x)
    (rev : ∀ x, h x ∈ J → g x = h x)
    (same : ∀ x, g x ∈ J → ∀ t ∈ J, n x t = m x t) :
    Band (C := C) g J n := by
  have old (x) (hx : g x ∈ J) : h x ∈ I := sub ((eq x hx) ▸ hx)
  have time (x) (hx : g x ∈ J) (t) (ht : t ∈ J) : g (n x t) = t := by
    rw [same x hx t ht]
    have e := B.time x (old _ hx) _ (sub ht)
    exact (rev _ (e.symm ▸ ht)).trans e
  refine ⟨⟨?_,time,?_⟩,?_,?_⟩
  · intro x hx
    rw [same x hx _ hx,eq x hx,B.stay _ (old x hx)]
  · intro x hx t ht r hr
    have hy : g (n x t) ∈ J := (time x hx t ht).symm ▸ ht
    rw [same _ hy _ hr,same _ hx _ ht,same _ hx _ hr,B.comp _ (old x hx) _ (sub ht) _ (sub hr)]
  · intro X inst z p t hp ht ok
    exact (B.cont z p t hp ht (ok.mono fun y hy => ⟨old _ hy.1,sub hy.2⟩)).congr
      (ok.mono fun y hy => (same _ hy.1 _ hy.2).symm)
  · intro l S z p t hp ht ok
    exact charts_congr (B.smooth z p t hp ht (ok.mono fun y hy => ⟨old _ hy.1,sub hy.2⟩))
      (ok.mono fun y hy => (same _ hy.1 _ hy.2).symm)

def OnRegion (C : Region d) (h : C.W.X → ℝ) (U : Set ℝ)
    (m : C.W.X → ℝ → C.W.X) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → Icc x y ⊆ U → regular C h x y →
    Band (C := C) h (Icc x y) m

theorem join (ch : Continuous h)
    (left : OnRegion C h (I ∩ Iic r) m) (right : OnRegion C h (I ∩ Ici l) n)
    (lo : l < s) (hi : s < r)
    (agree : ∀ x, h x ∈ I → h x ∈ Icc l r → ∀ t ∈ I, t ∈ Icc l r → m x t = n x t) :
    OnRegion C h I (splice (C := C) h s m n) := by
  intro x y hx hxy hy sub reg
  by_cases h1 : y ≤ s
  · have b := left x y hx hxy hy
      (fun _ h => ⟨sub h,h.2.trans (h1.trans hi.le)⟩) reg
    apply b.restrict Subset.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    intro p hp t ht
    simp only [splice,hp.2.trans h1,ht.2.trans h1,↓reduceIte]
  by_cases h2 : s < x
  · have b := right x y hx hxy hy
      (fun _ h => ⟨sub h,lo.le.trans (h2.le.trans h.1)⟩) reg
    apply b.restrict Subset.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    intro p hp t ht
    simp only [splice,not_le.mpr (h2.trans_le hp.1),not_le.mpr (h2.trans_le ht.1),↓reduceIte]
  have xs := le_of_not_gt h2
  have sy := le_of_not_ge h1
  have hL : Band (C := C) h (Icc x y ∩ Iic r) m := by
    rw [show Icc x y ∩ Iic r = Icc x (min y r) by ext; simp [and_assoc]]
    exact left _ _ hx (le_min hxy (xs.trans hi.le)) ((min_le_left _ _).trans hy)
      (fun _ h => ⟨sub ⟨h.1,(le_min_iff.mp h.2).1⟩,(le_min_iff.mp h.2).2⟩)
      (fun p hp => reg p ⟨hp.1,(le_min_iff.mp hp.2).1⟩)
  have hR : Band (C := C) h (Icc x y ∩ Ici l) n := by
    rw [show Icc x y ∩ Ici l = Icc (max l x) y by ext; simp [and_assoc,and_comm]]
    exact right _ _ (hx.trans (le_max_right _ _)) (max_le (lo.le.trans sy) hxy) hy
      (fun _ h => ⟨sub ⟨(max_le_iff.mp h.1).2,h.2⟩,(max_le_iff.mp h.1).1⟩)
      (fun p hp => reg p ⟨(max_le_iff.mp hp.1).2,hp.2⟩)
  exact Overlap.band (l := l) (r := r) ⟨hL,hR,⟨xs,sy⟩,lo,hi,
    fun p hp ep t ht => agree p (sub hp) ep t (sub ht)⟩ ch

def makeFlow (hs : IsSmoothReal C.W.smooth h)
    (b : OnRegion C h univ m) (stay : ∀ x, m x (h x) = x) : Flow C h where
  move := m
  stay := stay
  travel x y hx hy reg := by
    constructor
    · intro p hp t ht
      have B := b x y hx (ht.1.trans ht.2) hy (subset_univ _) reg
      exact ⟨B.time _ hp _ ht,B.comp _ hp _ ht⟩
    · intro t ht
      exact (b x y hx (ht.1.trans ht.2) hy (subset_univ _) reg).product hs ht

end Transport

open Transport

namespace Change
variable (D : Change H a c)

theorem outside {U : Set ℝ}
    (outH : ∀ x ∈ D.support, H.h x ∉ U) (outG : ∀ x ∈ D.support, D.g x ∉ U) :
    OnRegion C D.g U H.flow.move := by
  intro x y hx hxy hy sub reg
  have old (p) (hp : H.h p ∈ Icc x y) : p ∉ D.support := fun h => outH p h (sub hp)
  have hr : regular C H.h x y := by
    intro p hp h
    have hm := old p hp
    have eq := D.germ hm
    have mp : D.g p ∈ Icc x y := by rw [eq.eq_of_nhds]; exact hp
    obtain ⟨e,g,⟨he,hs,U,ho,hu,hg,eg⟩,hz⟩ := h
    exact reg p mp ⟨e,g,⟨he,hs,U,ho,hu,hg,eg.trans eq.symm⟩,hz⟩
  exact (ofFlow H.flow hx hxy hy hr).restrict Subset.rfl
    (fun p hp => D.same (fun h => outG p h (sub hp)))
    (fun p hp => D.same (old p hp)) (fun _ _ _ _ => rfl)

/-- A product on the replacement slab, with an overlap at either end.
It only prescribes transport between times in this slab. -/
structure Bridge (D : Change H a c) where
  m : C.W.X → ℝ → C.W.X
  band : Band (C := C) D.g (Icc a c) m
  l : ℝ
  r : ℝ
  left : a < l
  middle : l < r
  right : r < c
  before : MapsTo H.h D.support (Ioo l r)
  after : MapsTo D.g D.support (Ioo l r)
  lower : ∀ x, D.g x ∈ Icc a l → ∀ t ∈ Icc a l, H.flow.move x t = m x t
  upper : ∀ x, D.g x ∈ Icc r c → ∀ t ∈ Icc r c, m x t = H.flow.move x t
  radius : Radius
  side : ∀ p : C.S.X × Radius, p.2.val < radius.val →
    ∀ t u : unitInterval, t.val ∈ Icc a c → u.val ∈ Icc a c →
      m (C.side (p,t)) u.val = C.side (p,u)

namespace Bridge
variable {D : Change H a c} (B : D.Bridge) {s t : ℝ}

def first (s : ℝ) := splice (C := C) D.g s H.flow.move B.m
def move (s t : ℝ) := splice (C := C) D.g t (B.first s) H.flow.move

theorem globalBand (hs : s ∈ Ioo a B.l) (ht : t ∈ Ioo B.r c) :
    OnRegion C D.g univ (B.move s t) := by
  have ch : Continuous D.g := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (D.smooth x).1
  have hL : OnRegion C D.g (Iic c ∩ Iic B.l) H.flow.move :=
    D.outside (fun _ hx h => (B.before hx).1.not_ge h.2)
      (fun _ hx h => (B.after hx).1.not_ge h.2)
  have hM : OnRegion C D.g (Iic c ∩ Ici a) B.m := by
    intro x y _ _ _ sub _
    exact B.band.restrict (fun _ h => ⟨(sub h).2,(sub h).1⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have hR : OnRegion C D.g (univ ∩ Ici B.r) H.flow.move :=
    D.outside (fun _ hx h => (B.before hx).2.not_ge h.2)
      (fun _ hx h => (B.after hx).2.not_ge h.2)
  have F : OnRegion C D.g (Iic c) (B.first s) :=
    join ch hL hM hs.1 hs.2 (fun x _ hx u _ hu => B.lower x hx u hu)
  have F' : OnRegion C D.g (univ ∩ Iic c) (B.first s) := by rwa [univ_inter]
  apply join ch F' hR ht.1 ht.2
  intro x _ hx u _ hu
  have hsr := hs.2.trans B.middle
  simp only [first,splice,not_le.mpr (hsr.trans_le hx.1),not_le.mpr (hsr.trans_le hu.1),↓reduceIte]
  exact B.upper x hx u hu

theorem lowMove (hs : s ∈ Ioo a B.l) (ht : t ∈ Ioo B.r c)
    (x : C.W.X) (hx : D.g x ≤ s) (u : ℝ) (hu : u ≤ s) :
    B.move s t x u = H.flow.move x u := by
  have hst := hs.2.trans (B.middle.trans ht.1)
  simp only [move,first,splice,hx,hu,hx.trans hst.le,hu.trans hst.le,↓reduceIte]

theorem highMove (s : ℝ) (x : C.W.X) (hx : t < D.g x) (u : ℝ) (hu : t < u) :
    B.move s t x u = H.flow.move x u := by
  simp only [move,splice,not_le.mpr hx,not_le.mpr hu,↓reduceIte]

def globalFlow (hs : s ∈ Ioo a B.l) (ht : t ∈ Ioo B.r c) : Flow C D.g :=
  makeFlow D.smooth (B.globalBand hs ht) (by
    intro x
    by_cases h : D.g x ≤ s
    · rw [B.lowMove hs ht x h _ h,D.same (show x ∉ D.support from
        fun hx => (B.after hx).1.not_ge (h.trans hs.2.le))]
      exact H.flow.stay x
    by_cases h' : D.g x ≤ t
    · simp only [move,first,splice,h,h',↓reduceIte]
      exact B.band.stay x ⟨hs.1.le.trans (le_of_not_ge h),h'.trans ht.2.le⟩
    rw [B.highMove s x (lt_of_not_ge h') _ (lt_of_not_ge h'),
      D.same (show x ∉ D.support from fun hx => h' ((B.after hx).2.le.trans ht.1.le))]
    exact H.flow.stay x)

theorem sideMove (ha : 0 ≤ a) (hc : c ≤ 1) (hs : s ∈ Ioo a B.l) (ht : t ∈ Ioo B.r c)
    (p : C.S.X × Radius) (ph : p.2.val < H.width.val) (pb : p.2.val < B.radius.val)
    (out : ∀ u : unitInterval, C.side (p,u) ∉ D.support) (u v : unitInterval) :
    B.move s t (C.side (p,u)) v.val = C.side (p,v) := by
  have hst := hs.2.trans (B.middle.trans ht.1)
  let S : unitInterval := ⟨s,ha.trans hs.1.le,(hst.trans ht.2).le.trans hc⟩
  let T : unitInterval := ⟨t,ha.trans (hs.1.trans hst).le,ht.2.le.trans hc⟩
  have e (w : unitInterval) : D.g (C.side (p,w)) = w.val :=
    (D.same (out w)).trans (H.side p ph w).1
  have old (w z : unitInterval) := (H.side p ph w).2.2 z
  have sm : S.val ∈ Icc a c := ⟨hs.1.le,(hst.trans ht.2).le⟩
  have fst (w z : unitInterval) (hw : w.val ≤ t) (hz : z.val ≤ t) :
      B.first s (C.side (p,w)) z.val = C.side (p,z) := by
    unfold first splice
    rw [e w]
    split
    · split
      · exact old w z
      · next h =>
          rw [old w S]
          exact B.side p pb S z sm ⟨hs.1.le.trans (le_of_not_ge h),hz.trans ht.2.le⟩
    · next h =>
        have mw : w.val ∈ Icc a c := ⟨hs.1.le.trans (le_of_not_ge h),hw.trans ht.2.le⟩
        split
        · rw [B.side p pb w S mw sm]
          exact old S z
        · next h' =>
            exact B.side p pb w z mw ⟨hs.1.le.trans (le_of_not_ge h'),hz.trans ht.2.le⟩
  unfold move splice
  rw [e u]
  split
  · next h =>
      split
      · exact fst u v h (by assumption)
      · rw [fst u T h le_rfl]
        exact old T v
  · split
    · rw [old u T]
      exact fst T v le_rfl (by assumption)
    · exact old u v

/-- Extend a product on the cancelled slab alone. The support of the
change of flow may be larger than the support of the scalar change. -/
theorem install (B : D.Bridge) (ha : 0 ≤ a) (hc : c ≤ 1)
    (covers : ∀ x ∈ slab H.h a c, IsCritical C.W.smooth H.h x → x ∈ D.support) :
    ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c := by
  obtain ⟨s,hsa,hsl⟩ := exists_between B.left
  obtain ⟨t,htr,htc⟩ := exists_between B.right
  have hs : s ∈ Ioo a B.l := ⟨hsa,hsl⟩
  have ht : t ∈ Ioo B.r c := ⟨htr,htc⟩
  have sp := ha.trans_lt hsa
  have tp := htc.trans_le hc
  obtain ⟨r,hr⟩ := C.escape _ D.compact
  obtain ⟨w,hw,sm⟩ := exists_between (lt_min H.width.property.1
    (lt_min B.radius.property.1 (lt_min r.property.1 (lt_min sp (sub_pos.mpr tp)))))
  simp only [lt_min_iff] at sm
  obtain ⟨wh,wb,wr,ws,wt⟩ := sm
  let W : Radius := ⟨w,hw,wh.trans H.width.property.2⟩
  let strip := C.side '' {p | p.1.2.val < W.val}
  let L := stripᶜ ∩ slab H.h s t
  have ch : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
  have cl : IsCompact L := (C.compact W).inter_right (isClosed_Icc.preimage ch)
  have sub : D.support ⊆ L := by
    intro x hx
    refine ⟨?_,hsl.le.trans (B.before hx).1.le,(B.before hx).2.le.trans htr.le⟩
    rintro ⟨p,hp,rfl⟩
    exact hr p (lt_trans hp wr) hx
  have inside : MapsTo H.h L (Ioo a c) :=
    fun _ hx => ⟨hsa.trans_le hx.2.1,lt_of_le_of_lt hx.2.2 htc⟩
  let E : Change H a c := {
    support := L
    compact := cl
    inside := inside
    g := D.g
    smooth := D.smooth
    same := D.same.mono (compl_subset_compl.mpr sub)
    values := by
      intro x hx
      by_cases h : x ∈ D.support
      · exact D.values h
      rw [D.same h]
      exact inside hx
    nonsingular := by
      intro x hx h
      obtain ⟨out,old⟩ := D.oldCritical h
      exact out (covers x (Ioo_subset_Icc_self (inside hx)) old) }
  have sideEq (p : C.S.X × Radius) (hp : p.2.val < W.val) (u v : unitInterval) :
      B.move s t (C.side (p,u)) v.val = H.flow.move (C.side (p,u)) v.val := by
    have ph := lt_trans hp wh
    exact (B.sideMove ha hc hs ht p ph (lt_trans hp wb)
      (fun z => hr (p,z) (lt_trans hp wr)) u v).trans ((H.side p ph u).2.2 v).symm
  have localEq (x : C.W.X) (hx : x ∉ L) :
      ∀ᶠ u in 𝓝 (H.h x), B.move s t x u = H.flow.move x u := by
    have eq := D.same (show x ∉ D.support from fun h => hx (sub h))
    by_cases low : H.h x < s
    · filter_upwards [gt_mem_nhds low] with u hu
      exact B.lowMove hs ht x (eq.trans_le low.le) u hu.le
    by_cases high : t < H.h x
    · filter_upwards [lt_mem_nhds high] with u hu
      exact B.highMove s x (high.trans_eq eq.symm) u hu
    have mid : H.h x ∈ Icc s t := ⟨le_of_not_gt low,le_of_not_gt high⟩
    have mem : x ∈ strip := by
      by_contra ho
      exact hx ⟨ho,mid⟩
    obtain ⟨⟨p,z⟩,hp,rfl⟩ := mem
    filter_upwards [Ioo_mem_nhds (sp.trans_le mid.1) (mid.2.trans_lt tp)] with u hu
    exact sideEq p hp z ⟨u,hu.1.le,hu.2.le⟩
  have left (x) (u : Ico (0:ℝ) C.left.width) (hu : u.val < W.val) :
      C.left.j (x,u) ∉ L ∧ B.move s t (C.lo x) u.val = H.flow.move (C.lo x) u.val := by
    have lo : H.h (C.lo x) = 0 := show C.lo x ∈ level H.h 0 by
      rw [H.bottom]; exact mem_range_self _
    have e := ((H.ends ⟨u.val,u.property.1,(hu.trans W.property.2).le⟩
      (lt_trans hu wh)).1 x u rfl).1
    have out : C.lo x ∉ D.support := fun h => ha.not_gt ((D.inside h).1.trans_eq lo)
    exact ⟨fun h => (lt_trans hu ws).not_ge (h.2.1.trans_eq e),
      B.lowMove hs ht _ (((D.same out).trans lo).trans_le sp.le) _ (lt_trans hu ws).le⟩
  have right (x) (u : Ico (0:ℝ) C.right.width) (hu : u.val < W.val) :
      C.right.j (x,u) ∉ L ∧ B.move s t (C.hi x) (1-u.val) =
        H.flow.move (C.hi x) (1-u.val) := by
    have hi : H.h (C.hi x) = 1 := show C.hi x ∈ level H.h 1 by
      rw [H.top]; exact mem_range_self _
    have e := ((H.ends ⟨u.val,u.property.1,(hu.trans W.property.2).le⟩
      (lt_trans hu wh)).2 x u rfl).1
    have out : C.hi x ∉ D.support := fun h => hc.not_gt (hi.symm.trans_lt (D.inside h).2)
    have big := lt_sub_comm.mp (lt_trans hu wt)
    exact ⟨fun h => big.not_ge (e.symm.trans_le h.2.2),
      B.highMove s _ (tp.trans_eq ((D.same out).trans hi).symm) _ big⟩
  let F : E.Extension := {
    flow := B.globalFlow hs ht
    localEq := localEq
    width := W
    small := wh.le
    left := left
    right := right
    side := fun p hp u => ⟨fun h => h.1 ⟨(p,u),hp,rfl⟩,sideEq p hp u⟩ }
  exact assemble E F (fun x hx h => sub (covers x hx h)) ha hc

end Bridge
end Change

open SmoothManifolds ModelData
open private JointTopology.TraceMorse.invPlot JointTopology.TraceMorse.fromPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage

/-- Parametrized slab with the two prescribed flow collars. The base of
the outgoing collar is allowed to differ from the original marking. -/
structure SlabProduct (H : Height C) (a c : ℝ) where
  e : level H.h a × Icc a c ≃ₜ slab H.h a c
  plots : ∀ z, matchesAt (pair (plotsOn C (level H.h a)) (ambient Subtype.val))
    (charts C.W.smooth) (Subtype.val ∘ e) z
  l : ℝ
  r : ℝ
  low : a < l
  start : ∀ x (t : Icc a c), t.val = a → (e (x,t)).val = x.val
  mid : l < r
  high : r < c
  ends : ∀ p, (H.h (e p).val ∉ Ioo l r ∨ p.2.val ∉ Ioo l r) →
    H.h (e p).val = p.2.val
  bottom : ∀ x (u v : Icc a c), u.val ≤ l → v.val ≤ l →
    H.flow.move (e (x,u)).val v.val = (e (x,v)).val
  top : ∀ x (u v : Icc a c), r ≤ u.val → r ≤ v.val →
    H.flow.move (e (x,u)).val v.val = (e (x,v)).val
  width : Radius
  marked : ∀ p : C.S.X × Radius, p.2.val < width.val → ∃ x,
    ∀ (u : Icc a c) (v : unitInterval), u.val = v.val → (e (x,u)).val = C.side (p,v)

namespace SlabProduct
variable (J : SlabProduct H a c)

open scoped Classical in
def read (x : C.W.X) : ℝ :=
  if hx : x ∈ slab H.h a c then (J.e.symm ⟨x,hx⟩).2.val else H.h x

open scoped Classical in
def shift (x : C.W.X) (t : ℝ) : C.W.X :=
  if hx : x ∈ slab H.h a c then
    if ht : t ∈ Icc a c then (J.e ((J.e.symm ⟨x,hx⟩).1,⟨t,ht⟩)).val else x
  else x

theorem read_e (p) : J.read (J.e p).val = p.2.val := by
  simp [read,(J.e p).property]

theorem shift_e (p) (t : Icc a c) :
    J.shift (J.e p).val t.val = (J.e (p.1,t)).val := by
  simp [shift,(J.e p).property,t.property]

theorem sameOutside (x : C.W.X) (hx : H.h x ∉ Ioo J.l J.r ∨ J.read x ∉ Ioo J.l J.r) :
    J.read x = H.h x := by
  by_cases h : x ∈ slab H.h a c
  · obtain ⟨p,hp⟩ := J.e.surjective ⟨x,h⟩
    have ep : (J.e p).val = x := congrArg Subtype.val hp
    rw [← ep,J.read_e] at hx ⊢
    exact (J.ends p hx).symm
  simp [read,h]

theorem range_eq : slab J.read a c = slab H.h a c := by
  ext x
  by_cases h : x ∈ slab H.h a c
  · exact iff_of_true (show J.read x ∈ Icc a c by
      rw [read,dite_eq_left h]; exact (J.e.symm ⟨x,h⟩).2.property) h
  change J.read x ∈ Icc a c ↔ H.h x ∈ Icc a c
  rw [read,dite_eq_right h]

theorem lower_eq : level J.read a = level H.h a := by
  ext x
  change J.read x = a ↔ H.h x = a
  constructor
  · intro hx
    exact (J.sameOutside x (.inr fun h => by linarith [J.low,h.1])).symm.trans hx
  · intro hx
    exact (J.sameOutside x (.inl fun h => by linarith [J.low,h.1])).trans hx

theorem laws : Laws (C := C) J.read (Icc a c) J.shift := by
  have rep (x) (hx : J.read x ∈ Icc a c) : ∃ p, (J.e p).val = x := by
    have hm : x ∈ slab H.h a c := J.range_eq ▸ (show x ∈ slab J.read a c from hx)
    exact ⟨J.e.symm ⟨x,hm⟩,congrArg Subtype.val (J.e.apply_symm_apply _)⟩
  constructor
  · intro x hx
    obtain ⟨p,rfl⟩ := rep x hx
    rw [J.read_e,J.shift_e]
  · intro x hx u hu
    obtain ⟨p,rfl⟩ := rep x hx
    rw [J.shift_e p ⟨u,hu⟩,J.read_e]
  · intro x hx u hu v hv
    obtain ⟨p,rfl⟩ := rep x hx
    rw [J.shift_e p ⟨u,hu⟩,J.shift_e _ ⟨v,hv⟩,J.shift_e p ⟨v,hv⟩]

theorem smooth : IsSmoothReal C.W.smooth J.read := by
  classical
  have ch : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
  intro x
  by_cases h : H.h x ∈ Ioo a c
  · have ev : ∀ᶠ y in 𝓝 x, y ∈ slab H.h a c :=
      (ch.continuousAt.eventually (isOpen_Ioo.eventually_mem h)).mono
        fun _ hy => Ioo_subset_Icc_self hy
    let f : C.W.X → slab H.h a c := fun y =>
      if hy : y ∈ slab H.h a c then ⟨y,hy⟩ else ⟨x,ev.self_of_nhds⟩
    have ef : Subtype.val ∘ f =ᶠ[𝓝 x] id := ev.mono fun y hy => by simp [f,hy]
    have cf : ContinuousAt f x := IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_id.congr ef.symm)
    have eq : (fun y => (J.e.symm (f y)).2.val) =ᶠ[𝓝 x] J.read :=
      ev.mono fun y hy => by simp [read,f,hy]
    refine ⟨continuousAt_pi.mpr fun _ =>
      (continuousAt_subtype_val.comp (J.e.symm.continuous.continuousAt.comp cf).snd).congr eq,?_⟩
    intro b hb hx
    have inv := JointTopology.TraceMorse.invPlot (S := C.W.smooth) hb hx
    have ct : Tendsto b.symm (𝓝 (b x)) (𝓝 x) := by
      simpa only [b.left_inv hx] using inv.1.tendsto
    have pl := (J.plots _ _ _ (J.e.symm ∘ f ∘ b.symm) (b x) rfl).mpr
      (Transport.charts_congr inv (by
        filter_upwards [ct.eventually ef] with y hy
        simp only [Function.comp_apply,J.e.apply_symm_apply]
        exact hy.symm))
    have g : Surgery.CrossingProof.Germ (b x) (fun y => (J.e.symm (f (b.symm y))).2.val) := pl.2
    obtain ⟨U,o,m,G,dG,eg⟩ := JointTopology.TraceMorse.fromPlot (f := J.read) hx
      (g.replace (eq.comp_tendsto ct))
    exact ⟨U,o,m,fun y _ => G y,contDiffOn_pi.mpr fun _ => dG,
      eg.mono fun _ he => funext fun _ => he⟩
  · have hm : H.h x ∉ Icc J.l J.r :=
      fun he => h ⟨J.low.trans_le he.1,he.2.trans_lt J.high⟩
    have eq : J.read =ᶠ[𝓝 x] H.h :=
      (ch.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem hm)).mono
        fun y hy => J.sameOutside y (.inl fun t => hy (Ioo_subset_Icc_self t))
    refine ⟨continuousAt_pi.mpr fun _ => ch.continuousAt.congr eq.symm,?_⟩
    intro b hb hx
    obtain ⟨U,o,m,G,dG,eg⟩ := (H.morse.1 x).2 b hb hx
    exact ⟨U,o,m,G,dG,eg.trans (eq.symm.mono fun _ he => funext fun _ => he)⟩

theorem band : Band (C := C) J.read (Icc a c) J.shift := by
  have ac := J.low.trans (J.mid.trans J.high)
  apply ofProduct J.laws (left_mem_Icc.mpr ac.le)
  unfold ProductAt
  rw [J.lower_eq]
  have eq : (fun p : level H.h a × Icc a c => J.shift p.1.val p.2.val) = Subtype.val ∘ J.e := by
    funext p
    let t : Icc a c := ⟨a,le_rfl,ac.le⟩
    exact (congrArg (fun y => J.shift y p.2.val) (J.start p.1 t rfl).symm).trans
      (J.shift_e (p.1,t) p.2)
  rw [eq]
  refine ⟨IsEmbedding.subtypeVal.comp J.e.isEmbedding,?_,J.plots⟩
  change range _ = slab J.read a c
  rw [J.range_eq,range_comp,J.e.surjective.range_eq,image_univ,Subtype.range_val]

theorem noncritical (p : level H.h a × Icc a c) :
    ¬IsCritical C.W.smooth J.read (J.e p).val := by
  rintro ⟨b,g,⟨hb,hx,U,ho,hu,hg,eq⟩,hz⟩
  let L : ℝ → ModelData.Euclidean 1 := fun t _ => t
  let S := {y : ModelData.Euclidean 1 | y 0 ∈ Icc a c}
  let i : Icc a c → S := fun t => ⟨L t.val,t.property⟩
  let f : S → level H.h a × Icc a c := fun y => (p.1,⟨y.val 0,y.property⟩)
  have dL : DifferentiableAt ℝ L p.2.val := by unfold L; fun_prop
  have ci : ContinuousAt i p.2 := IsInducing.subtypeVal.continuousAt_iff.mpr
    (dL.continuousAt.comp continuousAt_subtype_val)
  have const : charts C.W.smooth S (fun _ => p.1.val) (i p.2) :=
    ⟨continuousAt_const,fun b _ _ => ⟨univ,isOpen_univ,mem_univ _,fun _ => (b p.1.val).val,
      contDiffOn_const,EventuallyEq.rfl⟩⟩
  have pl := (J.plots _ 1 S f (i p.2) rfl).mp
    ⟨const,univ,isOpen_univ,mem_univ _,fun y => y 0,
      (contDiff_apply ℝ _ (0 : Fin 1)).contDiffOn,EventuallyEq.rfl⟩
  obtain ⟨V,ov,mv,G,hG,eG⟩ := pl.2 b hb hx
  have eg : (G ∘ L) p.2.val = (b (J.e p).val).val := eG.eq_of_nhds
  have dg := (hg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  rw [← eg] at dg hz
  have dG := ((hG.contDiffAt (ov.mem_nhds mv)).differentiableAt (by simp)).comp p.2.val dL
  have der := dg.hasFDerivAt.comp_hasDerivAt _ dG.hasDerivAt
  rw [hz,zero_apply] at der
  have same : ∀ᶠ t in 𝓝 p.2, (g ∘ G ∘ L) t.val = t.val := by
    filter_upwards [ci.eventually eG,ci.eventually (pl.1.eventually eq)] with t h1 h2
    exact (congrArg g h1).trans (h2.trans (J.read_e (p.1,t)))
  have es : g ∘ G ∘ L =ᶠ[𝓝[Icc a c] p.2.val] id := by
    rw [← map_nhds_subtype_val p.2]
    exact same
  have ud := uniqueDiffOn_Icc (J.low.trans (J.mid.trans J.high)) _ p.2.property
  exact one_ne_zero (ud.eq_deriv _ (hasDerivAt_id' _).hasDerivWithinAt
    (der.hasDerivWithinAt.congr_of_eventuallyEq es.symm same.self_of_nhds.symm))

theorem rep {x} (h : J.read x ∈ Icc a c) : ∃ p, (J.e p).val = x := by
  have hm : x ∈ slab H.h a c := J.range_eq ▸ (show x ∈ slab J.read a c from h)
  exact ⟨J.e.symm ⟨x,hm⟩,congrArg Subtype.val (J.e.apply_symm_apply _)⟩

theorem regularRead (x) (hx : x ∈ slab H.h a c) :
    ¬IsCritical C.W.smooth J.read x := by
  obtain ⟨p,rfl⟩ := J.rep (x := x) (show x ∈ slab J.read a c by rwa [J.range_eq])
  exact J.noncritical p

theorem install (J : SlabProduct H a c) (ha : 0 ≤ a) (hc : c ≤ 1) :
    ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c := by
  obtain ⟨w,hw,sm⟩ := exists_between (lt_min H.width.property.1 J.width.property.1)
  obtain ⟨wh,wj⟩ := lt_min_iff.mp sm
  let W : Radius := ⟨w,hw,wh.trans H.width.property.2⟩
  let strip := C.side '' {p | p.1.2.val < W.val}
  let L := stripᶜ ∩ slab H.h J.l J.r
  have ch : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
    (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
  have cl : IsCompact L := (C.compact W).inter_right (isClosed_Icc.preimage ch)
  have inH : MapsTo H.h L (Ioo a c) :=
    fun _ h => ⟨J.low.trans_le h.2.1,h.2.2.trans_lt J.high⟩
  have inG : MapsTo J.read L (Icc J.l J.r) := by
    intro x hx
    by_cases h : J.read x ∈ Ioo J.l J.r
    · exact Ioo_subset_Icc_self h
    rw [J.sameOutside x (.inr h)]
    exact hx.2
  have same : EqOn J.read H.h Lᶜ := by
    intro x hx
    by_cases h : H.h x ∈ Ioo J.l J.r
    · have hstrip : x ∈ strip := by
        by_contra hn
        exact hx ⟨hn,Ioo_subset_Icc_self h⟩
      obtain ⟨⟨p,v⟩,hp,rfl⟩ := hstrip
      have eq := (H.side p (lt_trans hp wh) v).1
      rw [eq] at h ⊢
      let u : Icc a c := ⟨v.val,(J.low.trans h.1).le,(h.2.trans J.high).le⟩
      obtain ⟨z,hz⟩ := J.marked p (lt_trans hp wj)
      rw [← hz u v rfl,J.read_e]
    exact J.sameOutside x (.inl h)
  let D : Change H a c := {
    support := L
    compact := cl
    inside := inH
    g := J.read
    smooth := J.smooth
    same := same
    values := fun _ hx => ⟨J.low.trans_le (inG hx).1,(inG hx).2.trans_lt J.high⟩
    nonsingular := fun x hx => J.regularRead x (Ioo_subset_Icc_self (inH hx)) }
  have covers (x) (hx : x ∈ slab H.h a c) (h : IsCritical C.W.smooth H.h x) :
      x ∈ D.support := by
    by_contra hn
    obtain ⟨b,g,⟨hb,hx',U,o,m,hg,e⟩,hz⟩ := h
    exact J.regularRead x hx ⟨b,g,⟨hb,hx',U,o,m,hg,e.trans (D.germ hn).symm⟩,hz⟩
  obtain ⟨l,al,ll⟩ := exists_between J.low
  obtain ⟨r,rr,rc⟩ := exists_between J.high
  have lr := ll.trans (J.mid.trans rr)
  refine Change.Bridge.install (D := D) {
    m := J.shift
    band := J.band
    l := l
    r := r
    left := al
    middle := lr
    right := rc
    before := fun _ hx => ⟨ll.trans_le hx.2.1,hx.2.2.trans_lt rr⟩
    after := fun _ hx => ⟨ll.trans_le (inG hx).1,(inG hx).2.trans_lt rr⟩
    lower := ?_
    upper := ?_
    radius := J.width
    side := ?_ } ha hc covers
  · intro x hx t ht
    obtain ⟨p,rfl⟩ := J.rep (x := x) ⟨hx.1,hx.2.trans (lr.trans rc).le⟩
    change J.read _ ∈ Icc a l at hx
    rw [J.read_e] at hx
    let v : Icc a c := ⟨t,ht.1,ht.2.trans (lr.trans rc).le⟩
    rw [J.shift_e p v]
    exact J.bottom p.1 p.2 v (hx.2.trans ll.le) (ht.2.trans ll.le)
  · intro x hx t ht
    obtain ⟨p,rfl⟩ := J.rep (x := x) ⟨(al.trans lr).le.trans hx.1,hx.2⟩
    change J.read _ ∈ Icc r c at hx
    rw [J.read_e] at hx
    let v : Icc a c := ⟨t,(al.trans lr).le.trans ht.1,ht.2⟩
    rw [J.shift_e p v]
    exact (J.top p.1 p.2 v (rr.le.trans hx.1) (rr.le.trans ht.1)).symm
  · intro p hp u v hu hv
    obtain ⟨z,hz⟩ := J.marked p hp
    rw [← hz ⟨u.val,hu⟩ u rfl,J.shift_e _ ⟨v.val,hv⟩]
    exact hz _ v rfl

end SlabProduct

theorem criticalTime {i j : ℕ} (R : Piece H a b i j)
    (x : C.W.X) (hx : x ∈ slab H.h a b) (h : IsCritical C.W.smooth H.h x) :
    H.h x = (a+b)/2 := by
  obtain ⟨z,hz,_,uniq⟩ := R.critical
  rw [(uniq x hx).mp h,R.time,hz]
  simp only [f,Prod.snd_zero,Prod.fst_zero,norm_zero]
  ring

include P Q
theorem regularCollars {l r : ℝ} (hl : l < (a+b)/2) (hr : (b+c)/2 < r) :
    regular C H.h a l ∧ regular C H.h r c := by
  have hab := P.interval.2.1
  have hbc := Q.interval.2.1
  constructor
  · intro x hx h
    have h1 := hx.2
    have := criticalTime P x ⟨hx.1,by linarith⟩ h
    linarith
  · intro x hx h
    have h1 := hx.1
    have := criticalTime Q x ⟨by linarith,hx.2⟩ h
    linarith

/- The given regular flow fills either short collar completely. -/
omit P Q in
private theorem collarOnto {l r t : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (reg : regular C H.h l r) (ht : t ∈ Icc l r)
    (x : C.W.X) (hx : x ∈ slab H.h l r) :
    ∃ y : level H.h t, H.flow.move y.val (H.h x) = x := by
  have h := (H.flow.travel l r hl hr reg).1 x hx t ht
  exact ⟨⟨_,h.1⟩,(h.2 _ hx).trans (H.flow.stay x)⟩

/-- A parametrization need only specify the old trajectories at the two
ends. Surjectivity on the top face suffices, with no inverse supplied. -/
theorem installParametrization
    (j : level H.h a × Icc a c → C.W.X)
    (emb : IsEmbedding j) (onto : range j = slab H.h a c)
    (plots : ∀ z, matchesAt (pair (plotsOn C (level H.h a)) (ambient Subtype.val))
      (charts C.W.smooth) j z)
    (F : level H.h a → level H.h c) (surj : Function.Surjective F)
    (lower : ∃ L : ℝ, a < L ∧ ∀ x (t : Icc a c), t.val ≤ L →
      j (x,t) = H.flow.move x.val t.val)
    (upper : ∃ R : ℝ, R < c ∧ ∀ x (t : Icc a c), R ≤ t.val →
      j (x,t) = H.flow.move (F x).val t.val)
    (side : ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val → ∃ x,
      ∀ (u : Icc a c) (v : unitInterval), u.val = v.val → j (x,u) = C.side (p,v)) :
    ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c := by
  obtain ⟨L,hL,lo⟩ := lower
  obtain ⟨R,hR,hi⟩ := upper
  obtain ⟨w,hw⟩ := side
  obtain ⟨ha,hab,_⟩ := P.interval
  obtain ⟨_,hbc,hc⟩ := Q.interval
  obtain ⟨l,al,ml⟩ := exists_between (lt_min hL (show a < (a+b)/2 by linarith))
  obtain ⟨r,mr,rc⟩ := exists_between (max_lt hR (show (b+c)/2 < c by linarith))
  obtain ⟨ll,lb⟩ := lt_min_iff.mp ml
  obtain ⟨rr,br⟩ := max_lt_iff.mp mr
  have lr : l < r := by linarith
  have hl : l ≤ 1 := by linarith
  have hr : 0 ≤ r := by linarith
  obtain ⟨regL,regR⟩ := regularCollars P Q lb br
  have left (x : level H.h a) := (H.flow.travel a l ha hl regL).1 x.val
    (show x.val ∈ slab H.h a l by
      change H.h x.val ∈ Icc a l
      rw [show H.h x.val = a from x.property]; exact ⟨le_rfl,al.le⟩)
  have right (x : level H.h a) := (H.flow.travel r c hr hc regR).1 (F x).val
    (show (F x).val ∈ slab H.h r c by
      change H.h (F x).val ∈ Icc r c
      rw [show H.h (F x).val = c from (F x).property]; exact ⟨rc.le,le_rfl⟩)
  let e : level H.h a × Icc a c ≃ₜ slab H.h a c :=
    emb.toHomeomorph.trans (Homeomorph.setCongr onto)
  have ends (p : level H.h a × Icc a c)
      (h : H.h (j p) ∉ Ioo l r ∨ p.2.val ∉ Ioo l r) : H.h (j p) = p.2.val := by
    rcases p with ⟨x,u⟩
    have mem : H.h (j (x,u)) ∈ Icc a c := show j (x,u) ∈ slab H.h a c by
      rw [← onto]; exact mem_range_self _
    rcases h with h|h
    · let v : Icc a c := ⟨_,mem⟩
      rcases not_and_or.mp h with h|h
      · have hv : v.val ≤ l := le_of_not_gt h
        obtain ⟨y,hy⟩ := collarOnto ha hl regL (left_mem_Icc.mpr al.le)
          (j (x,u)) ⟨mem.1,hv⟩
        have eq : (y,v) = (x,u) := emb.injective ((lo y v (hv.trans ll.le)).trans hy)
        exact congrArg (fun z => z.2.val) eq
      · have hv : r ≤ v.val := le_of_not_gt h
        obtain ⟨y,hy⟩ := collarOnto hr hc regR (right_mem_Icc.mpr rc.le)
          (j (x,u)) ⟨hv,mem.2⟩
        obtain ⟨z,rfl⟩ := surj y
        have eq : (z,v) = (x,u) := emb.injective ((hi z v (rr.le.trans hv)).trans hy)
        exact congrArg (fun z => z.2.val) eq
    · rcases not_and_or.mp h with h|h
      · have hu : u.val ≤ l := le_of_not_gt h
        rw [lo x u (hu.trans ll.le)]
        exact (left x _ ⟨u.property.1,hu⟩).1
      · have hu : r ≤ u.val := le_of_not_gt h
        rw [hi x u (rr.le.trans hu)]
        exact (right x _ ⟨hu,u.property.2⟩).1
  refine SlabProduct.install (H := H) {
    e := e
    plots := plots
    l := l
    r := r
    low := al
    mid := lr
    high := rc
    start := ?_
    ends := ends
    bottom := ?_
    top := ?_
    width := w
    marked := hw } ha hc
  · intro x t ht
    change j (x,t) = x.val
    exact (lo x t (ht.trans_le hL.le)).trans ((congrArg (H.flow.move x.val)
      (ht.trans (show H.h x.val = a from x.property).symm)).trans (H.flow.stay x.val))
  · intro x u v hu hv
    change H.flow.move (j (x,u)) v.val = j (x,v)
    rw [lo x u (hu.trans ll.le),lo x v (hv.trans ll.le)]
    exact (left x _ ⟨u.property.1,hu⟩).2 _ ⟨v.property.1,hv⟩
  · intro x u v hu hv
    change H.flow.move (j (x,u)) v.val = j (x,v)
    rw [hi x u (rr.le.trans hu),hi x v (rr.le.trans hv)]
    exact (right x _ ⟨hu,u.property.2⟩).2 _ ⟨hv,v.property.2⟩


omit P Q
namespace Middle
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invariance of domain with an arbitrary ambient manifold model.
The domain is open in a vector space of the full dimension. -/
theorem openImage (dim : Module.finrank ℝ E = d+1)
    {U : Set E} (ho : IsOpen U) (j : U → C.W.X)
    (cj : Continuous j) (ij : Function.Injective j) : IsOpen (range j) := by
  let e : E ≃L[ℝ] V (d+1) := ContinuousLinearEquiv.ofFinrankEq (by simp [dim])
  let L := (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,rfl⟩
  obtain ⟨b,_,hb⟩ := C.W.smooth.smoothStructure.property.1.1 (j p)
  let D := Subtype.val '' (j ⁻¹' b.source)
  have od : IsOpen D := ho.isOpenMap_subtype_val _ (b.open_source.preimage cj)
  let i : D → U := fun z => ⟨z.val,by
    obtain ⟨x,_,hx⟩ := z.property
    rw [← hx]; exact x.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have hi (z : D) : j (i z) ∈ b.source := by
    obtain ⟨x,hx,he⟩ := z.property
    rw [show i z = x from Subtype.ext he.symm]
    exact hx
  let g : D → V (d+1) := fun z => L (b (j (i z))).val
  have cg : Continuous g := L.continuous.comp (continuous_subtype_val.comp
    (b.continuousOn.comp_continuous (cj.comp ci) hi))
  have ig : Function.Injective g := by
    intro x y h
    have eq := ij (b.injOn (hi x) (hi y) (Subtype.ext (L.injective h)))
    exact Subtype.ext (congrArg (fun z : U => z.val) eq)
  let T := e.toHomeomorph.image D
  have op := (P202.InvarianceDomain.isOpenMap_injection d _ (e.toHomeomorph.isOpenMap _ od)
    (g ∘ T.symm) (cg.comp T.symm.continuous) (ig.comp T.symm.injective)).isOpen_range
  have ct : ContinuousAt (fun y => L (b y).val) (j p) :=
    L.continuous.continuousAt.comp (continuousAt_subtype_val.comp (b.continuousAt hb))
  have hm : L (b (j p)).val ∈ range (g ∘ T.symm) := by
    refine ⟨T ⟨p.val,⟨p,hb,rfl⟩⟩,?_⟩
    rw [Function.comp_apply,T.symm_apply_apply]
  filter_upwards [ct.preimage_mem_nhds (op.mem_nhds hm),b.open_source.mem_nhds hb] with y hy hby
  obtain ⟨v,hv⟩ := hy
  exact ⟨i (T.symm v),b.injOn (hi _) hby (Subtype.ext (L.injective hv))⟩

include P Q in
theorem band :
    ∃ l r : ℝ, 0 ≤ l ∧ l < b ∧ b < r ∧ r ≤ 1 ∧ regular C H.h l r := by
  obtain ⟨ha,hab,_⟩ := P.interval
  obtain ⟨_,hbc,hc⟩ := Q.interval
  obtain ⟨l,hl,lb⟩ := exists_between (show (a+b)/2 < b by linarith)
  obtain ⟨r,br,hr⟩ := exists_between (show b < (b+c)/2 by linarith)
  refine ⟨l,r,by linarith,lb,br,by linarith,?_⟩
  intro x hx h
  obtain ⟨hx1,hx2⟩ := hx
  rcases le_total (H.h x) b with h1|h1
  · have := criticalTime P x ⟨by linarith,h1⟩ h
    linarith
  · have := criticalTime Q x ⟨h1,by linarith⟩ h
    linarith

/- Use the additional regular time coordinate for invariance of domain
on a level, without choosing a manifold structure on that level. -/
include P Q in
theorem levelOpen (dim : Module.finrank ℝ E = d)
    {U : Set E} (ho : IsOpen U) (j : U → C.W.X)
    (cj : Continuous j) (ij : Function.Injective j)
    (hj : ∀ x, H.h (j x) = b) :
    IsOpen (Subtype.val ⁻¹' range j : Set (level H.h b)) := by
  obtain ⟨l,r,hl,lb,br,hr,reg⟩ := band P Q
  have hb : b ∈ Icc l r := ⟨lb.le,br.le⟩
  obtain ⟨tr,prod⟩ := H.flow.travel _ _ hl hr reg
  let F := fun p : level H.h b × Icc l r => H.flow.move p.1.val p.2.val
  have emb : IsEmbedding F := (prod b hb).1
  let D := U ×ˢ Ioo l r
  let f : D → level H.h b × Icc l r := fun x =>
    (⟨j ⟨x.val.1,x.property.1⟩,hj _⟩,⟨x.val.2,Ioo_subset_Icc_self x.property.2⟩)
  have cf : Continuous f := by unfold f; fun_prop
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    exact Prod.ext (congrArg (fun t : U => t.val)
      (ij (congrArg (fun z => z.1.val) e))) (congrArg (fun z => z.2.val) e)
  have op := openImage (C := C) (E := E × ℝ) (by simp [Module.finrank_prod,dim])
    (ho.prod isOpen_Ioo) (F ∘ f) (emb.continuous.comp cf) (emb.injective.comp inj)
  suffices (Subtype.val ⁻¹' range j : Set (level H.h b)) = Subtype.val ⁻¹' range (F ∘ f) by
    rw [this]
    exact op.preimage continuous_subtype_val
  ext y
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨⟨(x.val,b),x.property,lb,br⟩,?_⟩
    change H.flow.move (j x) b = y.val
    exact (congrArg (H.flow.move (j x)) (hj x).symm).trans ((H.flow.stay _).trans hx)
  · rintro ⟨x,hx⟩
    let z : U := ⟨x.val.1,x.property.1⟩
    change H.flow.move (j z) x.val.2 = y.val at hx
    have ht := (tr (j z) (show H.h (j z) ∈ Icc l r by rw [hj]; exact hb)
      _ (Ioo_subset_Icc_self x.property.2)).1
    have eq : x.val.2 = H.h (j z) :=
      ht.symm.trans ((congrArg H.h hx).trans ((show H.h y.val = b from y.property).trans (hj z).symm))
    rw [eq,H.flow.stay] at hx
    exact ⟨z,hx⟩

def patch {i j : ℕ} (e : Coordinates i) : Set (V i × V j) :=
  e.target ×ˢ {v | ‖v‖ < 1}

theorem patchOpen {i j : ℕ} (e : Coordinates i) : IsOpen (patch (j := j) e) :=
  e.open_target.prod (isOpen_lt continuous_norm continuous_const)

theorem patchZero {i j : ℕ} {e : Coordinates i} (he : Chart e) :
    (0 : V i × V j) ∈ patch e := ⟨he.1,by change ‖(0 : V j)‖ < 1; simp⟩

theorem paramOn {i j : ℕ} (e : Coordinates i) :
    ContinuousOn (@param i j e) (patch e) := by
  refine (e.symm.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk ?_
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  exact continuousOn_snd.congr fun x hx => by
    change (Crossing.disk x.2).val = x.2
    simp [Crossing.disk,show ‖x.2‖ ≤ 1 from le_of_lt hx.2]

theorem paramId {i j : ℕ} {e : Coordinates i} {x : V i × V j} (hx : x ∈ patch e) :
    readWall e (param e x) = x := by
  refine Prod.ext (e.right_inv hx.1) ?_
  change (Crossing.disk x.2).val = x.2
  simp [Crossing.disk,show ‖x.2‖ ≤ 1 from le_of_lt hx.2]

theorem paramPlot {i j n : ℕ} {e : Coordinates i} (he : Chart e)
    {S : Set (ModelData.Euclidean n)} {p : S → V i × V j} {z : S}
    (h : Germ z p) (hz : p z ∈ patch e) :
    wallPlots (i+1) j S (param e ∘ p) z := by
  have cp := ((paramOn e).continuousAt ((patchOpen e).mem_nhds hz)).comp h.cont
  have ev := h.cont.eventually ((patchOpen e).eventually_mem hz)
  have fst : Germ z (fun y => (param e (p y)).1.val) :=
    (he.2 (fun y => (param e (p y)).1) z cp.fst (e.map_target hz.1)).mpr
      (h.fst.replace (ev.mono fun _ hy => (congrArg Prod.fst (paramId hy)).symm))
  have snd : Germ z (fun y => (param e (p y)).2.val) :=
    h.snd.replace (ev.mono fun _ hy => (congrArg Prod.snd (paramId hy)).symm)
  exact fst.pair snd

include P Q in
theorem freeNear (v : HandleData.Sphere (q+1)) :
    ∀ᶠ x in 𝓝 (P.free (v,Crossing.disk 0)), H.h x = b → x ∈ range P.free := by
  obtain ⟨e,he,hv⟩ := JointTopology.Surgery.centered v
  let U := patch (j := k) e
  let f := fun x : U => P.free (param e x.val)
  have cf : Continuous f := P.right.1.continuous.comp (continuousOn_iff_continuous_domRestrict.mp
    (paramOn (j := k) e))
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((paramId x.property).symm.trans ((congrArg (readWall e)
      (P.right.1.injective h)).trans (paramId y.property)))
  have dim := P.dim
  have op := levelOpen P Q (E := V q × V k) (by simp [Module.finrank_prod]; omega)
    (patchOpen e) f cf inj (fun x => P.right.2.1 (mem_range_self _))
  obtain ⟨D,od,eq⟩ := isOpen_induced_iff.mp op
  have h0 : P.free (v,Crossing.disk 0) ∈ D := by
    let z : level H.h b := ⟨_,P.right.2.1 (mem_range_self (v,Crossing.disk 0))⟩
    change z ∈ Subtype.val ⁻¹' D
    rw [eq]
    exact ⟨⟨0,patchZero he⟩,congrArg P.free (Prod.ext hv rfl)⟩
  filter_upwards [od.eventually_mem h0] with x hx
  intro h
  have hm : (⟨x,h⟩ : level H.h b) ∈ Subtype.val ⁻¹' D := hx
  rw [eq] at hm
  obtain ⟨p,hp⟩ := hm
  exact ⟨_,hp⟩

include P Q
/-- The lower normal projection as a smooth germ on the *thickened*
upper foot. No regularity of an arbitrarily selected inverse off its
image is needed. -/
theorem normalProjection (ho : Once P Q) :
    ∃ (e : Coordinates k) (N : V k × V q → V k), Chart e ∧ NearSmooth N ∧
      (∀ᶠ x in 𝓝 (0 : V k), N (x,0) = x) ∧
      (∀ t, (∃ v, P.free (v,Crossing.disk 0) = Q.foot (t,Crossing.disk 0)) ↔ t = e.symm 0) ∧
      ∀ᶠ z in 𝓝 (0 : V k × V q), ∃ w, P.free w = Q.foot (param e z) ∧ w.2.val = N z := by
  obtain ⟨e,he,unq,graph⟩ := normalCoordinates P Q ho
  obtain ⟨v,hv⟩ := graph.self_of_nhds
  let j := Q.foot ∘ (@param k q e)
  have j0 : P.free (v,Crossing.disk 0) = j 0 := hv
  have cj : ContinuousAt j 0 := Q.left.1.continuous.continuousAt.comp (param_cont he)
  let A := j ⁻¹' range P.free
  have ha : A ∈ 𝓝 0 := by
    have near := freeNear P Q v
    rw [j0] at near
    exact (cj.eventually near).mono fun z hz => hz (Q.left.2.1 (mem_range_self _))
  let : Nonempty (Wall (q+1) k) := ⟨(v,Crossing.disk 0)⟩
  let W := Function.invFun P.free ∘ j
  have hit (z) (hz : z ∈ A) : P.free (W z) = j z := Function.invFun_eq hz
  obtain ⟨N,hN,readN⟩ := fromTests A (mem_of_mem_nhds ha) (fun z => (W z).2.val) (by
    intro n S p y hy hp h
    have hq := (Q.left.2.2 _ n S (param e ∘ p) y rfl).mp
      (paramPlot he h (by rw [hy]; exact patchZero he))
    have eq : Q.foot ∘ param e ∘ p = P.free ∘ W ∘ p :=
      funext fun x => (hit _ (hp x)).symm
    rw [eq] at hq
    have hw : Germ y (fun x => ((W (p x)).1.val,(W (p x)).2.val)) :=
      (P.right.2.2 _ n S (W ∘ p) y rfl).mpr hq
    exact hw.snd)
  have read : ∀ᶠ z in 𝓝 (0 : V k × V q), P.free (W z) = j z ∧ (W z).2.val = N z := by
    filter_upwards [ha,readN] with z hz heq
    exact ⟨hit z hz,(heq hz).symm⟩
  refine ⟨e,N,he,hN,?_,unq,read.mono fun z h => ⟨W z,h⟩⟩
  have ct : Tendsto (fun x : V k => (x,(0 : V q))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [graph,ct.eventually read,disk_near] with x hx hr hd
  obtain ⟨u,hu⟩ := hx
  have eq := P.right.1.injective (hr.1.trans hu.symm)
  exact hr.2.symm.trans ((congrArg (fun w => w.2.val) eq).trans hd)

/-- Simultaneous normal coordinates. The two projections are read in the
original marked walls, so no independent choice of framing is hidden. -/
structure Box (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q) where
  U : Set (V k × V q)
  op : IsOpen U
  zero : 0 ∈ U
  lower : U → Wall (q+1) k
  upper : U → Wall (k+1) q
  same : ∀ x, P.free (lower x) = Q.foot (upper x)
  fst : ∀ x, (lower x).2.val = x.val.1
  snd : ∀ x, (upper x).2.val = x.val.2
  smooth : ∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) (Q.foot ∘ upper) z
  continuous : Continuous (Q.foot ∘ upper)

open scoped ContDiff in
theorem box (ho : Once P Q) : Nonempty (Box P Q) := by
  obtain ⟨e,N,he,hN,axis,_,read⟩ := normalProjection P Q ho
  obtain ⟨A,⟨D,od,hd,dA⟩,a0,_,inv⟩ := solve N hN axis
  let f := fun p : V k × V q => (A p,p.2)
  have f0 : f 0 = 0 := Prod.ext a0 rfl
  have df : ContDiffOn ℝ ∞ f D := dA.prodMk contDiffOn_snd
  have cf : Tendsto f (𝓝 0) (𝓝 0) := by
    have ht := (df.continuousOn.continuousAt (od.mem_nhds hd)).tendsto
    rwa [f0] at ht
  have ev : ∀ᶠ z in 𝓝 (0 : V k × V q), z ∈ D ∧ f z ∈ patch e ∧
      ∃ w, P.free w = Q.foot (param e (f z)) ∧ w.2.val = z.1 := by
    filter_upwards [od.eventually_mem hd,cf.eventually ((patchOpen e).eventually_mem (patchZero he)),
      cf.eventually read,inv] with z hz hm hr hi
    obtain ⟨w,hw,eq⟩ := hr
    exact ⟨hz,hm,w,hw,eq.trans hi⟩
  obtain ⟨U,hU,ou,hu⟩ := mem_nhds_iff.mp ev
  let g : U → V k × V q := fun x => f x.val
  have sub (x : U) : x.val ∈ D := (hU x.property).1
  have mem (x : U) : g x ∈ patch e := (hU x.property).2.1
  choose w hw using (show ∀ x : U, ∃ w, P.free w = Q.foot (param e (g x)) ∧
    w.2.val = x.val.1 from fun x => (hU x.property).2.2)
  have snd (x : U) : (param e (g x)).2.val = x.val.2 :=
    congrArg Prod.snd (paramId (mem x))
  have cg : Continuous g := df.continuousOn.comp_continuous continuous_subtype_val sub
  refine ⟨⟨U,ou,hu,w,param e ∘ g,fun x => (hw x).1,fun x => (hw x).2,snd,?_,
    Q.left.1.continuous.comp ((paramOn e).comp_continuous cg mem)⟩⟩
  intro z n S p y _
  constructor
  · intro h
    have h1 : Germ y (fun t => (p t).val) := h
    have h2 : Germ y (g ∘ p) := h1.onMap od (sub _) df
    exact (Q.left.2.2 _ n S (param e ∘ g ∘ p) y rfl).mp (paramPlot he h2 (mem _))
  · intro h
    have hq : Germ y (fun t => ((param e (g (p t))).1.val,(param e (g (p t))).2.val)) :=
      (Q.left.2.2 _ n S (param e ∘ g ∘ p) y rfl).mpr h
    have eq : (Q.foot ∘ param e ∘ g) ∘ p = P.free ∘ w ∘ p :=
      funext fun t => (hw (p t)).1.symm
    rw [eq] at h
    have hp : Germ y (fun t => ((w (p t)).1.val,(w (p t)).2.val)) :=
      (P.right.2.2 _ n S (w ∘ p) y rfl).mpr h
    exact (hp.snd.pair hq.snd).replace
      (Eventually.of_forall fun t => Prod.ext (hw (p t)).2 (snd (p t)))

namespace Box
variable {P Q} (B : Box P Q)

def chart (x : B.U) : level H.h b :=
  ⟨Q.foot (B.upper x),Q.left.2.1 (mem_range_self _)⟩

theorem read {x : B.U} {w z} (hl : P.free w = (B.chart x).val)
    (hr : Q.foot z = (B.chart x).val) : x.val = (w.2.val,z.2.val) := by
  have ew := P.right.1.injective (hl.trans (B.same x).symm)
  have ez := Q.left.1.injective hr
  rw [ew,ez,B.fst,B.snd]

theorem inj : Function.Injective B.chart := by
  intro x y h
  have e := congrArg Subtype.val h
  exact Subtype.ext ((B.read (x := y) ((B.same x).trans e) e).trans
    (Prod.ext (B.fst x) (B.snd x))).symm

theorem openChart : IsOpenEmbedding B.chart := by
  have cont : Continuous B.chart := B.continuous.subtype_mk _
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap cont B.inj ?_
  intro S hs
  let D := Subtype.val '' S
  have od : IsOpen D := B.op.isOpenMap_subtype_val S hs
  let i : D → B.U := fun x => ⟨x.val,by
    obtain ⟨z,_,ez⟩ := x.property
    rw [← ez]; exact z.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have ii : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : B.U => z.val) h)
  let f := Subtype.val ∘ B.chart ∘ i
  have dim := P.dim
  have op := levelOpen P Q (E := V k × V q) (by simp [Module.finrank_prod]; omega) od
    f (continuous_subtype_val.comp (cont.comp ci))
    (Subtype.val_injective.comp (B.inj.comp ii)) (fun x => (B.chart (i x)).property)
  suffices B.chart '' S = Subtype.val ⁻¹' range f by rw [this]; exact op
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,z,hz,rfl⟩,rfl⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz,ez⟩ := x.property
    exact ⟨z,hz,(congrArg B.chart (show z = i x from Subtype.ext ez)).trans (Subtype.ext hx)⟩

theorem product : openProduct (ambient Subtype.val) (plotsOn C (level H.h b)) B.chart :=
  ⟨B.openChart,B.smooth⟩

def origin : B.U := ⟨0,B.zero⟩

theorem center (ho : Once P Q) {w z} (h : P.free w = Q.foot z)
    (hw : w.2.val = 0) (hz : z.2.val = 0) : Q.foot z = (B.chart B.origin).val := by
  obtain ⟨e,_,unq,_⟩ := ho
  have ew : w.2 = Crossing.disk 0 := Subtype.ext (hw.trans disk_zero.symm)
  have ez : z.2 = Crossing.disk 0 := Subtype.ext (hz.trans disk_zero.symm)
  have e1 : (B.lower B.origin).2 = Crossing.disk 0 :=
    Subtype.ext ((B.fst _).trans disk_zero.symm)
  have e2 : (B.upper B.origin).2 = Crossing.disk 0 :=
    Subtype.ext ((B.snd _).trans disk_zero.symm)
  have meet (p : Wall (q+1) k) (t : Wall (k+1) q) (hp : P.free p = Q.foot t)
      (h1 : p.2 = Crossing.disk 0) (h2 : t.2 = Crossing.disk 0) : t.1 = e.symm 0 := by
    apply (unq _).mp
    exact ⟨p.1,by rw [← h1,← h2]; exact hp⟩
  exact congrArg Q.foot (Prod.ext ((meet _ _ h ew ez).trans
    (meet _ _ (B.same B.origin) e1 e2).symm) (ez.trans e2.symm))

/-- After simultaneous shrinking, *every* coincidence of the two marked
walls is parametrized by its pair of normal vectors. -/
theorem noOtherBranch (ho : Once P Q) :
    ∀ᶠ p in 𝓝 (0 : V k × V q), ∀ w z, P.free w = Q.foot z →
      (w.2.val,z.2.val) = p → ∃ x : B.U, x.val = p ∧ B.lower x = w ∧ B.upper x = z := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere (k+1)) := Surgery.Radial.sphereCompact
  let := diskCompact k
  let := diskCompact q
  let D := Wall (q+1) k × Wall (k+1) q
  let Z : D → level H.h b := fun p => ⟨Q.foot p.2,Q.left.2.1 (mem_range_self _)⟩
  have cz : Continuous Z := (Q.left.1.continuous.comp continuous_snd).subtype_mk _
  let Bad : Set D := {p | P.free p.1 = Q.foot p.2} ∩ Z ⁻¹' (range B.chart)ᶜ
  have bc : IsCompact Bad :=
    ((isClosed_eq (P.right.1.continuous.comp continuous_fst)
      (Q.left.1.continuous.comp continuous_snd)).inter
      (B.openChart.isOpen_range.isClosed_compl.preimage cz)).isCompact
  let proj : D → V k × V q := fun p => (p.1.2.val,p.2.2.val)
  have closed := (bc.image (show Continuous proj by unfold proj; fun_prop)).isClosed
  have hn : (0 : V k × V q) ∉ proj '' Bad := by
    rintro ⟨p,⟨he,hm⟩,hz⟩
    exact hm ⟨B.origin,Subtype.ext (B.center ho he (congrArg Prod.fst hz)
      (congrArg Prod.snd hz)).symm⟩
  filter_upwards [closed.isOpen_compl.eventually_mem hn] with p hp
  intro w z he eq
  have hit : Z (w,z) ∈ range B.chart := by
    by_contra h
    exact hp ⟨(w,z),⟨he,h⟩,eq⟩
  obtain ⟨x,hx⟩ := hit
  have h : Q.foot z = (B.chart x).val := congrArg Subtype.val hx.symm
  exact ⟨x,(B.read (he.trans h) h).trans eq,P.right.1.injective
    ((B.same x).trans (he.trans h).symm),Q.left.1.injective h.symm⟩

theorem uniform (ho : Once P Q) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x : V k, ‖x‖ ≤ δ → ∀ y : V q, ‖y‖ ≤ δ →
      ∃ p : B.U, p.val = (x,y) ∧ ∀ w z, w.2.val = x → z.2.val = y →
        (P.free w = Q.foot z ↔ B.lower p = w ∧ B.upper p = z) := by
  obtain ⟨s,hs,inc⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (B.op.mem_nhds B.zero) (B.noOtherBranch ho))
  obtain ⟨δ,hδ,sm⟩ := exists_between (lt_min hs zero_lt_one)
  obtain ⟨ds,d1⟩ := lt_min_iff.mp sm
  refine ⟨δ,hδ,d1,?_⟩
  intro x hx y hy
  have hm := inc (show (x,y) ∈ Metric.ball (0 : V k × V q) s by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact (max_le hx hy).trans_lt ds)
  let p : B.U := ⟨(x,y),hm.1⟩
  refine ⟨p,rfl,?_⟩
  intro w z ew ez
  constructor
  · intro h
    obtain ⟨u,hu,e1,e2⟩ := hm.2 w z h (Prod.ext ew ez)
    rw [show p = u from Subtype.ext hu.symm]
    exact ⟨e1,e2⟩
  · rintro ⟨rfl,rfl⟩
    exact B.same p

theorem upperProduct : openProduct (ambient Subtype.val) (wallPlots (k+1) q) B.upper := by
  let j : Wall (k+1) q → level H.h b := fun w => ⟨_,Q.left.2.1 (mem_range_self w)⟩
  have cj : Continuous j := Q.left.1.continuous.subtype_mk _
  have cu := Q.left.1.isInducing.continuous_iff.mpr B.continuous
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap cu ?_ ?_,?_⟩
  · exact fun _ _ h => B.inj (congrArg j h)
  · intro S hs
    have e : B.upper '' S = j ⁻¹' (B.chart '' S) := by
      ext w
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,h⟩
        exact ⟨x,hx,Q.left.1.injective (congrArg Subtype.val h)⟩
    rw [e]
    exact (B.openChart.isOpenMap S hs).preimage cj
  · intro z n S f x hx
    exact (B.smooth _ n S f x hx).trans (Q.left.2.2 _ n S (B.upper ∘ f) x rfl).symm

theorem lowerProduct : openProduct (ambient Subtype.val) (wallPlots (q+1) k) B.lower := by
  let j : Wall (q+1) k → level H.h b := fun w => ⟨_,P.right.2.1 (mem_range_self w)⟩
  have cj : Continuous j := P.right.1.continuous.subtype_mk _
  have eq : P.free ∘ B.lower = Q.foot ∘ B.upper := funext B.same
  have cu : Continuous B.lower := P.right.1.isInducing.continuous_iff.mpr (eq.symm ▸ B.continuous)
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap cu ?_ ?_,?_⟩
  · intro x y h
    exact B.inj (Subtype.ext ((B.same x).symm.trans ((congrArg P.free h).trans (B.same y))))
  · intro S hs
    have e : B.lower '' S = j ⁻¹' (B.chart '' S) := by
      ext w
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,Subtype.ext (B.same x).symm⟩
      · rintro ⟨x,hx,h⟩
        exact ⟨x,hx,P.right.1.injective ((B.same x).trans (congrArg Subtype.val h))⟩
    rw [e]
    exact (B.openChart.isOpenMap S hs).preimage cj
  · intro z n S f x hx
    have hs := B.smooth _ n S f x hx
    rw [← eq] at hs
    exact hs.trans (P.right.2.2 _ n S (B.lower ∘ f) x rfl).symm

end Box
end Middle

namespace Alignment
open private JointTopology.Surgery.projectionChart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

variable {i j : ℕ} {U : Set (V i × V j)}
  {W : U → Wall (i+1) j}

/-- Restrict the simultaneous chart to the zero section and use that
restriction as the new coordinates on the sphere. -/
theorem axisChart (o : IsOpen U) (h : (0 : V i × V j) ∈ U)
    (pw : openProduct (ambient Subtype.val) (wallPlots (i+1) j) W)
    (fixed : ∀ z, (W z).2.val = z.val.2) :
    ∃ e : Coordinates i, Chart e ∧ e.symm 0 = (W ⟨0,h⟩).1 ∧
      ∀ᶠ x in 𝓝 (0 : V i), ∀ z : U, z.val = (x,0) → (W z).1 = e.symm x := by
  let a := fun x : HandleData.Sphere (i+1) => (x,Crossing.disk (0 : V j))
  have ca : Continuous a := continuous_id.prodMk continuous_const
  let D := a ⁻¹' range W
  have od : IsOpen D := pw.1.isOpen_range.preimage ca
  have h0 : (W ⟨0,h⟩).1 ∈ D :=
    ⟨⟨0,h⟩,Prod.ext rfl (Subtype.ext ((fixed _).trans disk_zero.symm))⟩
  let z : D := ⟨_,h0⟩
  let g : D → U := fun x => pw.1.toIsEmbedding.toHomeomorph.symm ⟨a x.val,x.property⟩
  have eq (x : D) : W (g x) = a x.val :=
    congrArg Subtype.val (pw.1.toIsEmbedding.toHomeomorph.apply_symm_apply _)
  have cg : Continuous g := pw.1.toIsEmbedding.isInducing.continuous_iff.mpr
    ((ca.comp continuous_subtype_val).congr fun x => (eq x).symm)
  let r : D → V i := fun x => (g x).val.1
  have gr (x : D) : (g x).val = (r x,0) := by
    refine Prod.ext rfl ?_
    exact (fixed (g x)).symm.trans ((congrArg (fun p => p.2.val) (eq x)).trans disk_zero)
  have gi : Function.Injective g := by
    intro x y e
    exact Subtype.ext (congrArg Prod.fst ((eq x).symm.trans ((congrArg W e).trans (eq y))))
  have cr : Continuous r := (continuous_subtype_val.comp cg).fst
  have op : IsOpenEmbedding r := by
    have emb : IsEmbedding r := by
      have eg : IsEmbedding g := IsEmbedding.of_comp cg pw.1.continuous (by
        rw [show W ∘ g = a ∘ Subtype.val from funext eq]
        exact (IsEmbedding.of_comp (g := Prod.fst) ca continuous_fst IsEmbedding.id).comp
          IsEmbedding.subtypeVal)
      apply IsEmbedding.of_comp cr (show Continuous (fun x : V i => (x,(0 : V j))) by fun_prop)
      rw [show (fun x : V i => (x,(0 : V j))) ∘ r = Subtype.val ∘ g from
        funext fun x => (gr x).symm]
      exact IsEmbedding.subtypeVal.comp eg
    refine ⟨emb,?_⟩
    have er : range r = (fun x : V i => (x,(0 : V j))) ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact show (r y, (0 : V j)) ∈ U from (gr y) ▸ (g y).property
      · intro hx
        let w : U := ⟨(x,0),hx⟩
        have hw : W w = a (W w).1 :=
          Prod.ext rfl (Subtype.ext ((fixed _).trans disk_zero.symm))
        let y : D := ⟨(W w).1,w,hw⟩
        have gy := pw.1.injective ((eq y).trans hw.symm)
        exact ⟨y,congrArg (fun p : U => p.val.1) gy⟩
    rw [er]
    exact o.preimage (by fun_prop)
  have test : openProduct (ambient (fun x : D => x.val.val)) (ambient id) r := by
    refine ⟨op,?_⟩
    intro d n S p y _
    have e := pw.2 _ n S (g ∘ p) y rfl
    have ep : W ∘ g ∘ p = a ∘ Subtype.val ∘ p := funext fun t => eq (p t)
    rw [ep] at e
    constructor
    · intro h1
      have hx : Germ y (fun t => (p t).val.val) := h1
      have hz : Germ y (fun _ => (Crossing.disk (0 : V j)).val) :=
        ⟨univ,isOpen_univ,mem_univ _,fun _ => _,contDiffOn_const,EventuallyEq.rfl⟩
      have hv : Germ y (fun t => (g (p t)).val) := e.mpr (hx.pair hz)
      exact hv.fst
    · intro h1
      have hx : Germ y (r ∘ p) := h1
      have hz : Germ y (fun _ => (0 : V j)) :=
        ⟨univ,isOpen_univ,mem_univ _,fun _ => _,contDiffOn_const,EventuallyEq.rfl⟩
      have hv : Germ y (fun t => ((p t).val.val,(Crossing.disk (0 : V j)).val)) :=
        e.mp ((hx.pair hz).replace (Eventually.of_forall fun t => (gr (p t)).symm))
      exact hv.fst
  have gz : g z = ⟨0,h⟩ := pw.1.injective ((eq z).trans
    (Prod.ext rfl (Subtype.ext (disk_zero.trans (fixed ⟨0,h⟩).symm))))
  have rz : r z = 0 := congrArg (fun p : U => p.val.1) gz
  obtain ⟨e,he,hz,localEq⟩ := JointTopology.Surgery.projectionChart od r test z rz
  refine ⟨e,he,hz,?_⟩
  filter_upwards [localEq] with x hx
  obtain ⟨p,ep,rp⟩ := hx
  intro u hu
  have gu : g p = u := Subtype.ext (by rw [gr,rp,hu])
  rw [← gu,eq,ep]

theorem angularGerm (o : IsOpen U) (h : (0 : V i × V j) ∈ U)
    (pw : openProduct (ambient Subtype.val) (wallPlots (i+1) j) W)
    (fixed : ∀ z, (W z).2.val = z.val.2) :
    ∃ (e : Coordinates i) (G : V i × V j → V i), Chart e ∧ NearSmooth G ∧
      (∀ᶠ x in 𝓝 (0 : V i), G (x,0) = x) ∧
      ∀ᶠ p in 𝓝 (0 : V i × V j), ∀ z : U, z.val = p → (W z).1 = e.symm (G p) := by
  classical
  obtain ⟨e,he,at0,ax⟩ := axisChart o h pw fixed
  let b : U := ⟨0,h⟩
  let f : V i × V j → U := fun x => if hx : x ∈ U then ⟨x,hx⟩ else b
  have ef : ∀ᶠ p in 𝓝 (0 : V i × V j), (f p).val = p :=
    (o.eventually_mem h).mono fun p hp => by simp [f,hp]
  have f0 : f 0 = b := Subtype.ext ef.self_of_nhds
  have src : (W (f 0)).1 ∈ e.source := by rw [f0,← at0]; exact e.map_target he.1
  have cf : ContinuousAt f 0 := IsInducing.subtypeVal.continuousAt_iff.mpr
    (continuousAt_id.congr (show Subtype.val ∘ f =ᶠ[𝓝 0] id from ef).symm)
  let l := fun x => e (W (f x)).1
  obtain ⟨G,hG,hg⟩ := fromTests U h l (by
    intro n S p y hy mem hp
    have pv : Germ y (fun t => (f (p t)).val) :=
      hp.replace (Eventually.of_forall fun t => by simp [f,mem t])
    have hw : Germ y (fun t => ((W (f (p t))).1.val,(W (f (p t))).2.val)) :=
      (pw.2 _ n S (f ∘ p) y rfl).mp pv
    have cc : ContinuousAt (fun t => (W (f (p t))).1) y :=
      IsInducing.subtypeVal.continuousAt_iff.mpr hw.fst.cont
    exact (he.2 _ _ cc (by rw [hy]; exact src)).mp hw.fst)
  have eq : G =ᶠ[𝓝 0] l := (hg.and (o.eventually_mem h)).mono fun _ hi => hi.1 hi.2
  refine ⟨e,G,he,hG,?_,?_⟩
  · have ct : Tendsto (fun x : V i => (x,(0 : V j))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ax,ct.eventually eq,ct.eventually ef,e.open_target.eventually_mem he.1]
      with x hx hl hv hm
    exact hl.trans ((congrArg e (hx _ hv)).trans (e.right_inv hm))
  · have ct := (pw.1.continuous.continuousAt.comp cf).fst
    filter_upwards [eq,ef,ct.eventually (e.open_source.eventually_mem src)] with p hp hv hs
    intro z hz
    rw [hp,show z = f p from Subtype.ext (hz.trans hv.symm)]
    exact (e.left_inv hs).symm

def scale {n : ℕ} (r : ℝ) (z : Disk n) : Disk n := Crossing.disk (r • z.val)

theorem scale_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : Disk n) : ‖r • z.val‖ ≤ r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr z.property

theorem scale_val {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) (z : Disk n) :
    (scale r z).val = r • z.val := by
  simp [scale,Crossing.disk,(scale_le hr z).trans h1]

/-- Align the angular coordinate on any sufficiently thin wall by a
smooth isotopy that extends over the whole handle and fixes its core
near the origin. -/
theorem straighten (o : IsOpen U) (h : (0 : V i × V j) ∈ U)
    (pw : openProduct (ambient Subtype.val) (wallPlots (i+1) j) W)
    (fixed : ∀ z, (W z).2.val = z.val.2) :
    ∃ (e : Coordinates i) (ρ : ℝ), Chart e ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ ρ → ∃ R : unitInterval → AttachTransport.Change (i+1) j,
        Crossing.Extension R ∧ (∀ t p, ‖((R t).block p).1.val‖ = ‖p.1.val‖) ∧
        ∀ x : V i, ‖x‖ ≤ δ → ∀ z : Disk j,
          x ∈ e.target ∧ ∀ p : U, p.val = (x,δ • z.val) →
            W p = (((R 1).foot (e.symm x,z)).1,scale δ z) := by
  obtain ⟨e,G,he,hg,ax,eq⟩ := angularGerm o h pw fixed
  obtain ⟨D,K,hd,hk,sub,off,fixedD,add⟩ := cutoff G hg ax (e.open_target.mem_nhds he.1)
  have smallD := small D hd hk off fixedD
  have ev := eq.and (add.and (((continuous_fst.tendsto (0 : V i × V j)).eventually
    (e.open_target.eventually_mem he.1)).and
    ((continuous_snd.tendsto (0 : V i × V j)).eventually smallD)))
  obtain ⟨r,hr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  refine ⟨e,min r 1,he,lt_min hr one_pos,min_le_right _ _,?_⟩
  intro δ hδ hmin
  obtain ⟨dr,d1⟩ := le_min_iff.mp hmin
  have mem (x : V i) (hx : ‖x‖ ≤ δ) (z : Disk j) (t : unitInterval) :
      (x,(t.val*δ) • z.val) ∈ Metric.closedBall (0 : V i × V j) r := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (hx.trans dr) ((scale_le (mul_nonneg t.property.1 hδ.le) z).trans
      ((mul_le_of_le_one_left hδ.le t.property.2).trans dr))
  let M : Motion i j := ⟨e,he,D,hd,K,hk,sub,off,fixedD,δ,
    fun t z => (inc (mem 0 (by simpa using hδ.le) z t)).2.2.2⟩
  refine ⟨M.changeAt,M.extendsOver,fun t p => M.spinNorm t p.2 p.1,?_⟩
  intro x hx z
  have m := inc (mem x hx z 1)
  simp only [show (1 : unitInterval).val = (1:ℝ) from rfl,one_mul] at m
  refine ⟨m.2.2.1,?_⟩
  intro p hp
  have a : ((M.changeAt 1).foot (e.symm x,z)).1 =
      e.symm (x + D (x,((1 : unitInterval).val*δ) • z.val)) := by
    change M.act 1 z (M.e.symm x) = M.e.symm (M.shift 1 z x)
    rw [M.inside 1 z (M.e.map_target m.2.2.1),M.e.right_inv m.2.2.1]
  simp only [show (1 : unitInterval).val = (1:ℝ) from rfl,one_mul] at a
  apply Prod.ext
  · exact (m.1 p hp).trans ((congrArg e.symm m.2.1.symm).trans a.symm)
  · exact Subtype.ext ((fixed p).trans ((congrArg Prod.snd hp).trans (scale_val hδ.le d1 z).symm))

def reframe (δ : ℝ) (T : AttachTransport.Change (i+1) j)
    (p : Wall (i+1) j) : Wall (i+1) j := ((T.foot p).1, scale δ p.2)

theorem reframe_inj {δ : ℝ} (hδ : 0 < δ) (d1 : δ ≤ 1)
    {R : unitInterval → AttachTransport.Change (i+1) j} (extR : Crossing.Extension R) :
    Function.Injective (reframe δ (R 1)) := by
  intro z w h
  have eq := congrArg (fun p => p.2.val) h
  change (scale δ z.2).val = (scale δ w.2).val at eq
  rw [scale_val hδ.le d1,scale_val hδ.le d1] at eq
  have es : z.2 = w.2 := Subtype.ext (smul_right_injective _ hδ.ne' eq)
  apply (R 1).foot.injective
  exact Prod.ext (show (reframe δ (R 1) z).1 = (reframe δ (R 1) w).1 from congrArg Prod.fst h) ((extR.2.2.1 _ z).trans (es.trans (extR.2.2.1 _ w).symm))

end Alignment

namespace Middle
include P Q
open Alignment

namespace Box
variable {P Q} (B : Box P Q)

def swapDomain : Set (V q × V k) := Prod.swap ⁻¹' B.U

def flip (z : B.swapDomain) : B.U := ⟨z.val.swap,z.property⟩

theorem flipped :
    openProduct (ambient Subtype.val) (wallPlots (q+1) k) (B.lower ∘ B.flip) := by
  have op : IsOpenEmbedding B.flip := IsOpenEmbedding.of_comp B.flip
    B.op.isOpenEmbedding_subtypeVal
    ((Homeomorph.prodComm _ _).isOpenEmbedding.comp
      (B.op.preimage continuous_swap).isOpenEmbedding_subtypeVal)
  refine ⟨B.lowerProduct.1.comp op,?_⟩
  intro z n S p x _
  refine Iff.trans ?_ (B.lowerProduct.2 _ n S (B.flip ∘ p) x rfl)
  constructor
  · intro h
    have g : Germ x (fun y => (p y).val) := h
    exact g.snd.pair g.fst
  · intro h
    have g : Germ x (fun y => (p y).val.swap) := h
    exact g.snd.pair g.fst

end Box

/-- After reparametrizations extending over the two handles and concentric
shrinking, the entire overlap is the standard interchange of disk factors. -/
structure Standard (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q) (δ : ℝ) where
  lo : Coordinates q
  hi : Coordinates k
  loChart : Chart lo
  hiChart : Chart hi
  loRoom : ∀ y : Disk q, δ • y.val ∈ lo.target
  hiRoom : ∀ x : Disk k, δ • x.val ∈ hi.target
  L : unitInterval → AttachTransport.Change (q+1) k
  R : unitInterval → AttachTransport.Change (k+1) q
  left : Crossing.Extension L
  right : Crossing.Extension R
  leftNorm : ∀ t p, ‖((L t).block p).1.val‖ = ‖p.1.val‖
  rightNorm : ∀ t p, ‖((R t).block p).1.val‖ = ‖p.1.val‖
  overlap : ∀ (v : HandleData.Sphere (q+1)) (x : Disk k)
      (u : HandleData.Sphere (k+1)) (y : Disk q),
    P.free (reframe δ (L 1) (v,x)) = Q.foot (reframe δ (R 1) (u,y)) ↔
      v = lo.symm (δ • y.val) ∧ u = hi.symm (δ • x.val)

theorem standardCharts (ho : Once P Q) :
    ∃ (lo : Coordinates q) (hi : Coordinates k), Chart lo ∧ Chart hi ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r →
        ∃ D : Standard P Q δ, D.lo = lo ∧ D.hi = hi := by
  obtain ⟨B⟩ := box P Q ho
  obtain ⟨s,hs,s1,unif⟩ := B.uniform ho
  obtain ⟨hi,rh,ch,ph,_,upper⟩ := straighten B.op B.zero B.upperProduct B.snd
  obtain ⟨lo,rl,cl,pl,_,lower⟩ := straighten (B.op.preimage continuous_swap)
    (show (0 : V q × V k) ∈ B.swapDomain from B.zero)
    B.flipped (fun z => B.fst (B.flip z))
  refine ⟨lo,hi,cl,ch,min s (min rl rh),lt_min hs (lt_min pl ph),lt_of_le_of_lt (min_le_left _ _) s1,?_⟩
  intro δ hd hr
  obtain ⟨ds,dh⟩ := le_min_iff.mp hr
  obtain ⟨L,hL,nL,l⟩ := lower δ hd (le_min_iff.mp dh).1
  obtain ⟨R,hR,nR,r⟩ := upper δ hd (le_min_iff.mp dh).2
  have d1 := ds.trans s1.le
  refine ⟨⟨lo,hi,cl,ch,fun y => (l _ (scale_le hd.le y) ⟨0,by simp⟩).1,
    fun x => (r _ (scale_le hd.le x) ⟨0,by simp⟩).1,L,R,hL,hR,nL,nR,?_⟩,rfl,rfl⟩
  intro v x u y
  obtain ⟨p,hp,iff⟩ := unif _ ((scale_le hd.le x).trans ds) _ ((scale_le hd.le y).trans ds)
  have up : B.upper p = reframe δ (R 1) (hi.symm (δ • x.val),y) :=
    (r _ (scale_le hd.le x) y).2 p hp
  let z : B.swapDomain := ⟨p.val.swap,p.property⟩
  have low : B.lower p = reframe δ (L 1) (lo.symm (δ • y.val),x) :=
    (l _ (scale_le hd.le y) x).2 z (congrArg Prod.swap hp)
  rw [iff _ _ (scale_val hd.le d1 x) (scale_val hd.le d1 y),low,up]
  constructor
  · rintro ⟨ev,eu⟩
    exact ⟨congrArg Prod.fst ((reframe_inj hd d1 hL ev).symm),
      congrArg Prod.fst ((reframe_inj hd d1 hR eu).symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem standard (ho : Once P Q) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r → Nonempty (Standard P Q δ) := by
  obtain ⟨_,_,_,_,r,hr,h1,ok⟩ := standardCharts P Q ho
  exact ⟨r,hr,h1,fun δ hd h => ⟨(ok δ hd h).choose⟩⟩

end Middle

namespace Subhandle
open Alignment
open scoped ContDiff
variable {i j : ℕ} {s δ : ℝ}

structure Thin (s δ : ℝ) : Prop where
  size : 0 < s
  pos : 0 < δ
  le : δ ≤ 1
  small : radius (-1) s * δ < 1

theorem eventuallyThin (hs : 0 < s) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → Thin s δ := by
  have ct : Continuous (fun x : ℝ => radius (-1) s * x) := continuous_const.mul continuous_id
  filter_upwards [gt_mem_nhds zero_lt_one,ct.continuousAt.eventually
    (gt_mem_nhds (show radius (-1) s * 0 < 1 by simp))] with δ hd he
  exact fun h => ⟨hs,h,hd.le,he⟩

def raw (s δ : ℝ) (z : Plane i j) :=
  Quadratic.foot s (z.1,δ • z.2)

def undo (s δ : ℝ) (z : Plane i j) : Plane i j :=
  let p := Quadratic.unfoot s z
  (p.1,δ⁻¹ • p.2)

theorem rawSmooth : ContDiff ℝ ∞ (@raw i j s δ) :=
  (Quadratic.foot_smooth s).comp (contDiff_fst.prodMk ((contDiff_const (c := δ)).smul contDiff_snd))

theorem undoSmooth : ContDiff ℝ ∞ (@undo i j s δ) :=
  (Quadratic.unfoot_smooth s).fst.prodMk ((contDiff_const (c := δ⁻¹)).smul (Quadratic.unfoot_smooth s).snd)

theorem undo_raw (h : Thin s δ) (z : Plane i j) : undo s δ (raw s δ z) = z := by
  simp [undo,raw,Quadratic.unfoot_foot h.size,inv_smul_smul₀ h.pos.ne']

def vec (z : Handle i j) : Plane i j := (z.1.val,z.2.val)

theorem formula (s δ : ℝ) (z : Handle i j) :
    ‖(raw s δ (vec z)).1‖^2 = (1 + ‖(raw s δ (vec z)).2‖^2) * ‖z.1.val‖^2 := by
  simp only [raw,Quadratic.foot,vec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow]
  rw [Real.sq_sqrt (by positivity)]

theorem raw_mem (h : Thin s δ) (z : Handle i j) : raw s δ (vec z) ∈ block i j s := by
  let p := raw s δ (vec z)
  have rp := Quadratic.radius_pos (-1) h.size
  have e : ‖p.2‖ ≤ radius (-1) s * δ := by
    change ‖radius (-1) s • δ • z.2.val‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (scale_le h.pos.le z.2) rp.le
  have y := e.trans_lt h.small
  have e' := e.trans (mul_le_of_le_one_right rp.le h.le)
  have x : ‖p.1‖^2 ≤ 1 + ‖p.2‖^2 := by
    rw [show ‖p.1‖^2 = (1 + ‖p.2‖^2) * ‖z.1.val‖^2 from formula s δ z]
    apply mul_le_of_le_one_right (by positivity)
    nlinarith [z.1.property,norm_nonneg z.1.val]
  change f p ∈ Icc (-1:ℝ) 1 ∧ r p ≤ s
  unfold f r
  refine ⟨⟨by linarith,by nlinarith [norm_nonneg p.2,sq_nonneg ‖p.1‖]⟩,?_⟩
  exact (mul_le_mul_of_nonneg_right x (sq_nonneg _)).trans ((Quadratic.radius_bound h.size p.2).2 e')

theorem raw_boundary (s δ : ℝ) (z : Handle i j) :
    f (raw s δ (vec z)) = -1 ↔ ‖z.1.val‖ = 1 := by
  unfold f
  rw [formula]
  constructor
  · intro h
    have he : (1 + ‖(raw s δ (vec z)).2‖^2) * (1 - ‖z.1.val‖^2) = 0 := by linarith
    have := (mul_eq_zero.mp he).resolve_left (by positivity)
    nlinarith [norm_nonneg z.1.val]
  · intro e
    rw [e]
    ring

def place (h : Thin s δ) (z : Handle i j) : block i j s :=
  ⟨_,raw_mem h z⟩

theorem placeEmb (h : Thin s δ) : IsEmbedding (@place i j s δ h) := by
  have vc : Continuous (@vec i j) := by unfold vec; fun_prop
  have ve : Function.Injective (@vec i j) := fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have c : Continuous (@place i j s δ h) :=
    (rawSmooth.continuous.comp vc).subtype_mk _
  have inj : Function.Injective (@place i j s δ h) := by
    intro x y e
    exact ve ((undo_raw h _).symm.trans
      ((congrArg (undo s δ) (congrArg Subtype.val e)).trans (undo_raw h _)))
  let := diskCompact i
  let := diskCompact j
  exact c.isClosedEmbedding inj |>.isEmbedding

theorem placeSmooth (h : Thin s δ) (p : Handle i j) :
    matchesAt (handlePlots i j) (ambient Subtype.val) (place h) p := by
  intro n S g x _
  constructor
  · intro hp
    have v : Germ x (vec ∘ g) := hp
    exact v.map _ (rawSmooth (s := s) (δ := δ))
  · intro hp
    have v : Germ x (raw s δ ∘ vec ∘ g) := hp
    exact (v.map _ (undoSmooth (s := s) (δ := δ))).replace
      (Eventually.of_forall fun t => undo_raw h (vec (g t)))

theorem wall_eq (h : Thin s δ) {T : unitInterval → AttachTransport.Change (i+1) j}
    (extT : Crossing.Extension T) (w : Wall (i+1) j) :
    (place h ((T 1).block (wall w))).val = QuadraticData.bottom s (reframe δ (T 1) w) := by
  rw [(T 1).onWall]
  simp only [place,raw,Quadratic.foot,vec,wall,QuadraticData.bottom,reframe,
    scale_val h.pos.le h.le,extT.2.2.1]

theorem wall_of_eq {T : AttachTransport.Change i j} {z : Handle i j}
    (h : f (raw s δ (vec (T.block z))) = -1) : ∃ w, wall w = z := by
  have e := (raw_boundary s δ _).mp h
  let w : Wall i j := (⟨_,e⟩,(T.block z).2)
  refine ⟨T.foot.symm w,T.block.injective ?_⟩
  rw [T.onWall,T.foot.apply_symm_apply]
  rfl

open Surgery (blockExchange)

def atFoot (R : Piece H a b i j) (h : Thin R.size δ) (T : AttachTransport.Change i j) :=
  R.inner ∘ place h ∘ T.block

def atFree (R : Piece H a b j i) (h : Thin R.size δ) (T : AttachTransport.Change i j) :=
  R.inner ∘ blockExchange i j R.size ∘ place h ∘ T.block

theorem footSmooth (R : Piece H a b i j) (h : Thin R.size δ) (T : AttachTransport.Change i j) :
    IsEmbedding (atFoot R h T) ∧
    ∀ z, matchesAt (handlePlots i j) (charts C.W.smooth) (atFoot R h T) z := by
  refine ⟨R.emb.comp ((placeEmb h).comp T.block.isEmbedding),?_⟩
  intro z n S p x e
  exact (T.blockSmooth _ n S p x e).trans ((placeSmooth h _ n S (T.block ∘ p) x rfl).trans
    (R.smooth _ n S (place h ∘ T.block ∘ p) x rfl))

theorem freeSmooth (R : Piece H a b j i) (h : Thin R.size δ) (T : AttachTransport.Change i j) :
    IsEmbedding (atFree R h T) ∧
    ∀ z, matchesAt (handlePlots i j) (charts C.W.smooth) (atFree R h T) z := by
  refine ⟨R.emb.comp ((blockExchange i j R.size).isEmbedding.comp
    ((placeEmb h).comp T.block.isEmbedding)),?_⟩
  intro z n S p x e
  let g := place h ∘ T.block ∘ p
  refine (T.blockSmooth _ n S p x e).trans ((placeSmooth h _ n S (T.block ∘ p) x rfl).trans
    (Iff.trans ?_ (R.smooth _ n S (blockExchange i j R.size ∘ g) x rfl)))
  constructor
  · intro u
    have a : Germ x (fun t => (g t).val) := u
    exact a.snd.pair a.fst
  · intro u
    have a : Germ x (fun t => (g t).val.swap) := u
    exact a.snd.pair a.fst

theorem foot_wall (R : Piece H a b (i+1) j) (h : Thin R.size δ)
    {T : unitInterval → AttachTransport.Change (i+1) j} (extT : Crossing.Extension T)
    (w : Wall (i+1) j) :
    atFoot R h (T 1) (wall w) = R.foot (reframe δ (T 1) w) := by
  obtain ⟨z,hz,eq⟩ := R.low (reframe δ (T 1) w)
  exact (congrArg R.inner (Subtype.ext ((wall_eq h extT w).trans hz.symm))).trans eq

theorem free_wall (R : Piece H a b j (i+1)) (h : Thin R.size δ)
    {T : unitInterval → AttachTransport.Change (i+1) j} (extT : Crossing.Extension T)
    (w : Wall (i+1) j) :
    atFree R h (T 1) (wall w) = R.free (reframe δ (T 1) w) := by
  obtain ⟨z,hz,eq⟩ := R.high (reframe δ (T 1) w)
  exact (congrArg R.inner (Subtype.ext ((congrArg Prod.swap (wall_eq h extT w)).trans hz.symm))).trans eq

theorem foot_time (R : Piece H a b i j) (h : Thin R.size δ) (T : AttachTransport.Change i j)
    (z : Handle i j) :
    H.h (atFoot R h T z) = a + (b-a)*((f (raw R.size δ (vec (T.block z))) + 1)/2) :=
  R.time _

theorem free_time (R : Piece H a b j i) (h : Thin R.size δ) (T : AttachTransport.Change i j)
    (z : Handle i j) :
    H.h (atFree R h T z) = a + (b-a)*((-f (raw R.size δ (vec (T.block z))) + 1)/2) := by
  rw [atFree,Function.comp_apply,R.time]
  simp only [Function.comp_apply]
  have e (p : block i j R.size) : f ((blockExchange i j R.size) p).val = -f p.val := by
    change f p.val.swap = -f p.val
    simp [f]
  rw [e]
  rfl

theorem hitFoot (R : Piece H a b i j) (h : Thin R.size δ) (T : AttachTransport.Change i j)
    (z : Handle i j) (eq : H.h (atFoot R h T z) = a) : ∃ w, wall w = z := by
  rw [foot_time] at eq
  apply wall_of_eq (s := R.size) (δ := δ) (T := T)
  have := (mul_eq_zero.mp (show (b-a)*(f (raw R.size δ (vec (T.block z)))+1) = 0 by linarith)).resolve_left (sub_pos.mpr R.interval.2.1).ne'
  linarith

theorem hitFree (R : Piece H a b j i) (h : Thin R.size δ) (T : AttachTransport.Change i j)
    (z : Handle i j) (eq : H.h (atFree R h T z) = b) : ∃ w, wall w = z := by
  rw [free_time] at eq
  apply wall_of_eq (s := R.size) (δ := δ) (T := T)
  have := (mul_eq_zero.mp (show (b-a)*(f (raw R.size δ (vec (T.block z)))+1) = 0 by
    linarith)).resolve_left (sub_pos.mpr R.interval.2.1).ne'
  linarith

/-- The smaller handle is cut out by one radial inequality. -/
theorem place_range (h : Thin s δ) :
    range (@place i j s δ h) = {z | ‖z.val.2‖ ≤ radius (-1) s * δ} := by
  have rp := Quadratic.radius_pos (-1) h.size
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    change ‖radius (-1) s • δ • p.2.val‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (scale_le h.pos.le p.2) rp.le
  · intro hz
    have bound := z.property.1.1
    unfold f at bound
    let u := undo s δ z.val
    have hx : ‖u.1‖ ≤ 1 := by
      have hp : 0 < Real.sqrt (1 + ‖z.val.2‖ ^ 2) := by positivity
      change ‖(Real.sqrt (1 + ‖z.val.2‖ ^ 2))⁻¹ • z.val.1‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hy : ‖u.2‖ ≤ 1 := by
      change ‖δ⁻¹ • (radius (-1) s)⁻¹ • z.val.2‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),inv_mul_le_iff₀ h.pos,
        mul_one,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_le_iff₀ rp]
      exact hz
    refine ⟨(⟨_,hx⟩,⟨_,hy⟩),Subtype.ext ?_⟩
    change raw s δ (undo s δ z.val) = z.val
    simp [raw,undo,smul_inv_smul₀ h.pos.ne',Quadratic.foot_unfoot h.size]

theorem containsCenter (h : Thin s δ) (dim : i+j = d+1)
    (e : block i j s → C.W.X) (he : IsEmbedding e) (T : AttachTransport.Change i j)
    (z : block i j s) (hz : z.val = 0) :
    e z ∈ interior (range (e ∘ place h ∘ T.block)) := by
  let D := {p : Plane i j | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
  have od : IsOpen D := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  let g : D → Handle i j := fun p => (⟨_,p.property.1.le⟩,⟨_,p.property.2.le⟩)
  have cg : Continuous g := by unfold g; fun_prop
  have ig : Function.Injective g := fun _ _ eq => Subtype.ext (congrArg vec eq)
  let F := e ∘ place h ∘ g
  have o := Middle.openImage (C := C) (E := Plane i j) (by simp [Module.finrank_prod,dim])
    od F (he.continuous.comp ((placeEmb h).continuous.comp cg))
    (he.injective.comp ((placeEmb h).injective.comp ig))
  change e z ∈ interior (range ((e ∘ place h) ∘ T.block))
  rw [T.block.surjective.range_comp]
  apply mem_interior_iff_mem_nhds.mpr
  have hz' : e z ∈ range F := by
    refine ⟨⟨0,by simp [D]⟩,congrArg e (Subtype.ext ?_)⟩
    rw [hz]
    change raw s δ (0 : Plane i j) = 0
    simp [raw,Quadratic.foot]
  exact mem_of_superset (o.mem_nhds hz') (by rintro _ ⟨p,rfl⟩; exact ⟨g p,rfl⟩)

end Subhandle

open Subhandle Middle

/-- The two compact handles in the actual slab, with their markings
and the precise depth at which they have been cut out. -/
structure Pair (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q) where
  δ : ℝ
  first : Thin P.size δ
  second : Thin Q.size δ
  data : Standard P Q δ

include P Q
theorem pairExists (ho : Once P Q) : Nonempty (Pair P Q) := by
  obtain ⟨r,hr,_,ok⟩ := standard P Q ho
  have ev := (eventuallyThin P.pos).and ((eventuallyThin Q.pos).and (gt_mem_nhds hr))
  obtain ⟨δ,hd,ph,qh,lt⟩ := (frequently_gt_nhds (0:ℝ) |>.and_eventually ev).exists
  exact ⟨⟨δ,ph hd,qh hd,(ok δ hd lt.le).some⟩⟩

namespace Pair
variable {P Q} (A : Pair P Q)

def lower := atFree P A.first (A.data.L 1)
def upper := atFoot Q A.second (A.data.R 1)

theorem lowerEmb : IsEmbedding A.lower ∧
    ∀ z, matchesAt (handlePlots (q+1) k) (charts C.W.smooth) A.lower z :=
  freeSmooth P A.first _
theorem upperEmb : IsEmbedding A.upper ∧
    ∀ z, matchesAt (handlePlots (k+1) q) (charts C.W.smooth) A.upper z :=
  footSmooth Q A.second _

theorem lowerMem (z) : A.lower z ∈ slab H.h a b := by
  rw [← P.cover]
  exact Or.inl ⟨_,rfl⟩

theorem upperMem (z) : A.upper z ∈ slab H.h b c := by
  rw [← Q.cover]
  exact Or.inl ⟨_,rfl⟩

theorem meet (z w) :
    A.lower z = A.upper w ↔ ∃ (x : Disk k) (y : Disk q),
      z = wall (A.data.lo.symm (A.δ • y.val),x) ∧
      w = wall (A.data.hi.symm (A.δ • x.val),y) := by
  constructor
  · intro h
    have hz : H.h (A.lower z) = b := le_antisymm (A.lowerMem z).2
      (by rw [h]; exact (A.upperMem w).1)
    have hw : H.h (A.upper w) = b := h ▸ hz
    obtain ⟨⟨v,x⟩,rfl⟩ := hitFree P A.first (A.data.L 1) z hz
    obtain ⟨⟨u,y⟩,rfl⟩ := hitFoot Q A.second (A.data.R 1) w hw
    unfold lower upper at h
    rw [free_wall _ _ A.data.left,foot_wall _ _ A.data.right] at h
    obtain ⟨rfl,rfl⟩ := (A.data.overlap v x u y).mp h
    exact ⟨x,y,rfl,rfl⟩
  · rintro ⟨x,y,rfl,rfl⟩
    unfold lower upper
    rw [free_wall _ _ A.data.left,foot_wall _ _ A.data.right]
    exact (A.data.overlap _ _ _ _).mpr ⟨rfl,rfl⟩

theorem captures (x) (hx : x ∈ slab H.h a c) (crit : IsCritical C.W.smooth H.h x) :
    x ∈ interior (range A.lower) ∪ interior (range A.upper) := by
  rcases le_total (H.h x) b with h|h
  · obtain ⟨z,hz,_,uniq⟩ := P.critical
    rw [(uniq x ⟨hx.1,h⟩).mp crit]
    let e := Surgery.blockExchange (q+1) k P.size
    left
    have dim := P.dim
    exact containsCenter A.first (by omega) (P.inner ∘ e) (P.emb.comp e.isEmbedding)
      (A.data.L 1) (e.symm z) (congrArg Prod.swap hz)
  · obtain ⟨z,hz,_,uniq⟩ := Q.critical
    rw [(uniq x ⟨h,hx.2⟩).mp crit]
    exact Or.inr (containsCenter A.second Q.dim Q.inner Q.emb (A.data.R 1) z hz)

theorem lowerCut (p : block k (q+1) P.size) :
    P.inner p ∈ range A.lower ↔ ‖p.val.1‖ ≤ radius (-1) P.size * A.δ := by
  let e := Surgery.blockExchange (q+1) k P.size
  have eq : range A.lower = range ((P.inner ∘ e) ∘ place A.first) :=
    (A.data.L 1).block.surjective.range_comp (P.inner ∘ e ∘ place A.first)
  rw [eq,range_comp,place_range]
  constructor
  · rintro ⟨z,hz,he⟩
    have ep := P.emb.injective he
    exact show ‖p.val.1‖ ≤ _ by rw [← ep]; exact hz
  · intro hx
    exact ⟨e.symm p,hx,rfl⟩

theorem upperCut (p : block (k+1) q Q.size) :
    Q.inner p ∈ range A.upper ↔ ‖p.val.2‖ ≤ radius (-1) Q.size * A.δ := by
  have eq : range A.upper = range (Q.inner ∘ place A.second) :=
    (A.data.R 1).block.surjective.range_comp (Q.inner ∘ place A.second)
  rw [eq,range_comp,place_range]
  exact Q.emb.injective.mem_set_image

def unionSet : Set C.W.X := range A.lower ∪ range A.upper

theorem compact : IsCompact A.unionSet := by
  let := diskCompact (q+1)
  let := diskCompact (k+1)
  let := diskCompact k
  let := diskCompact q
  exact (isCompact_range A.lowerEmb.1.continuous).union (isCompact_range A.upperEmb.1.continuous)

theorem away : ∃ r : Radius, ∀ p, p.1.2.val < r.val → C.side p ∉ A.unionSet :=
  C.escape _ A.compact

theorem inside : A.unionSet ⊆ H.h ⁻¹' Ioo a c := by
  have hab := P.interval.2.1
  have hbc := Q.interval.2.1
  rintro x (⟨z,rfl⟩|⟨z,rfl⟩)
  · refine ⟨?_,(A.lowerMem z).2.trans_lt hbc⟩
    let w := (A.data.L 1).block z
    let u := raw P.size A.δ (vec w)
    have hp := Quadratic.radius_pos (-1) P.pos
    have small : ‖u.2‖ < 1 := by
      change ‖radius (-1) P.size • A.δ • w.2.val‖ < 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (Alignment.scale_le A.first.pos.le w.2) hp.le).trans_lt A.first.small
    have lt : f u < 1 := by
      unfold f
      nlinarith [norm_nonneg u.2,sq_nonneg ‖u.1‖]
    rw [lower,free_time]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab)
      (show 0 < (-f u + 1)/2 by linarith))
  · refine ⟨hab.trans_le (A.upperMem z).1,?_⟩
    let w := (A.data.R 1).block z
    let u := raw Q.size A.δ (vec w)
    have hp := Quadratic.radius_pos (-1) Q.pos
    have small : ‖u.2‖ < 1 := by
      change ‖radius (-1) Q.size • A.δ • w.2.val‖ < 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (Alignment.scale_le A.second.pos.le w.2) hp.le).trans_lt A.second.small
    have lt : f u < 1 := by
      unfold f
      nlinarith [norm_nonneg u.2,sq_nonneg ‖u.1‖]
    rw [upper,foot_time]
    change b + (c-b)*((f u + 1)/2) < c
    nlinarith [mul_pos (sub_pos.mpr hbc) (sub_pos.mpr lt)]


namespace Seam
omit P Q
variable {i j : ℕ}

def base (k q : ℕ) : Set (V k × V q) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

theorem baseOpen : IsOpen (base k q) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)

abbrev domain (k q : ℕ) := base k q ×ˢ Ioo (-1 : ℝ) 1

def x (p : domain k q) : Disk k := ⟨_,p.property.1.1.le⟩
def y (p : domain k q) : Disk q := ⟨_,p.property.1.2.le⟩
def depth (p : domain k q) := 1 - |p.val.2|

theorem depthPos (p : domain k q) : 0 < depth p :=
  sub_pos.mpr (abs_lt.mpr p.property.2)

def inward (e : Coordinates i) (δ : ℝ) (p : domain k q) (z : Disk i) : Disk (i+1) :=
  ⟨depth p • (e.symm (δ • z.val)).val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (depthPos _),(e.symm _).property,mul_one]
    exact sub_le_self _ (abs_nonneg _)⟩

theorem inwardNorm (e : Coordinates i) (δ : ℝ) (p : domain k q) (z : Disk i) :
    ‖(inward e δ p z).val‖ = depth p := by
  change ‖depth p • (e.symm (δ • z.val)).val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (depthPos _),(e.symm _).property,mul_one]

theorem inwardInj {e : Coordinates i} {δ : ℝ} (hd : 0 < δ)
    (room : ∀ z : Disk i, δ • z.val ∈ e.target)
    {p p' : domain k q} {z z' : Disk i} (eq : inward e δ p z = inward e δ p' z') :
    |p.val.2| = |p'.val.2| ∧ z = z' := by
  have h := congrArg (fun v : Disk (i+1) => ‖v.val‖) eq
  change ‖(inward e δ p z).val‖ = ‖(inward e δ p' z').val‖ at h
  rw [inwardNorm,inwardNorm] at h
  refine ⟨by unfold depth at h; linarith,Subtype.ext ?_⟩
  have a := congrArg Subtype.val eq
  change depth p • (e.symm (δ • z.val)).val = depth p' • (e.symm (δ • z'.val)).val at a
  rw [← h] at a
  exact smul_right_injective _ hd.ne' (e.symm.injOn (room z) (room z')
    (Subtype.ext (smul_right_injective _ (depthPos p).ne' a)))

theorem inwardCont {e : Coordinates i} {δ : ℝ} (room : ∀ z : Disk i, δ • z.val ∈ e.target)
    {g : domain k q → Disk i} (cg : Continuous g) :
    Continuous (fun p => inward e δ p (g p)) := by
  have ce := e.symm.continuousOn.comp_continuous
    ((continuous_const (y := δ)).smul (continuous_subtype_val.comp cg)) (fun p => room (g p))
  exact (show Continuous (depth (k := k) (q := q)) by unfold depth; fun_prop).smul
    (continuous_subtype_val.comp ce) |>.subtype_mk _

include P Q
def left (p : domain k q) : Handle (q+1) k :=
  (inward A.data.lo A.δ p (y p),x p)

def right (p : domain k q) : Handle (k+1) q :=
  (inward A.data.hi A.δ p (x p),y p)

theorem leftNorm (p : domain k q) : ‖(left A p).1.val‖ = depth p :=
  inwardNorm _ _ _ _
theorem rightNorm (p : domain k q) : ‖(right A p).1.val‖ = depth p :=
  inwardNorm _ _ _ _

theorem zero (p : domain k q) (h : p.val.2 = 0) :
    A.lower (left A p) = A.upper (right A p) := by
  refine (A.meet _ _).mpr ⟨x p,y p,Prod.ext (Subtype.ext ?_) rfl,Prod.ext (Subtype.ext ?_) rfl⟩
  · simp [left,inward,depth,h,wall]
  · simp [right,inward,depth,h,wall]

def joined (p : domain k q) := if p.val.2 ≤ 0 then A.lower (left A p) else A.upper (right A p)

theorem cont : Continuous (joined A) := by
  have cx : Continuous (@x k q) := by unfold x; fun_prop
  have cy : Continuous (@y k q) := by unfold y; fun_prop
  have cl : Continuous (left A) := (inwardCont A.data.loRoom cy).prodMk cx
  have cr : Continuous (right A) := (inwardCont A.data.hiRoom cx).prodMk cy
  exact (A.lowerEmb.1.continuous.comp cl).if_le (A.upperEmb.1.continuous.comp cr)
    continuous_subtype_val.snd continuous_const (zero A)

theorem apart (p r : domain k q) (hr : ¬ r.val.2 ≤ 0)
    (h : A.lower (left A p) = A.upper (right A r)) : False := by
  obtain ⟨u,v,_,eq⟩ := (A.meet _ _).mp h
  have e := rightNorm A r
  rw [eq] at e
  change ‖(A.data.hi.symm _).val‖ = 1 - |r.val.2| at e
  rw [(A.data.hi.symm _).property,abs_of_pos (lt_of_not_ge hr)] at e
  linarith

theorem inj : Function.Injective (joined A) := by
  intro p r h
  unfold joined at h
  split_ifs at h with hp hr hr
  · have e := A.lowerEmb.1.injective h
    obtain ⟨t,hy⟩ := inwardInj A.first.pos A.data.loRoom (p := p) (p' := r)
      (z := y p) (z' := y r) (congrArg Prod.fst e)
    rw [abs_of_nonpos hp,abs_of_nonpos hr] at t
    exact Subtype.ext (Prod.ext (Prod.ext (congrArg (fun z => z.2.val) e)
      (congrArg Subtype.val hy)) (neg_injective t))
  · exact (apart A p r hr h).elim
  · exact (apart A r p hp h.symm).elim
  · have e := A.upperEmb.1.injective h
    obtain ⟨t,hx⟩ := inwardInj A.second.pos A.data.hiRoom (p := p) (p' := r)
      (z := x p) (z' := x r) (congrArg Prod.fst e)
    rw [abs_of_pos (lt_of_not_ge hp),abs_of_pos (lt_of_not_ge hr)] at t
    exact Subtype.ext (Prod.ext (Prod.ext (congrArg Subtype.val hx)
      (congrArg (fun z => z.2.val) e)) t)

theorem opened : IsOpen (range (joined A)) := by
  have dim := P.dim
  exact openImage (C := C) (E := (V k × V q) × ℝ) (by simp [Module.finrank_prod]; omega)
    (baseOpen.prod isOpen_Ioo) (joined A) (cont A) (inj A)


def lowerFace (p : Handle k q) : Handle (q+1) k :=
  wall (A.data.lo.symm (A.δ • p.2.val),p.1)

def upperFace (p : Handle k q) : Handle (k+1) q :=
  wall (A.data.hi.symm (A.δ • p.1.val),p.2)

def face (p : Handle k q) := A.lower (lowerFace A p)

theorem agree (p : Handle k q) : face A p = A.upper (upperFace A p) :=
  (A.meet _ _).mpr ⟨p.1,p.2,rfl,rfl⟩

theorem atMiddle (p : Handle k q) : H.h (face A p) = b :=
  le_antisymm (A.lowerMem _).2 (by rw [agree]; exact (A.upperMem _).1)

theorem interiorFace (p : Handle k q) (hx : ‖p.1.val‖ < 1) (hy : ‖p.2.val‖ < 1) :
    face A p ∈ interior A.unionSet := by
  apply mem_interior_iff_mem_nhds.mpr
  let z : domain k q := ⟨((p.1.val,p.2.val),0),⟨hx,hy⟩,by norm_num,zero_lt_one⟩
  have eq : left A z = lowerFace A p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [left,inward,depth,z,y,lowerFace,wall]
  have hz : joined A z = face A p := by
    rw [joined,ite_eq_left (show z.val.2 ≤ 0 from le_rfl),eq]; rfl
  apply mem_of_superset ((opened A).mem_nhds ⟨z,hz⟩)
  rintro _ ⟨w,rfl⟩
  unfold joined
  split
  · exact Or.inl (mem_range_self _)
  · exact Or.inr (mem_range_self _)

theorem faceCont : Continuous (face A) := by
  have ce := A.data.lo.symm.continuousOn.comp_continuous
    ((continuous_const (y := A.δ)).smul
      (continuous_subtype_val.comp (continuous_snd (X := Disk k) (Y := Disk q))))
    (fun p => A.data.loRoom p.2)
  exact A.lowerEmb.1.continuous.comp
    (((continuous_subtype_val.comp ce).subtype_mk (fun p =>
      (A.data.lo.symm (A.δ • p.2.val)).property.le)).prodMk continuous_fst)

theorem faceEmb : IsEmbedding (face A) := by
  let := diskCompact k
  let := diskCompact q
  let := C.W.smooth.topologicalManifold.hausdorff
  refine ((faceCont A).isClosedEmbedding ?_).isEmbedding
  intro x y eq
  exact Prod.ext (congrArg Prod.snd (A.lowerEmb.1.injective eq))
    (congrArg (fun p : Handle (k+1) q => p.2) (A.upperEmb.1.injective (((agree A x).symm.trans eq).trans (agree A y))))

open scoped ContDiff in
theorem faceSmooth (p : Handle k q) :
    matchesAt (handlePlots k q) (charts C.W.smooth) (face A) p := by
  intro n S g z _
  constructor
  · intro h
    have h' : Germ z (fun t => ((g t).1.val,(g t).2.val)) := h
    let f := fun t => A.δ • (g t).2.val
    have hf : Germ z f := h'.snd.map (fun v => A.δ • v)
      ((contDiff_const (c := A.δ)).smul contDiff_id)
    have hc : ContinuousAt (A.data.lo.symm ∘ f) z :=
      (show ContinuousAt A.data.lo.symm (f z) from
        A.data.lo.continuousAt_symm (A.data.loRoom (g z).2)).comp hf.cont
    have hv : Germ z (fun t => (A.data.lo.symm (f t)).val) :=
      (A.data.loChart.2 (A.data.lo.symm ∘ f) z hc
        (A.data.lo.map_target (A.data.loRoom (g z).2))).mpr
        (hf.replace (Eventually.of_forall fun t => (A.data.lo.right_inv (A.data.loRoom (g t).2)).symm))
    exact (A.lowerEmb.2 _ n S (lowerFace A ∘ g) z rfl).mp (hv.pair h'.fst)
  · intro h
    have l : Germ z (fun t => vec (lowerFace A (g t))) :=
      (A.lowerEmb.2 _ n S (lowerFace A ∘ g) z rfl).mpr h
    have r : Germ z (fun t => vec (upperFace A (g t))) :=
      (A.upperEmb.2 _ n S (upperFace A ∘ g) z rfl).mpr
        (Transport.charts_congr h (Eventually.of_forall fun t => agree A (g t)))
    exact l.snd.pair r.snd


def tube (l r : ℝ) (p : Handle k q × Icc l r) :=
  H.flow.move (face A p.1) p.2.val

structure CollarBand (l r : ℝ) : Prop where
  below : l < b
  above : b < r
  emb : IsEmbedding (tube A l r)
  smooth : ∀ p, matchesAt (pair (handlePlots k q) (ambient Subtype.val))
    (charts C.W.smooth) (tube A l r) p
  time : ∀ p, H.h (tube A l r p) = p.2.val
  middle : ∀ p, p.2.val = b → tube A l r p = face A p.1

theorem collar : ∃ l r : ℝ, CollarBand A l r := by
  obtain ⟨l,r,hl,lb,br,hr,reg⟩ := band P Q
  obtain ⟨travel,prod⟩ := H.flow.travel _ _ hl hr reg
  obtain ⟨emb,_,sm⟩ := prod b ⟨lb.le,br.le⟩
  let j : Handle k q × Icc l r → level H.h b × Icc l r :=
    fun p => (⟨face A p.1,atMiddle A p.1⟩,p.2)
  have cj : Continuous j :=
    ((faceCont A |>.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have ij : Function.Injective j := fun _ _ h =>
    Prod.ext ((faceEmb A).injective (congrArg (fun p => p.1.val) h)) (congrArg (fun z : level H.h b × Icc l r => z.2) h)
  let := diskCompact k
  let := diskCompact q
  let := C.W.smooth.topologicalManifold.hausdorff
  refine ⟨l,r,lb,br,emb.comp (cj.isClosedEmbedding ij).isEmbedding,?_,?_,?_⟩
  · intro p n S g z _
    exact (and_congr_left' (faceSmooth A _ n S (Prod.fst ∘ g) z rfl)).trans
      (sm _ n S (j ∘ g) z rfl)
  · intro p
    exact (travel _ (show H.h (face A p.1) ∈ Icc l r by rw [atMiddle]; exact ⟨lb.le,br.le⟩)
      p.2.val p.2.property).1
  · intro p hp
    exact (congrArg (H.flow.move (face A p.1)) (hp.trans (atMiddle A p.1).symm)).trans (H.flow.stay _)

variable {l r : ℝ}

omit P Q in
private theorem compactTube {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (lb : l < b) (br : b < r) {O : Set (X × Icc l r)} (o : IsOpen O)
    (sub : ∀ p ∈ K, (p,⟨b,lb.le,br.le⟩) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ l < b - ε ∧ b + ε < r ∧
      ∀ p ∈ K, ∀ t : Icc l r, t.val ∈ Icc (b-ε) (b+ε) → (p,t) ∈ O := by
  let t : Icc l r := ⟨b,lb.le,br.le⟩
  have incl : K ×ˢ ({t} : Set (Icc l r)) ⊆ O := by
    rintro ⟨p,u⟩ ⟨hp,hu⟩
    change u = t at hu
    subst u
    exact sub p hp
  obtain ⟨U,V,_,ov,ku,tv,ok⟩ := generalized_tube_lemma hc isCompact_singleton o incl
  obtain ⟨W,ow,eq⟩ := isOpen_induced_iff.mp ov
  have bw : b ∈ W := by
    change t ∈ Subtype.val ⁻¹' W
    rw [eq]; exact tv (mem_singleton _)
  have nh : W ∩ Ioo l r ∈ 𝓝 b := (ow.inter isOpen_Ioo).mem_nhds ⟨bw,lb,br⟩
  obtain ⟨ε,hε,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  rw [Real.closedBall_eq_Icc] at inc
  have e : b-ε ≤ b+ε := by linarith
  refine ⟨ε,hε,(inc (left_mem_Icc.mpr e)).2.1,(inc (right_mem_Icc.mpr e)).2.2,?_⟩
  intro p hp v hu
  have hv : v ∈ V := by rw [← eq]; exact (inc hu).1
  exact ok (show (p,v) ∈ U ×ˢ V from ⟨ku hp,hv⟩)

theorem CollarBand.uniform (B : CollarBand A l r) {K : Set (Handle k q)}
    (hc : IsCompact K) (small : ∀ p ∈ K, ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ l < b - ε ∧ b + ε < r ∧
      ∀ p ∈ K, ∀ t : Icc l r, t.val ∈ Icc (b-ε) (b+ε) →
        tube A l r (p,t) ∈ interior A.unionSet := by
  have o : IsOpen (tube A l r ⁻¹' interior A.unionSet) := isOpen_interior.preimage B.emb.continuous
  refine compactTube hc B.below B.above o ?_
  intro p hp
  rw [mem_preimage,B.middle _ rfl]
  exact interiorFace A p (small p hp).1 (small p hp).2

/-- The full-dimensional part of the flow chart is open in the original region. -/
theorem CollarBand.openTube (B : CollarBand A l r) :
    IsOpen (tube A l r '' {p | ‖p.1.1.val‖ < 1 ∧ ‖p.1.2.val‖ < 1 ∧ p.2.val ∈ Ioo l r}) := by
  let D := base k q ×ˢ Ioo l r
  let j : D → Handle k q × Icc l r := fun p =>
    ((⟨_,p.property.1.1.le⟩,⟨_,p.property.1.2.le⟩),⟨_,Ioo_subset_Icc_self p.property.2⟩)
  have cj : Continuous j := by unfold j; fun_prop
  have ij : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun p => (vec p.1,p.2.val)) h)
  have dim := P.dim
  have op := openImage (C := C) (E := (V k × V q) × ℝ) (by simp [Module.finrank_prod]; omega)
    (baseOpen.prod isOpen_Ioo) (tube A l r ∘ j) (B.emb.continuous.comp cj) (B.emb.injective.comp ij)
  rw [range_comp] at op
  have eq : range j = {p | ‖p.1.1.val‖ < 1 ∧ ‖p.1.2.val‖ < 1 ∧ p.2.val ∈ Ioo l r} := by
    ext p
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.property.1.1,u.property.1.2,u.property.2⟩
    · rintro ⟨hx,hy,ht⟩
      exact ⟨⟨(vec p.1,p.2.val),⟨hx,hy⟩,ht⟩,rfl⟩
  rwa [eq] at op


/-- On a uniformly short interval the negative and positive halves of
the same smooth chart lie in the corresponding compact handles. -/
theorem CollarBand.halves (B : CollarBand A l r) {K : Set (Handle k q)}
    (hc : IsCompact K) (small : ∀ p ∈ K, ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ l < b - ε ∧ b + ε < r ∧
      ∀ p ∈ K, ∀ t : Icc l r, t.val ∈ Icc (b-ε) (b+ε) →
        (tube A l r (p,t) ∈ range A.lower ↔ t.val ≤ b) ∧
        (tube A l r (p,t) ∈ range A.upper ↔ b ≤ t.val) := by
  obtain ⟨ε,hε,le,er,inside⟩ := B.uniform A hc small
  refine ⟨ε,hε,le,er,?_⟩
  intro p hp t ht
  have lo : tube A l r (p,t) ∈ range A.lower → t.val ≤ b := by
    rintro ⟨z,hz⟩
    have e := (A.lowerMem z).2
    rw [hz,B.time] at e
    exact e
  have hi : tube A l r (p,t) ∈ range A.upper → b ≤ t.val := by
    rintro ⟨z,hz⟩
    have e := (A.upperMem z).1
    rw [hz,B.time] at e
    exact e
  have mem := interior_subset (inside p hp t ht)
  refine ⟨⟨lo,fun h => ?_⟩,⟨hi,fun h => ?_⟩⟩
  · rcases mem with h'|h'
    · exact h'
    · exact ⟨lowerFace A p,(B.middle (p,t) (le_antisymm h (hi h'))).symm⟩
  · rcases mem with h'|h'
    · exact ⟨upperFace A p,(agree A p).symm.trans
        (B.middle (p,t) (le_antisymm (lo h') h)).symm⟩
    · exact h'


def subPlots (D : Set (Handle k q × Icc l r)) : Plots D :=
  fun S g z => pair (handlePlots k q) (ambient Subtype.val) S (Subtype.val ∘ g) z

/-- Write the restriction of the flow chart in the coordinates of
one of the original handles. Both directions preserve smooth plots. -/
structure Lift (D : Set (Handle k q × Icc l r)) (e : Handle i j → C.W.X) where
  coord : D → Handle i j
  emb : IsEmbedding coord
  smooth : ∀ p, matchesAt (subPlots D) (handlePlots i j) coord p
  commutes : ∀ p, e (coord p) = tube A l r p.val

theorem CollarBand.lift (B : CollarBand A l r) {D : Set (Handle k q × Icc l r)}
    {e : Handle i j → C.W.X} (he : IsEmbedding e)
    (sm : ∀ p, matchesAt (handlePlots i j) (charts C.W.smooth) e p)
    (inc : ∀ p ∈ D, tube A l r p ∈ range e) :
    Nonempty (Lift A D e) := by
  choose f hf using (fun x : D => inc x.val x.property)
  have eq : e ∘ f = tube A l r ∘ Subtype.val := funext hf
  have emb : IsEmbedding (e ∘ f) := eq.symm ▸ B.emb.comp IsEmbedding.subtypeVal
  have cf : Continuous f := he.isInducing.continuous_iff.mpr emb.continuous
  refine ⟨⟨f,IsEmbedding.of_comp cf he.continuous emb,?_,hf⟩⟩
  intro p n S g z _
  refine (B.smooth _ n S (Subtype.val ∘ g) z rfl).trans (Iff.trans ?_
    (sm _ n S (f ∘ g) z rfl).symm)
  rw [← Function.comp_assoc,← eq,Function.comp_assoc]

def lowerDomain (K : Set (Handle k q)) (b ε l r : ℝ) : Set (Handle k q × Icc l r) :=
  {p | p.1 ∈ K ∧ p.2.val ∈ Icc (b-ε) b}

def upperDomain (K : Set (Handle k q)) (b ε l r : ℝ) : Set (Handle k q × Icc l r) :=
  {p | p.1 ∈ K ∧ p.2.val ∈ Icc b (b+ε)}

theorem CollarBand.coordinates (B : CollarBand A l r) {K : Set (Handle k q)}
    (hc : IsCompact K) (small : ∀ p ∈ K, ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ l < b - ε ∧ b + ε < r ∧
      Nonempty (Lift A (lowerDomain K b ε l r) A.lower) ∧
      Nonempty (Lift A (upperDomain K b ε l r) A.upper) := by
  obtain ⟨ε,hε,le,er,halves⟩ := B.halves A hc small
  refine ⟨ε,hε,le,er,B.lift A A.lowerEmb.1 A.lowerEmb.2 ?_,
    B.lift A A.upperEmb.1 A.upperEmb.2 ?_⟩
  · rintro ⟨p,t⟩ ⟨hp,ht,ht'⟩
    exact (halves p hp t ⟨ht,ht'.trans (le_add_of_nonneg_right hε.le)⟩).1.mpr ht'
  · rintro ⟨p,t⟩ ⟨hp,ht,ht'⟩
    exact (halves p hp t ⟨(sub_le_self _ hε.le).trans ht,ht'⟩).2.mpr ht

theorem lowerTrace (B : CollarBand A l r) {D : Set (Handle k q × Icc l r)}
    (L : Lift A D A.lower) (p : D) (h : p.val.2.val = b) :
    L.coord p = lowerFace A p.val.1 :=
  A.lowerEmb.1.injective ((L.commutes p).trans (B.middle p.val h))

theorem upperTrace (B : CollarBand A l r) {D : Set (Handle k q × Icc l r)}
    (U : Lift A D A.upper) (p : D) (h : p.val.2.val = b) :
    U.coord p = upperFace A p.val.1 :=
  A.upperEmb.1.injective (((U.commutes p).trans (B.middle p.val h)).trans (agree A _))

end Seam

namespace Radial
omit P Q
variable {i j : ℕ}

def weight (s δ : ℝ) (v : V j) : ℝ := 1 + ‖radius (-1) s • δ • v‖^2

theorem weight_ge (s δ : ℝ) (v : V j) : 1 ≤ weight s δ v :=
  le_add_of_nonneg_right (sq_nonneg _)

def distance (s δ : ℝ) (z : Handle i j) : ℝ :=
  weight s δ z.2.val * (1 - ‖z.1.val‖^2)

theorem distance_eq (s δ : ℝ) (z : Handle i j) :
    f (raw s δ (vec z)) + 1 = distance s δ z := by
  unfold f
  rw [formula]
  change _ = (1 + ‖(raw s δ (vec z)).2‖^2) * (1 - ‖z.1.val‖^2)
  ring

include P Q
theorem lowerHeight (z : Handle (q+1) k) :
    H.h (A.lower z) = b - (b-a)/2 * distance P.size A.δ z := by
  rw [lower,free_time]
  have e := distance_eq P.size A.δ ((A.data.L 1).block z)
  unfold distance at *
  rw [A.data.left.2.1,A.data.leftNorm] at e
  linarith only [congrArg (fun x => (b-a)*x) e]

theorem upperHeight (z : Handle (k+1) q) :
    H.h (A.upper z) = b + (c-b)/2 * distance Q.size A.δ z := by
  rw [upper,foot_time,distance_eq]
  unfold distance
  rw [A.data.right.2.1,A.data.rightNorm]
  ring


omit P Q
open scoped ContDiff

abbrev Depth := Icc (0 : ℝ) (1/2)

variable (s δ : ℝ)

theorem weight_pos (v : V j) : 0 < weight s δ v := one_pos.trans_le (weight_ge _ _ _)

theorem weightSmooth : ContDiff ℝ ∞ (weight (j := j) s δ) :=
  contDiff_const.add (((contDiff_const (c := radius (-1) s)).smul
    ((contDiff_const (c := δ)).smul contDiff_id)).norm_sq ℝ)

def factor (v : V j) (t : ℝ) := Real.sqrt (1 - t / weight s δ v)

theorem factorArg (v : V j) (t : Depth) : 0 < 1 - t.val / weight s δ v :=
  sub_pos.mpr ((div_lt_one (weight_pos _ _ _)).mpr
    (lt_of_le_of_lt t.property.2 ((show (1:ℝ)/2 < 1 by norm_num).trans_le (weight_ge _ _ _))))

theorem factorPos (v : V j) (t : Depth) : 0 < factor s δ v t.val :=
  Real.sqrt_pos.mpr (factorArg _ _ _ _)

theorem factorLe (v : V j) (t : Depth) : factor s δ v t.val ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (div_nonneg t.property.1 (weight_pos _ _ _).le))

def enter (p : Wall (i+1) j × Depth) : Handle (i+1) j :=
  (⟨factor s δ p.1.2.val p.2.val • p.1.1.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (factorPos _ _ _ _),p.1.1.property,mul_one]
    exact factorLe _ _ _ _⟩,p.1.2)

theorem enterZero (w : Wall (i+1) j) (t : Depth) (ht : t.val = 0) :
    enter s δ (w,t) = wall w := by
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [enter,factor,ht,wall]

theorem normEnter (p : Wall (i+1) j × Depth) :
    ‖(enter s δ p).1.val‖ = factor s δ p.1.2.val p.2.val := by
  simp only [enter,norm_smul,Real.norm_eq_abs,abs_of_pos (factorPos _ _ _ _),
    p.1.1.property,mul_one]

theorem distEnter (p : Wall (i+1) j × Depth) :
    distance s δ (enter s δ p) = p.2.val := by
  unfold distance
  rw [normEnter,factor,Real.sq_sqrt (factorArg s δ _ _).le,sub_sub_cancel]
  exact mul_div_cancel₀ _ (weight_pos _ _ _).ne'

def direction (v : V (i+1)) := ‖v‖⁻¹ • v

theorem dirEnter (p : Wall (i+1) j × Depth) :
    direction (enter s δ p).1.val = p.1.1.val := by
  rw [direction,normEnter]
  exact inv_smul_smul₀ (factorPos _ _ _ _).ne' _

theorem enterInj : Function.Injective (enter (i := i) (j := j) s δ) := by
  intro x y h
  exact Prod.ext (Prod.ext (Subtype.ext ((dirEnter s δ x).symm.trans
    ((congrArg (fun z : Handle (i+1) j => direction z.1.val) h).trans (dirEnter s δ y))))
    (congrArg (fun z : Handle (i+1) j => z.2) h)) (Subtype.ext ((distEnter s δ x).symm.trans
      ((congrArg (distance s δ) h).trans (distEnter s δ y))))

theorem enterEmb : IsEmbedding (enter (i := i) (j := j) s δ) := by
  let : CompactSpace (HandleData.Sphere (i+1)) := Surgery.Radial.sphereCompact
  let := diskCompact j
  have cf : Continuous (fun z : V j × ℝ => factor s δ z.1 z.2) :=
    (continuous_const.sub (continuous_snd.div ((weightSmooth s δ).continuous.comp continuous_fst)
      (fun z => (weight_pos _ _ _).ne'))).sqrt
  have c : Continuous (enter (i := i) (j := j) s δ) := by
    unfold enter
    exact (((cf.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk
      (continuous_subtype_val.comp continuous_snd))).smul
      (continuous_subtype_val.comp continuous_fst.fst)).subtype_mk _).prodMk continuous_fst.snd
  exact (c.isClosedEmbedding (enterInj s δ)).isEmbedding


theorem distanceSmooth :
    ContDiff ℝ ∞ (fun z : Plane i j => weight s δ z.2 * (1 - ‖z.1‖^2)) :=
  ((weightSmooth s δ).comp contDiff_snd).mul (contDiff_const.sub (contDiff_fst.norm_sq ℝ))

theorem enterSmooth (p : Wall (i+1) j × Depth) :
    matchesAt (pair (wallPlots (i+1) j) (ambient Subtype.val))
      (handlePlots (i+1) j) (enter s δ) p := by
  intro n S g z _
  constructor
  · rintro ⟨h,t⟩
    have w : Germ z (fun u => ((g u).1.1.val,(g u).1.2.val)) := h
    have d : Germ z (fun u => (g u).2.val) := t
    have r : Germ z (fun u => 1 - (g u).2.val / weight s δ (g u).1.2.val) :=
      (w.snd.pair d).map (fun v => 1 - v.2 / weight s δ v.1)
        (contDiff_const.sub (contDiff_snd.div ((weightSmooth s δ).comp contDiff_fst)
          (fun v => (weight_pos s δ v.1).ne')))
    have f : Germ z (fun u => factor s δ (g u).1.2.val (g u).2.val) :=
      r.onMap (l := Real.sqrt) isOpen_Ioi (factorArg s δ _ _)
        (contDiffOn_id.sqrt fun _ h => ne_of_gt h)
    exact ((f.pair w.fst).map (fun v => v.1 • v.2) (by fun_prop)).pair w.snd
  · intro h
    let a := fun u => enter s δ (g u)
    have e : Germ z (fun u => vec (a u)) := h
    have hn : (a z).1.val ≠ 0 := norm_ne_zero_iff.mp (by
      unfold a; rw [normEnter]
      exact (factorPos _ _ _ _).ne')
    have hr : Germ z (fun u => ‖(a u).1.val‖) :=
      e.fst.onMap (isOpen_ne_fun continuous_id (continuous_const (y := 0))) hn
        (l := fun v => ‖v‖) (contDiffOn_id.norm ℝ fun _ hv => hv)
    have hi : Germ z (fun u => ‖(a u).1.val‖⁻¹) :=
      hr.onMap (isOpen_ne_fun continuous_id (continuous_const (y := 0))) (norm_ne_zero_iff.mpr hn)
        (l := fun v => v⁻¹) (contDiffOn_id.inv fun _ hv => hv)
    have d : Germ z (fun u => direction (a u).1.val) :=
      (hi.pair e.fst).map (fun v => v.1 • v.2) (by fun_prop)
    exact ⟨(d.replace (Eventually.of_forall fun u => dirEnter s δ (g u))).pair e.snd,
      (e.map _ (distanceSmooth s δ)).replace (Eventually.of_forall fun u => distEnter s δ (g u))⟩

theorem enterRange (z : Handle (i+1) j) :
    z ∈ range (enter s δ) ↔ distance s δ z ∈ Depth := by
  constructor
  · rintro ⟨p,rfl⟩
    rw [distEnter]
    exact p.2.property
  · intro h
    let t : Depth := ⟨_,h⟩
    have eq : factor s δ z.2.val t.val = ‖z.1.val‖ := by
      change Real.sqrt (1 - weight s δ z.2.val * (1 - ‖z.1.val‖^2) / weight s δ z.2.val) = _
      rw [mul_div_cancel_left₀ _ (weight_pos _ _ _).ne',sub_sub_cancel,Real.sqrt_sq (norm_nonneg _)]
    have hn : 0 < ‖z.1.val‖ := eq ▸ factorPos s δ z.2.val t
    let w : HandleData.Sphere (i+1) := ⟨direction z.1.val,by
      rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']⟩
    refine ⟨((w,z.2),t),Prod.ext (Subtype.ext ?_) rfl⟩
    change factor s δ z.2.val t.val • (‖z.1.val‖⁻¹ • z.1.val) = _
    rw [eq,smul_inv_smul₀ hn.ne']


end Radial

namespace Seam
open Radial
variable {i j : ℕ} {l r : ℝ}

/-- Transition from the smooth collar common to both handles to
the height-parametrized radial collar of an individual handle. -/
structure Transition (D : Set (Handle k q × Icc l r))
    (e : Handle (i+1) j → C.W.X) (s : ℝ) where
  read : D → Wall (i+1) j × Depth
  emb : IsEmbedding read
  smooth : ∀ p, matchesAt (subPlots D)
    (pair (wallPlots (i+1) j) (ambient Subtype.val)) read p
  commutes : ∀ p, e (enter s A.δ (read p)) = tube A l r p.val

variable {A}
theorem Lift.transition {D : Set (Handle k q × Icc l r)} {e : Handle (i+1) j → C.W.X}
    (L : Lift A D e) (s : ℝ) (h : ∀ p, distance s A.δ (L.coord p) ∈ Depth) :
    Nonempty (Transition A D e s) := by
  choose g hg using (fun p => (enterRange s A.δ _).mpr (h p))
  have eq : enter s A.δ ∘ g = L.coord := funext hg
  have ce := (enterEmb (i := i) (j := j) s A.δ)
  have emb : IsEmbedding (enter s A.δ ∘ g) := eq.symm ▸ L.emb
  have cg : Continuous g := ce.isInducing.continuous_iff.mpr emb.continuous
  refine ⟨⟨g,IsEmbedding.of_comp cg ce.continuous emb,?_,fun p =>
    (congrArg e (hg p)).trans (L.commutes p)⟩⟩
  intro p n S f x _
  refine (L.smooth _ n S f x rfl).trans (Iff.trans ?_
    (enterSmooth s A.δ _ n S (g ∘ f) x rfl).symm)
  rw [← Function.comp_assoc,eq]

variable (A)
theorem CollarBand.transitions (B : CollarBand A l r) {K : Set (Handle k q)}
    (hc : IsCompact K) (small : ∀ p ∈ K, ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ l < b - ε ∧ b + ε < r ∧
      Nonempty (Transition A (lowerDomain K b ε l r) A.lower P.size) ∧
      Nonempty (Transition A (upperDomain K b ε l r) A.upper Q.size) := by
  obtain ⟨w,hw,lw,wr,halves⟩ := B.halves A hc small
  have hab := P.interval.2.1
  have hbc := Q.interval.2.1
  let ε := min w (min ((b-a)/4) ((c-b)/4))
  have ep : 0 < ε := lt_min hw (lt_min (by linarith) (by linarith))
  have ew : ε ≤ w := min_le_left _ _
  have ea : ε ≤ (b-a)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ec : ε ≤ (c-b)/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hl : ∀ p ∈ lowerDomain K b ε l r, tube A l r p ∈ range A.lower := by
    rintro ⟨x,t⟩ ⟨hx,h1,h2⟩
    exact (halves x hx t ⟨(sub_le_sub_left ew _).trans h1,
      h2.trans (le_add_of_nonneg_right hw.le)⟩).1.mpr h2
  have hu : ∀ p ∈ upperDomain K b ε l r, tube A l r p ∈ range A.upper := by
    rintro ⟨x,t⟩ ⟨hx,h1,h2⟩
    exact (halves x hx t ⟨(sub_le_self _ hw.le).trans h1,
      h2.trans (add_le_add_right ew _)⟩).2.mpr h1
  obtain ⟨L⟩ := B.lift A A.lowerEmb.1 A.lowerEmb.2 hl
  obtain ⟨U⟩ := B.lift A A.upperEmb.1 A.upperEmb.2 hu
  refine ⟨ε,ep,by linarith,by linarith,L.transition P.size ?_,U.transition Q.size ?_⟩
  · intro p
    have eq := lowerHeight A (L.coord p)
    rw [L.commutes,B.time] at eq
    have h : p.val.2.val ∈ Icc (b-ε) b := p.property.2
    constructor
    · apply nonneg_of_mul_nonneg_right _ (show 0 < (b-a)/2 by linarith)
      linarith [h.2]
    · apply le_of_mul_le_mul_left _ (show 0 < (b-a)/2 by linarith)
      linarith [h.1]
  · intro p
    have eq := upperHeight A (U.coord p)
    rw [U.commutes,B.time] at eq
    have h : p.val.2.val ∈ Icc b (b+ε) := p.property.2
    constructor
    · apply nonneg_of_mul_nonneg_right _ (show 0 < (c-b)/2 by linarith)
      linarith [h.1]
    · apply le_of_mul_le_mul_left _ (show 0 < (c-b)/2 by linarith)
      linarith [h.2]


variable {D : Set (Handle k q × Icc l r)}
theorem Transition.lowerDepth (B : CollarBand A l r)
    (T : Transition A D A.lower P.size) (p : D) :
    (T.read p).2.val = 2 * (b - p.val.2.val) / (b-a) := by
  have eq := lowerHeight A (enter P.size A.δ (T.read p))
  rw [T.commutes,B.time,distEnter] at eq
  rw [eq_div_iff (sub_pos.mpr P.interval.2.1).ne']
  linarith

theorem Transition.upperDepth (B : CollarBand A l r)
    (T : Transition A D A.upper Q.size) (p : D) :
    (T.read p).2.val = 2 * (p.val.2.val - b) / (c-b) := by
  have eq := upperHeight A (enter Q.size A.δ (T.read p))
  rw [T.commutes,B.time,distEnter] at eq
  rw [eq_div_iff (sub_pos.mpr Q.interval.2.1).ne']
  linarith

theorem Transition.lowerBoundary (B : CollarBand A l r)
    (T : Transition A D A.lower P.size) (p : D) (h : p.val.2.val = b) :
    (T.read p).1 = (A.data.lo.symm (A.δ • p.val.1.2.val),p.val.1.1) := by
  have eq := A.lowerEmb.1.injective ((T.commutes p).trans (B.middle _ h))
  have ht : (T.read p).2.val = 0 := by rw [T.lowerDepth A B,h]; simp
  rw [show T.read p = ((T.read p).1,(T.read p).2) from rfl,enterZero _ _ _ _ ht] at eq
  exact Prod.ext (Subtype.ext (congrArg (fun u => u.1.val) eq)) (congrArg (fun z : Handle (q+1) k => z.2) eq)

theorem Transition.upperBoundary (B : CollarBand A l r)
    (T : Transition A D A.upper Q.size) (p : D) (h : p.val.2.val = b) :
    (T.read p).1 = (A.data.hi.symm (A.δ • p.val.1.1.val),p.val.1.2) := by
  have eq := A.upperEmb.1.injective (((T.commutes p).trans (B.middle _ h)).trans (agree A _))
  have ht : (T.read p).2.val = 0 := by rw [T.upperDepth A B,h]; simp
  rw [show T.read p = ((T.read p).1,(T.read p).2) from rfl,enterZero _ _ _ _ ht] at eq
  exact Prod.ext (Subtype.ext (congrArg (fun u => u.1.val) eq)) (congrArg (fun z : Handle (k+1) q => z.2) eq)

end Seam
omit P Q

namespace Tilt
open scoped RealInnerProductSpace ContDiff
open SmoothManifolds ModelData
variable {i j : ℕ}

def pole (e : Coordinates i) := (e.symm 0).val

theorem unit (e : Coordinates i) : ‖pole e‖ = 1 := (e.symm 0).property

def loss (e : Coordinates i) (v : V (i+1)) : ℝ := 1 - ⟪pole e, v⟫

theorem loss_zero (e : Coordinates i) : loss e (pole e) = 0 := by
  rw [loss,real_inner_self_eq_norm_sq,unit]; norm_num

theorem bounds (e : Coordinates i) (v : Disk (i+1)) : loss e v.val ∈ Icc (0:ℝ) 2 := by
  have h := abs_real_inner_le_norm (pole e) v.val
  rw [unit,one_mul] at h
  obtain ⟨l,r⟩ := abs_le.mp (h.trans v.property)
  unfold loss
  constructor <;> linarith

/-- The opposite angular variable is read from the transverse disk. -/
def profile (e : Coordinates i) (f : Coordinates j) (δ : ℝ) (z : Handle (i+1) j) :=
  loss e z.1.val - loss f (f.symm (δ • z.2.val)).val

theorem profile_bounds (e : Coordinates i) (f : Coordinates j) (δ : ℝ)
    (z : Handle (i+1) j) : profile e f δ z ∈ Icc (-2:ℝ) 2 := by
  obtain ⟨l,r⟩ := bounds e z.1
  let w := f.symm (δ • z.2.val)
  obtain ⟨s,t⟩ := bounds f ⟨w.val,w.property.le⟩
  change 0 ≤ loss f w.val at s
  change loss f w.val ≤ 2 at t
  change -2 ≤ loss e z.1.val - loss f w.val ∧ loss e z.1.val - loss f w.val ≤ 2
  constructor <;> linarith

theorem profile_plot {e : Coordinates i} {f : Coordinates j} {δ : ℝ}
    (hf : Chart f) (room : ∀ x : Disk j, δ • x.val ∈ f.target)
    {m} {s : Set (ModelData.Euclidean m)} {p : s → Handle (i+1) j} {x : s}
    (hp : handlePlots (i+1) j s p x) : Germ x (profile e f δ ∘ p) := by
  have h : Germ x (fun y => ((p y).1.val,(p y).2.val)) := hp
  let u := fun y => δ • (p y).2.val
  have hu : Germ x u := h.snd.map (fun v => δ • v) (by fun_prop)
  have hc : ContinuousAt (f.symm ∘ u) x :=
    (show ContinuousAt f.symm (u x) from f.continuousAt_symm (room (p x).2)).comp hu.cont
  have hv : Germ x (fun y => (f.symm (u y)).val) :=
    (hf.2 _ x hc (f.map_target (room (p x).2))).mpr
      (hu.replace (Eventually.of_forall fun y => (f.right_inv (room (p y).2)).symm))
  exact (h.fst.pair hv).map (fun z => loss e z.1 - loss f z.2) (by
    unfold loss
    exact (contDiff_const.sub (contDiff_const.inner ℝ contDiff_fst)).sub
      (contDiff_const.sub (contDiff_const.inner ℝ contDiff_snd)))

include P Q
variable (A : Pair P Q)

def low (ε : ℝ) (z : Handle (q+1) k) :=
  b + ε * profile A.data.lo A.data.hi A.δ z

def high (ε : ℝ) (z : Handle (k+1) q) :=
  b - ε * profile A.data.hi A.data.lo A.δ z

theorem agree (ε : ℝ) (z w) (h : A.lower z = A.upper w) :
    low A ε z = high A ε w := by
  obtain ⟨x,y,rfl,rfl⟩ := (A.meet z w).mp h
  simp only [low,high,profile,wall]
  ring

omit P Q
/-- A segment to one of the two poles tests regularity even at the rim.
The interval plot only needs a one-sided derivative there. -/
theorem axial {E : Handle (i+1) j → C.W.X}
    (he : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (e : Coordinates i) (f : Coordinates j) (δ t ε : ℝ) (hε : ε ≠ 0)
    (g : C.W.X → ℝ) (z : Handle (i+1) j)
    (eq : ∀ᶠ w in 𝓝 z, g (E w) = t + ε * profile e f δ w) :
    ¬ IsCritical C.W.smooth g (E z) := by
  rintro ⟨b',G,⟨hb,hx,U,ho,hu,hg,eg⟩,zero⟩
  let L : ℝ → ModelData.Euclidean 1 := fun r _ => r
  obtain ⟨w,hw,hn⟩ : ∃ w : V (i+1), ‖w‖ = 1 ∧ ⟪pole e, w⟫ ≠ ⟪pole e, z.1.val⟫ := by
    by_cases h : ⟪pole e, pole e⟫ = ⟪pole e, z.1.val⟫
    · exact ⟨-pole e,by rw [norm_neg,unit],by
        rw [inner_neg_right,← h,real_inner_self_eq_norm_sq,unit]; norm_num⟩
    exact ⟨pole e,unit e,h⟩
  let S := {y : ModelData.Euclidean 1 | y 0 ∈ Icc (0:ℝ) 1}
  let ι : unitInterval → S := fun r => ⟨L r.val,r.property⟩
  let v := fun r : ℝ => (1-r) • z.1.val + r • w
  have v0 : v 0 = z.1.val := by simp [v]
  have ev (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖v r‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.1,
      Real.norm_of_nonneg (sub_nonneg.mpr hr.2),hw]
    nlinarith [mul_le_mul_of_nonneg_left z.1.property (sub_nonneg.mpr hr.2)]
  let p : S → Handle (i+1) j := fun y => (Crossing.disk (v (y.val 0)), z.2)
  have p0 : p (ι 0) = z := by
    change (Crossing.disk (v 0),z.2) = z
    simp [v0,Crossing.disk,z.1.property]
  have pl : Germ (ι 0) (vec ∘ p) := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun y => (v (y 0),z.2.val),?_,?_⟩
    · unfold v; fun_prop
    · exact Eventually.of_forall fun y => by simp [vec,p,Crossing.disk,ev _ y.property]
  have cp : Tendsto p (𝓝 (ι 0)) (𝓝 z) := by
    rw [← p0]
    exact ContinuousAt.prodMk
      (IsInducing.subtypeVal.continuousAt_iff.mpr pl.fst.cont) continuousAt_const
  have pe := (he z 1 S p (ι 0) p0).mp pl
  obtain ⟨V,oV,mV,F,hF,eF⟩ := pe.2 b' hb (by simpa [p0] using hx)
  have ef : (F ∘ L) 0 = (b' (E z)).val := by
    have h : F (L 0) = (b' (E (p (ι 0)))).val := eF.eq_of_nhds
    rwa [p0] at h
  have dg := (hg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  rw [← ef] at dg zero
  have dL : DifferentiableAt ℝ L 0 := by unfold L; fun_prop
  have dF := ((hF.contDiffAt (oV.mem_nhds mV)).differentiableAt (by simp)).comp 0 dL
  have der := dg.hasFDerivAt.comp_hasDerivAt _ dF.hasDerivAt
  rw [zero,zero_apply] at der
  have ci : ContinuousAt ι 0 := IsInducing.subtypeVal.continuousAt_iff.mpr ((show ContinuousAt L (0 : unitInterval).val from dL.continuousAt).comp continuousAt_subtype_val)
  have ct : Tendsto (E ∘ p) (𝓝 (ι 0)) (𝓝 (E z)) := by
    simpa only [Function.comp_apply,p0] using pe.1.tendsto
  let m := ε * (⟪pole e, w⟫ - ⟪pole e, z.1.val⟫)
  have line : ∀ᶠ r in 𝓝 (0 : unitInterval),
      (t + ε * profile e f δ z) - m * r.val = (G ∘ F ∘ L) r.val := by
    filter_upwards [ci.eventually eF,ci.eventually (ct.eventually eg),
      ci.eventually (cp.eventually eq)] with r hr hs heq
    have hv := ev _ r.property
    change F (L r.val) = (b' (E (p (ι r)))).val at hr
    change G (b' (E (p (ι r)))).val = g (E (p (ι r))) at hs
    simp only [Function.comp_apply,hr,hs,heq]
    have pp : (p (ι r)).1.val = v r.val := by
      change (Crossing.disk (v r.val)).val = _
      simp [Crossing.disk,hv]
    unfold profile loss
    rw [pp]
    change _ = t + ε * (1 - ⟪pole e, v r.val⟫ - (1 - ⟪pole f, (f.symm (δ • z.2.val)).val⟫))
    unfold v m
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring
  have dl := ((hasDerivAt_id' (0:ℝ)).const_mul m).const_sub (t + ε * profile e f δ z)
  have ee : (fun r => (t + ε * profile e f δ z) - m * r) =ᶠ[𝓝[Icc (0:ℝ) 1] 0] G ∘ F ∘ L := by
    change _ =ᶠ[𝓝[unitInterval] (0 : unitInterval).val] _
    rw [← map_nhds_subtype_val (0 : unitInterval)]
    exact line
  have ud := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) _ (left_mem_Icc.mpr zero_le_one)
  have e0 := ud.eq_deriv _ dl.hasDerivWithinAt
    (der.hasDerivWithinAt.congr_of_eventuallyEq ee line.self_of_nhds)
  exact (mul_ne_zero hε (sub_ne_zero.mpr hn)) (show m = 0 by simpa using e0)

theorem profile_cont (e : Coordinates i) (f : Coordinates j) (δ : ℝ)
    (room : ∀ x : Disk j, δ • x.val ∈ f.target) :
    Continuous (profile e f δ) := by
  have ce := f.symm.continuousOn.comp_continuous
    ((continuous_const (y := δ)).smul
      (continuous_subtype_val.comp (continuous_snd (X := Disk (i+1)) (Y := Disk j))))
    (fun z => room z.2)
  exact (continuous_const.sub (continuous_const.inner
    (continuous_subtype_val.comp continuous_fst))).sub
      (continuous_const.sub (continuous_const.inner (continuous_subtype_val.comp ce)))

private theorem onImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E : X → Y} (he : IsEmbedding E) {g : Y → ℝ} (h : Continuous (g ∘ E)) :
    ContinuousOn g (range E) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert h.comp he.toHomeomorph.symm.continuous using 1
  funext y
  exact congrArg g (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply y)).symm

include P Q
/-- The two formulas define one function on the compact handle union.
No smoothness across their common boundary is implicit in this definition. -/
def joined (ε : ℝ) (x : C.W.X) : ℝ := by
  classical
  exact if h : x ∈ range A.lower then low A ε h.choose
    else if h : x ∈ range A.upper then high A ε h.choose else H.h x

theorem joined_low (ε : ℝ) (z) : joined A ε (A.lower z) = low A ε z := by
  classical
  unfold joined
  rw [dite_eq_left (mem_range_self z)]
  exact congrArg _ (A.lowerEmb.1.injective (mem_range_self z).choose_spec)

theorem joined_high (ε : ℝ) (z) : joined A ε (A.upper z) = high A ε z := by
  classical
  unfold joined
  split
  · next h => exact agree A ε _ _ h.choose_spec
  rw [dite_eq_left (mem_range_self z)]
  exact congrArg _ (A.upperEmb.1.injective (mem_range_self z).choose_spec)

theorem joined_cont (ε : ℝ) : ContinuousOn (joined A ε) A.unionSet := by
  let := diskCompact (q+1)
  let := diskCompact (k+1)
  let := diskCompact k
  let := diskCompact q
  let := C.W.smooth.topologicalManifold.hausdorff
  refine ContinuousOn.union_of_isClosed (onImage A.lowerEmb.1 ?_) (onImage A.upperEmb.1 ?_)
    (isCompact_range A.lowerEmb.1.continuous).isClosed
    (isCompact_range A.upperEmb.1.continuous).isClosed
  · rw [show joined A ε ∘ A.lower = low A ε from funext (joined_low A ε)]
    exact continuous_const.add (continuous_const.mul (profile_cont _ _ _ A.data.hiRoom))
  · rw [show joined A ε ∘ A.upper = high A ε from funext (joined_high A ε)]
    exact continuous_const.sub (continuous_const.mul (profile_cont _ _ _ A.data.loRoom))

theorem joined_values {ε : ℝ} (hε : 0 < ε) (ha : a < b - 2*ε) (hc : b + 2*ε < c) :
    MapsTo (joined A ε) A.unionSet (Ioo a c) := by
  rintro x (⟨z,rfl⟩|⟨z,rfl⟩)
  · rw [joined_low,low]
    obtain ⟨l,r⟩ := profile_bounds A.data.lo A.data.hi A.δ z
    constructor <;> nlinarith
  · rw [joined_high,high]
    obtain ⟨l,r⟩ := profile_bounds A.data.hi A.data.lo A.δ z
    constructor <;> nlinarith

theorem joined_regular {ε : ℝ} (hε : 0 < ε) (x) (hx : x ∈ A.unionSet) :
    ¬ IsCritical C.W.smooth (joined A ε) x := by
  rcases hx with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact axial A.lowerEmb.2 A.data.lo A.data.hi A.δ b ε hε.ne' _ z
      (Eventually.of_forall (joined_low A ε))
  · refine axial A.upperEmb.2 A.data.hi A.data.lo A.δ b (-ε) (neg_ne_zero.mpr hε.ne') _ z ?_
    exact Eventually.of_forall fun w => by rw [joined_high,high,neg_mul,sub_eq_add_neg]


omit P Q
open private JointTopology.TraceMorse.invPlot JointTopology.TraceMorse.fromPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage

theorem smoothIn {E : Handle (i+1) j → C.W.X}
    (he : IsEmbedding E)
    (hs : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (e : Coordinates i) (f : Coordinates j) (δ t ε : ℝ)
    (hf : Chart f) (room : ∀ z : Disk j, δ • z.val ∈ f.target)
    (g : C.W.X → ℝ) (eq : ∀ w, g (E w) = t + ε * profile e f δ w)
    (x) (hx : x ∈ interior (range E)) :
    PartitionData.ScalarContDiffAt ⊤ C.W.smooth.smoothStructure.val g x := by
  classical
  let : Nonempty (Handle (i+1) j) := ⟨Crossing.disk 0,Crossing.disk 0⟩
  have ev : ∀ᶠ y in 𝓝 x, y ∈ range E := mem_interior_iff_mem_nhds.mp hx
  let p := Function.invFun E
  have pe : E ∘ p =ᶠ[𝓝 x] id :=
    ev.mono fun _ h =>
      Function.invFun_eq h
  have cp : ContinuousAt p x := he.isInducing.continuousAt_iff.mpr
    (continuousAt_id.congr pe.symm)
  have cg : ContinuousAt g x := by
    have c : Continuous (fun w => t + ε * profile e f δ w) :=
      continuous_const.add (continuous_const.mul (profile_cont _ _ _ room))
    exact (c.continuousAt.comp cp).congr (pe.mono fun y hy =>
      (eq (p y)).symm.trans (congrArg g hy))
  refine ⟨continuousAt_pi.mpr fun _ => cg,?_⟩
  intro b' hb hx'
  have inv := JointTopology.TraceMorse.invPlot (S := C.W.smooth) hb hx'
  have ct : Tendsto b'.symm (𝓝 (b' x)) (𝓝 x) := by
    simpa only [b'.left_inv hx'] using inv.1.tendsto
  have pl := (hs _ _ _ (p ∘ b'.symm) (b' x) rfl).mpr
    (Transport.charts_congr inv (pe.comp_tendsto ct).symm)
  have gm := profile_plot (e := e) hf room pl
  have ag := gm.map (fun u => t + ε*u) (by fun_prop)
  obtain ⟨U,o,m,G,dG,eg⟩ := JointTopology.TraceMorse.fromPlot (f := g) hx'
    (ag.replace ((ct.eventually pe).mono fun y hy =>
      (eq (p (b'.symm y))).symm.trans (congrArg g hy)))
  exact ⟨U,o,m,fun y _ => G y,contDiffOn_pi.mpr fun _ => dG,
    eg.mono fun _ h => funext fun _ => h⟩

include P Q
theorem joined_smooth (ε : ℝ) (x)
    (hx : x ∈ interior (range A.lower) ∪ interior (range A.upper)) :
    PartitionData.ScalarContDiffAt ⊤ C.W.smooth.smoothStructure.val (joined A ε) x := by
  rcases hx with h|h
  · exact smoothIn A.lowerEmb.1 A.lowerEmb.2 A.data.lo A.data.hi A.δ b ε
      A.data.hiChart A.data.hiRoom _ (joined_low A ε) x h
  · refine smoothIn A.upperEmb.1 A.upperEmb.2 A.data.hi A.data.lo A.δ b (-ε)
      A.data.loChart A.data.loRoom _ ?_ x h
    intro w
    rw [joined_high,high,neg_mul,sub_eq_add_neg]

theorem outside (ε : ℝ) {x} (hx : x ∉ A.unionSet) :
    joined A ε =ᶠ[𝓝 x] H.h := by
  classical
  let := C.W.smooth.topologicalManifold.hausdorff
  filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  have l : y ∉ range A.lower := fun h => hy (Or.inl h)
  have r : y ∉ range A.upper := fun h => hy (Or.inr h)
  simp [joined,l,r]

/-- This only tests for vanishing chart differentials. The raw piecewise
function can be discontinuous on the exterior boundary of the union. -/
theorem noCritical {ε : ℝ} (hε : 0 < ε) : regular C (joined A ε) a c := by
  intro x hx
  by_cases h : x ∈ A.unionSet
  · exact joined_regular A hε x h
  have eq := outside A ε h
  have old : x ∈ slab H.h a c := by
    change joined A ε x ∈ Icc a c at hx
    rwa [eq.eq_of_nhds] at hx
  rintro ⟨e,g,⟨he,hm,U,ho,hu,hg,eg⟩,hz⟩
  have crit : IsCritical C.W.smooth H.h x :=
    ⟨e,g,⟨he,hm,U,ho,hu,hg,eg.trans eq⟩,hz⟩
  rcases A.captures x old crit with m|m
  · exact h (.inl (interior_subset m))
  · exact h (.inr (interior_subset m))

theorem smallAmplitude :
    ∃ ε : ℝ, 0 < ε ∧ MapsTo (joined A ε) A.unionSet (Ioo a c) := by
  obtain ⟨ε,hε,h⟩ := exists_between
    (half_pos (lt_min (sub_pos.mpr P.interval.2.1) (sub_pos.mpr Q.interval.2.1)))
  have ea := min_le_left (b-a) (c-b)
  have ec := min_le_right (b-a) (c-b)
  exact ⟨ε,hε,joined_values A hε (by linarith) (by linarith)⟩

omit P Q

open Asymptotics

/-- Near the origin, squared chord distance in an immersed chart
increases strictly in the radial direction. -/
theorem chord {z : V i → V j} {r : V j → V i} (hz : ContDiffAt ℝ 1 z 0)
    (hr : DifferentiableAt ℝ r 0) (zero : z 0 = 0)
    (inv : ∀ᶠ x in 𝓝 0, r (z x) = x) :
    ∀ᶠ x in 𝓝 (0 : V i), x ≠ 0 → 0 < ⟪z x, fderiv ℝ z x x⟫ := by
  have r0 : r 0 = 0 := by simpa only [zero] using inv.self_of_nhds
  have ct : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [zero] using hz.continuousAt.tendsto
  have big : (fun x => x) =O[𝓝 0] z := by
    have h := hr.hasFDerivAt.isBigO_sub.comp_tendsto ct
    simp only [r0,sub_zero,Function.comp_def] at h
    exact h.congr' inv EventuallyEq.rfl
  have d := hz.continuousAt_fderiv (by simp)
  have small : (fun x => (fderiv ℝ z 0 - fderiv ℝ z x) x) =o[𝓝 0] fun x => x := by
    apply IsLittleO.of_bound
    intro c hc
    have dc : ContinuousAt (fun x => ‖fderiv ℝ z 0 - fderiv ℝ z x‖) 0 :=
      (continuousAt_const.sub d).norm
    filter_upwards [dc.eventually (gt_mem_nhds (show ‖fderiv ℝ z 0 - fderiv ℝ z 0‖ < c by
      simpa using hc))] with x hx
    exact ((fderiv ℝ z 0 - fderiv ℝ z x).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _))
  have err := (hz.differentiableAt (by simp)).hasFDerivAt.isLittleO
  simp only [zero,sub_zero] at err
  have rem := ((err.add small).trans_isBigO big).def (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [rem,inv] with x hx hi
  intro hn
  have nz : 0 < ‖z x‖ := norm_pos_iff.mpr fun e => hn (hi.symm.trans (e ▸ r0))
  simp only [sub_apply,sub_add_sub_cancel] at hx
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (z x) (z x - fderiv ℝ z x x))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  nlinarith [mul_le_mul_of_nonneg_left hx nz.le]

def offset (e : Coordinates i) (x : V i) := (e.symm x).val - pole e

theorem offsetSmooth {e : Coordinates i} (he : Chart e) :
    ContDiffAt ℝ ∞ (offset e) 0 := by
  obtain ⟨g,⟨U,o,h,d⟩,eq⟩ := fromTests e.target he.1 (offset e) (by
    intro n S p y hy hp pl
    have hc : ContinuousAt (e.symm ∘ p) y := (e.continuousAt_symm (hp y)).comp pl.cont
    have hs : Germ y (fun t => (e.symm (p t)).val) :=
      (he.2 _ y hc (e.map_target (hp y))).mpr
        (pl.replace (Eventually.of_forall fun t => (e.right_inv (hp t)).symm))
    exact hs.map (fun v => v - pole e) (by fun_prop))
  exact (d.contDiffAt (o.mem_nhds h)).congr_of_eventuallyEq
    ((eq.and (e.open_target.eventually_mem he.1)).mono fun _ h => (h.1 h.2).symm)

theorem offsetInverse {e : Coordinates i} (he : Chart e) :
    ∃ r : V (i+1) → V i, DifferentiableAt ℝ r 0 ∧
      ∀ᶠ x in 𝓝 0, r (offset e x) = x := by
  let A := offset e '' e.target
  have hA : (0 : V (i+1)) ∈ A := ⟨0,he.1,sub_self _⟩
  let l := Function.invFunOn (offset e) e.target
  have inv : ∀ x ∈ e.target, l (offset e x) = x := by
    intro x hx
    have inj : InjOn (offset e) e.target := fun _ ha _ hb h =>
      e.symm.injOn ha hb (Subtype.ext (sub_left_inj.mp h))
    exact inj.leftInvOn_invFunOn hx
  obtain ⟨g,⟨U,o,h,d⟩,eq⟩ := fromTests A hA l (by
    intro n S p y hy hp pl
    choose u hu eu using (show ∀ t, ∃ x ∈ e.target, offset e x = p t from hp)
    have val : (fun t => (e.symm (u t)).val) = fun t => p t + pole e :=
      funext fun t => sub_eq_iff_eq_add.mp (eu t)
    have hs : Germ y (fun t => (e.symm (u t)).val) := by
      rw [val]
      exact pl.map (fun v => v + pole e) (by fun_prop)
    have hc : ContinuousAt (e.symm ∘ u) y :=
      IsInducing.subtypeVal.continuousAt_iff.mpr hs.cont
    have hl : Germ y (fun t => e (e.symm (u t))) :=
      (he.2 _ y hc (e.map_target (hu y))).mp hs
    refine hl.replace (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply,← eu t,e.right_inv (hu t),inv _ (hu t)])
  have ct : Tendsto (offset e) (𝓝 0) (𝓝 0) := by
    simpa only [offset,pole,sub_self] using (offsetSmooth he).continuousAt.tendsto
  refine ⟨g,(d.contDiffAt (o.mem_nhds h)).differentiableAt (by simp),?_⟩
  filter_upwards [ct.eventually eq,e.open_target.eventually_mem he.1] with x hx ht
  exact (hx ⟨x,ht,rfl⟩).trans (inv _ ht)

def transverse (e : Coordinates i) (x : V i) := loss e (e.symm x).val

theorem chord_eq (e : Coordinates i) (x : V i) :
    ‖offset e x‖^2 = 2 * transverse e x := by
  rw [offset,norm_sub_sq_real,unit,(e.symm x).property,real_inner_comm]
  unfold transverse loss
  ring

theorem transverseRadial {e : Coordinates i} (he : Chart e) :
    ∀ᶠ x in 𝓝 (0 : V i), x ≠ 0 → 0 < fderiv ℝ (transverse e) x x := by
  obtain ⟨r,dr,inv⟩ := offsetInverse he
  have hz : ContDiffAt ℝ 1 (offset e) 0 := (offsetSmooth he).of_le (by simp)
  filter_upwards [chord hz dr (sub_self _) inv,hz.eventually (by simp)] with x hx hd
  intro hn
  have eq : transverse e = (fun y => (2:ℝ)⁻¹ • ‖offset e y‖^2) := by
    funext y
    rw [smul_eq_mul,chord_eq]; ring
  have der := (hd.differentiableAt (by simp)).hasFDerivAt.norm_sq.const_smul ((2:ℝ)⁻¹)
  rw [eq]
  change 0 < fderiv ℝ ((2:ℝ)⁻¹ • fun y => ‖offset e y‖^2) x x
  rw [der.fderiv]
  simpa [ContinuousLinearMap.comp_apply] using hx hn

theorem transverseThin {e : Coordinates i} (he : Chart e) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < δ → ∀ x : Disk i, x.val ≠ 0 →
      0 < fderiv ℝ (fun v => transverse e (δ • v)) x.val x.val := by
  have hz : ContDiffAt ℝ 1 (offset e) 0 := (offsetSmooth he).of_le (by simp)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    ((transverseRadial he).and (hz.eventually (by simp)))
  filter_upwards [gt_mem_nhds hr] with δ hd
  intro hp x hx
  have mem : δ • x.val ∈ Metric.ball (0 : V i) r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hp.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hp.le x.property) hd
  obtain ⟨pos,sm⟩ := sub mem
  have diff : DifferentiableAt ℝ (transverse e) (δ • x.val) := by
    have eq : transverse e = (fun y => (2:ℝ)⁻¹ • ‖offset e y‖^2) := by
      funext y
      rw [smul_eq_mul,chord_eq]; ring
    rw [eq]
    exact ((sm.differentiableAt (by simp)).hasFDerivAt.norm_sq.const_smul ((2:ℝ)⁻¹)).differentiableAt
  let m := δ • ContinuousLinearMap.id ℝ (V i)
  have d := (show DifferentiableAt ℝ (transverse e) (m x.val) from diff).hasFDerivAt.comp
    x.val m.hasFDerivAt
  change 0 < fderiv ℝ (transverse e ∘ m) x.val x.val
  rw [d.fderiv]
  exact pos (smul_ne_zero hp.ne' hx)

def Increasing (e : Coordinates i) (δ : ℝ) : Prop :=
  ∀ x : Disk i, x.val ≠ 0 →
    0 < fderiv ℝ (fun v => transverse e (δ • v)) x.val x.val

include P Q
theorem increasingPair (ho : Once P Q) :
    ∃ B : Pair P Q, Increasing B.data.lo B.δ ∧ Increasing B.data.hi B.δ := by
  obtain ⟨lo,hi,cl,ch,r,hr,_,ok⟩ := standardCharts P Q ho
  have ev := (eventuallyThin P.pos).and ((eventuallyThin Q.pos).and
    ((gt_mem_nhds hr).and ((transverseThin cl).and (transverseThin ch))))
  obtain ⟨δ,hd,ph,qh,lt,l,h⟩ := (frequently_gt_nhds (0:ℝ) |>.and_eventually ev).exists
  obtain ⟨D,rfl,rfl⟩ := ok δ hd lt.le
  exact ⟨⟨δ,ph hd,qh hd,D⟩,l hd,h hd⟩

omit P Q

/-- The cutoff changes only on the annulus with squared radii 1/16 and 1/8. -/
def gate (t : ℝ) := Real.smoothTransition (16*t-1)

theorem gateSmooth : ContDiff ℝ ∞ gate :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 16*t-1))

theorem gateMono : Monotone gate :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem gateZero {t : ℝ} (ht : t ≤ 1/16) : gate t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem gateOne {t : ℝ} (ht : 1/8 ≤ t) : gate t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

open Radial

def tapered (e : Coordinates i) (f : Coordinates j) (s δ m ε : ℝ)
    (v : Disk (i+1)) (x : V j) :=
  ε * (loss e v.val - transverse f (δ • x)) -
    m * (gate (‖x‖^2) * weight s δ x) * (1 - ‖v.val‖^2)

theorem tapered_zero (e : Coordinates i) (f : Coordinates j) (s δ m ε : ℝ)
    (z : Handle (i+1) j) (hz : ‖z.2.val‖^2 ≤ 1/16) :
    tapered e f s δ m ε z.1 z.2.val = ε * profile e f δ z := by
  simp [tapered,gateZero hz,profile,transverse]

theorem tapered_wall (e : Coordinates i) (f : Coordinates j) (s δ m ε : ℝ)
    (z : Handle (i+1) j) (hz : ‖z.1.val‖ = 1) :
    tapered e f s δ m ε z.1 z.2.val = ε * profile e f δ z := by
  simp [tapered,hz,profile,transverse]

theorem tapered_deriv (e : Coordinates i) {f : Coordinates j} (s : ℝ) {δ m ε : ℝ}
    (inc : Increasing f δ) (hm : 0 < m) (hε : 0 < ε)
    (v : Disk (i+1)) (x : Disk j) (hx : x.val ≠ 0) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt
      (fun t : ℝ => tapered e f s δ m ε v (t • x.val)) d 1 := by
  let g := fun y : V j => transverse f (δ • y)
  have pos : 0 < fderiv ℝ g x.val x.val := inc x hx
  have dg : DifferentiableAt ℝ g x.val := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h,zero_apply] at pos
    exact lt_irrefl _ pos
  have ds : HasDerivAt (fun t : ℝ => t • x.val) x.val 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x.val
  have dt := (show DifferentiableAt ℝ g ((1:ℝ) • x.val) by simpa).hasFDerivAt.comp_hasDerivAt 1 ds
  have dt' : HasDerivAt (fun t : ℝ => g (t • x.val)) (fderiv ℝ g x.val x.val) 1 := by
    simpa [Function.comp_def] using dt
  let W := fun t : ℝ => gate (‖t • x.val‖^2) * weight s δ (t • x.val)
  have dw : DifferentiableAt ℝ W 1 := by
    have h : ContDiff ℝ ∞ W :=
      (gateSmooth.comp (ContDiff.norm_sq (𝕜 := ℝ) (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t • x.val)))).mul
        ((weightSmooth s δ).comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t • x.val)))
    exact h.differentiable (by simp) _
  have mw : MonotoneOn W (Ioi 0) := by
    intro u hu t ht h
    have cmp (y : V j) : ‖u • y‖^2 ≤ ‖t • y‖^2 := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (le_of_lt hu),Real.norm_of_nonneg (le_of_lt ht)]
      exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hu) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)) _
    apply mul_le_mul (gateMono (cmp _)) _ (weight_pos _ _ _).le (Real.smoothTransition.nonneg _)
    unfold weight
    rw [smul_comm δ u,smul_comm δ t,smul_comm (radius (-1) s) u,smul_comm (radius (-1) s) t]
    exact add_le_add_right (cmp _) _
  have pw : 0 ≤ deriv W 1 := by
    rw [← derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    exact mw.derivWithin_nonneg
  have pv : 0 ≤ 1 - ‖v.val‖^2 := by nlinarith [v.property,norm_nonneg v.val]
  refine ⟨_,?_,((dt'.const_sub (loss e v.val)).const_mul ε).sub
      ((dw.hasDerivAt.const_mul m).mul_const (1 - ‖v.val‖^2))⟩
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hε (neg_neg_of_pos pos)).trans_le (mul_nonneg (mul_nonneg hm.le pw) pv))

open SmoothManifolds
theorem tapered_regular {E : Handle (i+1) j → C.W.X}
    (he : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (e : Coordinates i) {f : Coordinates j} (s t : ℝ) {δ m ε σ : ℝ}
    (inc : Increasing f δ) (hm : 0 < m) (hε : 0 < ε) (hσ : σ ≠ 0)
    (g : C.W.X → ℝ) (z : Handle (i+1) j) (hz : ‖z.2.val‖ < 1)
    (eq : ∀ᶠ w in 𝓝 z, g (E w) = t + σ * tapered e f s δ m ε w.1 w.2.val) :
    ¬ IsCritical C.W.smooth g (E z) := by
  by_cases hx : z.2.val = 0
  · refine axial he e f δ t (σ*ε) (mul_ne_zero hσ hε.ne') g z ?_
    have ct : Continuous (fun w : Handle (i+1) j => ‖w.2.val‖^2) := by fun_prop
    filter_upwards [eq,ct.continuousAt.eventually
      (gt_mem_nhds (show ‖z.2.val‖^2 < 1/16 by rw [hx]; norm_num))] with w hw h
    rw [hw,tapered_zero _ _ _ _ _ _ w (le_of_lt h),mul_assoc]
  obtain ⟨d',hd',der⟩ := tapered_deriv e s inc hm hε z.1 z.2 hx
  rintro ⟨b',G,⟨hb,hx',U,ho,hu,hg,eg⟩,zero⟩
  let L : ℝ → ModelData.Euclidean 1 := fun r _ => r
  let S : Set (ModelData.Euclidean 1) := univ
  let ι : ℝ → S := fun r => ⟨L r,mem_univ _⟩
  have cv : Continuous (fun r : ℝ => r • z.2.val) := by fun_prop
  have ev : ∀ᶠ r in 𝓝 (1:ℝ), ‖r • z.2.val‖ ≤ 1 :=
    (cv.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(1:ℝ) • z.2.val‖ < 1 by simpa))).mono fun _ h => le_of_lt h
  let p : S → Handle (i+1) j := fun y => (z.1,Crossing.disk (y.val 0 • z.2.val))
  have p0 : p (ι 1) = z := by
    change (z.1,Crossing.disk ((1:ℝ) • z.2.val)) = z
    simp [Crossing.disk,hz.le]
  have pl : Germ (ι 1) (vec ∘ p) := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun y => (z.1.val,y 0 • z.2.val),by fun_prop,?_⟩
    have ct : Tendsto (fun y : S => y.val 0) (𝓝 (ι 1)) (𝓝 1) :=
      ((continuous_apply _).comp continuous_subtype_val).continuousAt
    filter_upwards [ct.eventually ev] with y hy
    simp [vec,p,Crossing.disk,hy]
  have cp : Tendsto p (𝓝 (ι 1)) (𝓝 z) := by
    rw [← p0]
    exact ContinuousAt.prodMk continuousAt_const
      (IsInducing.subtypeVal.continuousAt_iff.mpr pl.snd.cont)
  have pe := (he z 1 S p (ι 1) p0).mp pl
  obtain ⟨V,oV,mV,F,hF,eF⟩ := pe.2 b' hb (by simpa [p0] using hx')
  have ef : (F ∘ L) 1 = (b' (E z)).val := by
    have h : F (L 1) = (b' (E (p (ι 1)))).val := eF.eq_of_nhds
    rwa [p0] at h
  have dg := (hg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  rw [← ef] at dg zero
  have dL : DifferentiableAt ℝ L 1 := by unfold L; fun_prop
  have dF := ((hF.contDiffAt (oV.mem_nhds mV)).differentiableAt (by simp)).comp 1 dL
  have dz := dg.hasFDerivAt.comp_hasDerivAt _ dF.hasDerivAt
  rw [zero,zero_apply] at dz
  have ci : ContinuousAt ι 1 := IsInducing.subtypeVal.continuousAt_iff.mpr dL.continuousAt
  have ct : Tendsto (E ∘ p) (𝓝 (ι 1)) (𝓝 (E z)) := by
    simpa only [Function.comp_apply,p0] using pe.1.tendsto
  apply mul_ne_zero hσ hd'.ne
  apply ((der.const_mul σ).const_add t).unique
  apply dz.congr_of_eventuallyEq
  filter_upwards [ci.eventually eF,ci.eventually (ct.eventually eg),
    ci.eventually (cp.eventually eq),ev] with r hr hs heq hv
  change F (L r) = (b' (E (p (ι r)))).val at hr
  change G (b' (E (p (ι r)))).val = g (E (p (ι r))) at hs
  have pp : (p (ι r)).2.val = r • z.2.val := by
    change (Crossing.disk (r • z.2.val)).val = _
    simp [Crossing.disk,hv]
  simp only [Function.comp_apply,hr,hs,heq,pp]
  rfl
end Tilt
end Pair
end Cancellation
end IndexGeometry.TOP08.SideMorse
namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set Filter Topology QuadraticData
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C}
  {a b c : ℝ} {k q : ℕ}
namespace Cancellation
open Crossing Surgery.CrossingProof
open Subhandle Middle
variable {P : Piece H a b k (q+1)} {Q : Piece H b c (k+1) q}
namespace Pair

namespace Patch
open SmoothManifolds Tilt
open scoped ContDiff
variable {i j : ℕ}

/-- A scalar smooth on all subset plots of a compact embedded handle
extends smoothly across its entire boundary, including corners. -/
theorem extendScalar {E : Handle i j → C.W.X} (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots i j) (charts C.W.smooth) E z)
    (f : Handle i j → ℝ)
    (smooth : ∀ {m} {s : Set (ModelData.Euclidean m)} {p : s → Handle i j} {x : s},
      handlePlots i j s p x → Surgery.CrossingProof.Germ x (f ∘ p)) :
    ∃ F : C.W.X → ℝ, IsSmoothReal C.W.smooth F ∧ ∀ z, F (E z) = f z := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let K := range E
  let read := emb.toHomeomorph.symm
  have right (y : K) : E (read y) = y.val :=
    congrArg Subtype.val (emb.toHomeomorph.apply_symm_apply y)
  let g : K → ModelData.Euclidean 1 := fun x _ => f (read x)
  have loc : LocallySmoothOnSubset C.W.smooth.smoothStructure.val K g := by
    intro x
    obtain ⟨c,hc,hx⟩ := C.W.smooth.smoothStructure.property.1.1 x.val
    let S := (fun y => (c y).val) '' (K ∩ c.source)
    let z : S := ⟨(c x.val).val,⟨x.val,⟨x.property,hx⟩,rfl⟩⟩
    choose p hp eq using (show ∀ u : S, ∃ y, y ∈ K ∩ c.source ∧ (c y).val = u.val
      from fun u => u.property)
    let q : S → K := fun u => ⟨p u,(hp u).1⟩
    have pc : ContinuousAt p z := by
      have ct : Continuous (c ∘ p) := IsInducing.subtypeVal.continuous_iff.mpr
        (by rw [show Subtype.val ∘ c ∘ p = Subtype.val from funext eq]; exact continuous_subtype_val)
      have cp : ContinuousAt (c.symm ∘ (c ∘ p)) z := (c.symm.continuousAt (c.map_source (hp z).2)).comp (f := c ∘ p) ct.continuousAt
      exact cp.congr (Eventually.of_forall fun u => c.left_inv (hp u).2)
    have pl : charts C.W.smooth S p z :=
      (DGlue.testChart C.W.smooth hc _ _ _ (hp z).2).mpr
        ⟨pc,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
          Eventually.of_forall fun u => (eq u).symm⟩
    have hpl := (test _ _ _ (read ∘ q) z rfl).mpr
      (show charts C.W.smooth S (E ∘ read ∘ q) z by
        rw [show E ∘ read ∘ q = p from funext fun u => right (q u)]; exact pl)
    obtain ⟨U,o,m,F,dF,ef⟩ := smooth hpl
    obtain ⟨T,ht,sub⟩ := (mem_nhds_subtype _ z _).mp ef
    have ct : ContinuousAt (fun y => (c y).val) x.val :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
    obtain ⟨V,subV,oV,mV⟩ := mem_nhds_iff.mp
      (inter_mem (c.open_source.mem_nhds hx) (ct.preimage_mem_nhds (inter_mem (o.mem_nhds m) ht)))
    refine ⟨V,oV,mV,fun y _ => F (c y).val,?_,?_⟩
    · intro y hy
      exact scalarContDiffAt_of_chart C.W.smooth.smoothStructure.property.1 hc
        (subV hy).1 ⟨U,o,(subV hy).2.1,F,dF,EventuallyEq.rfl⟩
    · intro y hy
      let u : S := ⟨(c y.val).val,y.val,⟨y.property,(subV hy).1⟩,rfl⟩
      have he : q u = y := Subtype.ext
        (c.injOn (hp u).2 (subV hy).1 (Subtype.ext (eq u)))
      have h : F (c y.val).val = f (read (q u)) := sub (a := u) (subV hy).2.2
      rw [he] at h
      exact funext fun _ => h
  let := diskCompact i
  let := diskCompact j
  obtain ⟨F,hF,he,_⟩ := exists_supported_smooth_extension C.W.smooth K univ
    (isCompact_range emb.continuous).isClosed isOpen_univ (subset_univ _) g loc
  refine ⟨fun y => F y 0,fun y =>
    (manifoldContDiffToEuclideanAt_iff_coordinates _ _ F y).mp (hF y) 0,fun z => ?_⟩
  exact (congrFun (he ⟨E z,mem_range_self _⟩) 0).trans
    (congrArg f (emb.toHomeomorph_symm_apply z))

/-- Relative openness at a handle wall. Extend the disk radially by a short
flow collar on the other side and apply invariance of domain. -/
theorem halfOpen (dim : i+j = d+1) {E : Handle i j → C.W.X} (emb : IsEmbedding E)
    {σ : ℝ} (sign : σ = 1 ∨ σ = -1)
    (side : ∀ z, σ * (H.h (E z) - b) ≤ 0)
    (wallTime : ∀ z, ‖z.1.val‖ = 1 → H.h (E z) = b)
    (reg : ∃ l r : ℝ, 0 ≤ l ∧ l < b ∧ b < r ∧ r ≤ 1 ∧ regular C H.h l r)
    (z : Handle i j) (hz : ‖z.2.val‖ < 1) :
    ∀ᶠ y in 𝓝 (E z), σ * (H.h y - b) ≤ 0 → y ∈ range E := by
  have fin : Module.finrank ℝ (Plane i j) = d+1 := by simp [Module.finrank_prod,dim]
  by_cases hi : ‖z.1.val‖ < 1
  · let D := {p : Plane i j | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
    have od : IsOpen D := (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
    let f : D → Handle i j := fun p => (⟨_,p.property.1.le⟩,⟨_,p.property.2.le⟩)
    have cf : Continuous f := by unfold f; fun_prop
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg vec h)
    have op := openImage (C := C) fin od (E ∘ f) (emb.continuous.comp cf)
      (emb.injective.comp inj)
    filter_upwards [op.eventually_mem (show E z ∈ range (E ∘ f) from ⟨⟨vec z,hi,hz⟩,rfl⟩)]
      with y hy
    obtain ⟨p,rfl⟩ := hy
    exact fun _ => ⟨f p,rfl⟩
  have ze : ‖z.1.val‖ = 1 := le_antisymm z.1.property (le_of_not_gt hi)
  obtain ⟨l,r,hl,lb,br,hr,regularity⟩ := reg
  obtain ⟨tr,prod⟩ := H.flow.travel _ _ hl hr regularity
  let F := fun p : level H.h b × Icc l r => H.flow.move p.1.val p.2.val
  have hb : b ∈ Icc l r := ⟨lb.le,br.le⟩
  have flow : IsEmbedding F := (prod b hb).1
  let η := min (b-l) (r-b)
  have pos : 0 < η := lt_min (sub_pos.mpr lb) (sub_pos.mpr br)
  let D := {p : Plane i j | ‖p.1‖ ∈ Ioo 0 (1+η) ∧ ‖p.2‖ < 1}
  have od : IsOpen D := (isOpen_Ioo.preimage continuous_fst.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  let n := fun p : D => ‖p.val.1‖
  have cn : Continuous n := continuous_subtype_val.fst.norm
  have pn (p : D) : 0 < n p := p.property.1.1
  let base : D → Handle i j := fun p =>
    (⟨(n p)⁻¹ • p.val.1,by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (pn p).le)]
      exact (inv_mul_cancel₀ (pn p).ne').le⟩,⟨_,p.property.2.le⟩)
  have cb : Continuous base := by
    exact (((cn.inv₀ (fun p => (pn p).ne')).smul continuous_subtype_val.fst).subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _)
  have norm (p : D) : ‖(base p).1.val‖ = 1 :=
    (norm_smul_of_nonneg (inv_nonneg.mpr (pn p).le) _).trans (inv_mul_cancel₀ (pn p).ne')
  have recover (p : D) : n p • (base p).1.val = p.val.1 := smul_inv_smul₀ (pn p).ne' _
  let inside : D → Handle i j := fun p =>
    (⟨min (n p) 1 • (base p).1.val,by
      rw [norm_smul_of_nonneg (le_min (pn p).le zero_le_one),norm,mul_one]
      exact min_le_right _ _⟩,(base p).2)
  have ci : Continuous inside :=
    ((((cn.min continuous_const).smul (continuous_subtype_val.comp cb.fst))).subtype_mk _).prodMk cb.snd
  have orig (p : D) (h : n p ≤ 1) : vec (inside p) = p.val := by
    exact Prod.ext (by change min (n p) 1 • (base p).1.val = _; rw [min_eq_left h,recover]) rfl
  let t := fun p : D => b + σ * max (n p - 1) 0
  have ct : Continuous t := by unfold t; fun_prop
  have bound (p : D) : t p ∈ Icc l r := by
    have sm : n p < 1 + min (b-l) (r-b) := p.property.1.2
    have le := lt_min_iff.mp (show n p - 1 < min (b-l) (r-b) by linarith)
    unfold t
    have h0 := le_max_right (n p - 1) (0:ℝ)
    have h1 := max_lt le.1 (sub_pos.mpr lb)
    have h2 := max_lt le.2 (sub_pos.mpr br)
    rcases sign with h|h <;> rw [h] <;> constructor <;> linarith only [h0,h1,h2,lb,br]
  let lift : D → level H.h b × Icc l r :=
    fun p => (⟨E (base p),wallTime _ (norm p)⟩,⟨t p,bound p⟩)
  have cl : Continuous lift := ((emb.continuous.comp cb).subtype_mk _).prodMk (ct.subtype_mk _)
  have out (p : D) (h : ¬ n p ≤ 1) : 0 < σ * (H.h (F (lift p)) - b) := by
    have ht : H.h (F (lift p)) = t p := (tr (E (base p))
      (show H.h (E (base p)) ∈ Icc l r by rw [wallTime _ (norm p)]; exact hb) _ (bound p)).1
    rw [ht,show t p = b + σ * (n p - 1) by
      unfold t; rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]]
    rcases sign with e|e <;> rw [e] <;> linarith
  let J := fun p : D => if n p ≤ 1 then E (inside p) else F (lift p)
  have cj : Continuous J := by
    apply (emb.continuous.comp ci).if_le (flow.continuous.comp cl) cn continuous_const
    intro p h
    have eq : inside p = base p := Prod.ext (Subtype.ext (by
      change min (n p) 1 • (base p).1.val = _; rw [h,min_self,one_smul])) rfl
    change E (inside p) = H.flow.move (E (base p)) (t p)
    rw [eq,show t p = H.h (E (base p)) by rw [wallTime _ (norm p)]; simp [t,h],H.flow.stay]
  have inj : Function.Injective J := by
    intro p q e
    unfold J at e
    split_ifs at e with hp hq hq
    · exact Subtype.ext ((orig p hp).symm.trans
        ((congrArg vec (emb.injective e)).trans (orig q hq)))
    · exact False.elim ((out q hq).not_ge (e ▸ side (inside p)))
    · exact False.elim ((out p hp).not_ge (e.symm ▸ side (inside q)))
    · have hh := flow.injective e
      have eq : base p = base q := emb.injective (congrArg (fun x => x.1.val) hh)
      have et : t p = t q := congrArg (fun x => x.2.val) hh
      unfold t at et
      rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hp)),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge hq))] at et
      have en : n p = n q := by rcases sign with g|g <;> rw [g] at et <;> linarith
      exact Subtype.ext (Prod.ext (by rw [← recover p,← recover q,en,eq])
        (congrArg (fun w => w.2.val) eq))
  let x : D := ⟨vec z,⟨by change 0 < ‖z.1.val‖; rw [ze]; norm_num,
    by change ‖z.1.val‖ < _; rw [ze]; linarith⟩,hz⟩
  have mem : E z ∈ range J := by
    have h : n x ≤ 1 := ze.le
    have eq := orig x h
    exact ⟨x, (ite_eq_left h).trans (congrArg E (Prod.ext (Subtype.ext (congrArg Prod.fst eq))
      (Subtype.ext (congrArg Prod.snd eq))))⟩
  filter_upwards [(openImage (C := C) fin od J cj inj).eventually_mem mem] with y hy
  obtain ⟨p,rfl⟩ := hy
  unfold J
  split
  · exact fun _ => mem_range_self _
  · next h => exact fun a => False.elim ((out p h).not_ge a)

def narrow (i j : ℕ) : Set (Handle i j) := {z | ‖z.2.val‖^2 ≤ 1/4}

theorem narrow_compact : IsCompact (narrow i j) := by
  let := diskCompact i
  let := diskCompact j
  exact (isClosed_le (by fun_prop : Continuous (fun z : Handle i j => ‖z.2.val‖^2))
    continuous_const).isCompact

/-- Smooth data on the ambient manifold. On the designated half the mask
only meets the handle, and it is one near the narrow tube. -/
structure Side (H : Height C) (a b c σ δ : ℝ) (E : Handle (i+1) j → C.W.X)
    (e : Coordinates i) (f : Coordinates j) where
  mask : C.W.X → ℝ
  gateExt : C.W.X → ℝ
  tiltExt : C.W.X → ℝ
  sm : IsSmoothReal C.W.smooth mask
  sg : IsSmoothReal C.W.smooth gateExt
  st : IsSmoothReal C.W.smooth tiltExt
  compact : IsCompact (sectionSupport mask)
  inside : MapsTo H.h (sectionSupport mask) (Ioo a c)
  sub : ∀ y ∈ sectionSupport mask, σ * (H.h y - b) ≤ 0 → y ∈ range E
  one : ∀ z ∈ narrow (i+1) j, ∀ᶠ y in 𝓝 (E z), mask y = 1
  gateEq : ∀ z, gateExt (E z) = gate (‖z.2.val‖^2)
  flat : ∀ z, 1/8 < ‖z.2.val‖^2 → ∀ᶠ y in 𝓝 (E z), gateExt y = 1
  tiltEq : ∀ z, tiltExt (E z) = profile e f δ z


theorem scalarContinuous {u : C.W.X → ℝ} (h : IsSmoothReal C.W.smooth u) :
    Continuous u := continuous_iff_continuousAt.mpr fun x =>
  ((scalarContDiffAt_iff _ _ u x).mp (h x)).1

theorem compose {u : C.W.X → ℝ} (h : IsSmoothReal C.W.smooth u)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) : IsSmoothReal C.W.smooth (v ∘ u) := by
  intro x
  apply (scalarContDiffAt_iff _ _ _ _).mpr
  refine ⟨(hv.continuous.comp (scalarContinuous h)).continuousAt,?_⟩
  intro c hc hx
  obtain ⟨V,o,m,F,d,eq⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (h x)).2 c hc hx
  exact ⟨V,o,m,v ∘ F,hv.comp_contDiffOn d,eq.fun_comp v⟩

theorem sideExists {E : Handle (i+1) j → C.W.X} (dim : (i+1)+j = d+1)
    (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    {e : Coordinates i} {f : Coordinates j} {σ δ : ℝ}
    (hf : Chart f) (room : ∀ x : Disk j, δ • x.val ∈ f.target)
    (sign : σ = 1 ∨ σ = -1)
    (side : ∀ z, σ * (H.h (E z) - b) ≤ 0)
    (wallTime : ∀ z, ‖z.1.val‖ = 1 → H.h (E z) = b)
    (reg : ∃ l r : ℝ, 0 ≤ l ∧ l < b ∧ b < r ∧ r ≤ 1 ∧ regular C H.h l r)
    (inside : MapsTo H.h (range E) (Ioo a c)) :
    Nonempty (Side H a b c σ δ E e f) := by
  obtain ⟨T,st,et⟩ := extendScalar emb test (profile e f δ) (fun h => profile_plot hf room h)
  obtain ⟨G,sg,eg⟩ := extendScalar emb test (fun z => ‖z.2.val‖^2) (by
    intro n S p x hp
    have h : Surgery.CrossingProof.Germ x (fun y => vec (p y)) := hp
    exact h.snd.map (fun v => ‖v‖^2) (contDiff_id.norm_sq ℝ))
  let U := H.h ⁻¹' Ioo a c ∩ interior {y | σ * (H.h y - b) ≤ 0 → y ∈ range E}
  have ch : Continuous H.h := continuous_iff_continuousAt.mpr fun x =>
    ((scalarContDiffAt_iff _ _ H.h x).mp (H.morse.1 x)).1
  have op : IsOpen U := (isOpen_Ioo.preimage ch).inter isOpen_interior
  have sub : E '' narrow (i+1) j ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    change ‖z.2.val‖^2 ≤ 1/4 at hz
    exact ⟨inside (mem_range_self _),mem_interior_iff_mem_nhds.mpr
      (halfOpen dim emb sign side wallTime reg z (by nlinarith))⟩
  obtain ⟨M,⟨sm,_,⟨V,o,m,eq⟩,su⟩,cm⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth _ U
      (narrow_compact.image emb.continuous) op sub
  refine ⟨⟨M,gate ∘ G,T,sm,compose sg gateSmooth,st,cm,fun _ h => (su h).1,fun y h => interior_subset (su h).2,
    fun z hz => (o.eventually_mem (m ⟨z,hz,rfl⟩)).mono fun _ hy => eq hy,fun z => congrArg gate (eg z),?_,et⟩⟩
  intro z hz
  rw [← eg z] at hz
  exact ((scalarContinuous sg).continuousAt.eventually (lt_mem_nhds hz)).mono
    fun _ h => gateOne (le_of_lt h)

namespace Side
variable {σ δ : ℝ} {E : Handle (i+1) j → C.W.X} {e : Coordinates i} {f : Coordinates j}
  (D : Side H a b c σ δ E e f)

def weight (x : C.W.X) := 1 + D.mask x * (D.gateExt x + -1)
def correction (other : C.W.X → ℝ) (x : C.W.X) :=
  D.mask x * (σ * D.tiltExt x) + (1 + -(D.mask x)) * other x

def term (x : C.W.X) := D.mask x * (σ * D.tiltExt x)

def value (other : C.W.X → ℝ) (ε : ℝ) (x : C.W.X) :=
  b + D.weight x * (H.h x + -b) + ε * D.correction other x

theorem termSmooth : IsSmoothReal C.W.smooth D.term := fun x =>
  ScalarContDiffAt.mul (D.sm x) ((ScalarContDiffAt.const _ _ σ x).mul (D.st x))

theorem weightSmooth : IsSmoothReal C.W.smooth D.weight := fun x =>
  (ScalarContDiffAt.const _ _ 1 x).add (ScalarContDiffAt.mul (D.sm x) (ScalarContDiffAt.add (D.sg x)
    (ScalarContDiffAt.const _ _ (-1) x)))

theorem correctionSmooth {other} (ho : IsSmoothReal C.W.smooth other) :
    IsSmoothReal C.W.smooth (D.correction other) := fun x =>
  ScalarContDiffAt.add (D.termSmooth x) (((ScalarContDiffAt.const _ _ 1 x).add (ScalarContDiffAt.neg (D.sm x))).mul (ho x))

theorem valueSmooth {other} (ho : IsSmoothReal C.W.smooth other) (ε : ℝ) :
    IsSmoothReal C.W.smooth (D.value other ε) := fun x =>
  ((ScalarContDiffAt.const _ _ b x).add (ScalarContDiffAt.mul (D.weightSmooth x) (ScalarContDiffAt.add (H.morse.1 x)
    (ScalarContDiffAt.const _ _ (-b) x)))).add
      ((ScalarContDiffAt.const _ _ ε x).mul (D.correctionSmooth ho x))

theorem away {y} (hy : y ∉ sectionSupport D.mask) : D.mask y = 0 :=
  Function.notMem_support.mp (fun h => hy (subset_closure h))

theorem weight_eq {y} (hs : σ * (H.h y - b) ≤ 0) (hy : y ∉ E '' narrow (i+1) j) :
    D.weight y = 1 := by
  by_cases h : y ∈ sectionSupport D.mask
  · obtain ⟨z,rfl⟩ := D.sub _ h hs
    have hz : ¬ ‖z.2.val‖^2 ≤ 1/4 := fun m => hy ⟨z,m,rfl⟩
    rw [weight,D.gateEq,gateOne (by linarith)]
    ring
  simp [weight,D.away h]

theorem weight_bounds {y} (hs : σ * (H.h y - b) ≤ 0) :
    D.weight y ∈ Icc (0:ℝ) 1 := by
  by_cases h : y ∈ E '' narrow (i+1) j
  · obtain ⟨z,m,rfl⟩ := h
    rw [weight,D.gateEq,(D.one z m).self_of_nhds]
    rw [one_mul,add_comm (gate _),← add_assoc,add_neg_cancel,zero_add]
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  rw [D.weight_eq hs h]
  exact right_mem_Icc.mpr zero_le_one

theorem narrow_germ {other : C.W.X → ℝ} (ε : ℝ) {m s : ℝ}
    (height : ∀ w, H.h (E w) = b - σ * m * Radial.distance s δ w)
    (emb : IsEmbedding E) {z} (hz : z ∈ narrow (i+1) j) :
    ∀ᶠ w in 𝓝 z, D.value other ε (E w) =
      b + σ * tapered e f s δ m ε w.1 w.2.val := by
  filter_upwards [emb.continuous.continuousAt.eventually (D.one z hz)] with w hw
  rw [value,correction,weight,hw,D.gateEq,D.tiltEq,height]
  unfold profile tapered Radial.distance transverse
  ring

theorem narrow_regular {other : C.W.X → ℝ} {ε m s : ℝ}
    (height : ∀ w, H.h (E w) = b - σ * m * Radial.distance s δ w)
    (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (inc : Increasing f δ) (hm : 0 < m) (hε : 0 < ε) (hσ : σ ≠ 0)
    {y} (hy : y ∈ E '' narrow (i+1) j) :
    ¬ IsCritical C.W.smooth (D.value other ε) y := by
  obtain ⟨z,hz,rfl⟩ := hy
  have h : ‖z.2.val‖^2 ≤ 1/4 := hz
  exact tapered_regular test e s b inc hm hε hσ _ z (by nlinarith)
    (D.narrow_germ ε height emb hz)

theorem base_value {y} (hy : H.h y ∈ Ioo a c) (hb : b ∈ Ioo a c)
    (hs : σ * (H.h y - b) ≤ 0) :
    b + D.weight y * (H.h y + -b) ∈ Ioo a c := by
  obtain ⟨h0,h1⟩ := D.weight_bounds hs
  rcases le_total b (H.h y) with h|h
  · constructor <;> nlinarith [hb.1,hy.2]
  · constructor <;> nlinarith [hb.2,hy.1]

end Side

variable (A : Pair P Q)

abbrev Lower := Side H a b c 1 A.δ A.lower A.data.lo A.data.hi
abbrev Upper := Side H a b c (-1) A.δ A.upper A.data.hi A.data.lo

theorem sides : Nonempty (Lower A) ∧ Nonempty (Upper A) := by
  have dim := P.dim
  constructor
  · refine sideExists (by omega) A.lowerEmb.1 A.lowerEmb.2 A.data.hiChart A.data.hiRoom
      (.inl rfl) (fun z => by simpa using sub_nonpos.mpr (A.lowerMem z).2) ?_
      (band P Q) (fun _ h => A.inside (.inl h))
    intro z hz
    rw [Radial.lowerHeight]
    simp [Radial.distance,hz]
  · refine sideExists (by omega) A.upperEmb.1 A.upperEmb.2 A.data.loChart A.data.loRoom
      (.inr rfl) (fun z => by simpa using sub_nonneg.mpr (A.upperMem z).1) ?_
      (band P Q) (fun _ h => A.inside (.inr h))
    intro z hz
    rw [Radial.upperHeight]
    simp [Radial.distance,hz]

theorem common (L : Lower A) (U : Upper A) (x : C.W.X) (hx : H.h x = b) (ε : ℝ) :
    L.value U.term ε x = U.value L.term ε x := by
  have eq : L.mask x * U.mask x * (L.tiltExt x + U.tiltExt x) = 0 := by
    by_cases hl : x ∈ sectionSupport L.mask
    · by_cases hu : x ∈ sectionSupport U.mask
      · obtain ⟨z,hz⟩ := L.sub _ hl (by simp [hx])
        obtain ⟨w,hw⟩ := U.sub _ hu (by simp [hx])
        have h := Tilt.agree A 1 z w (hz.trans hw.symm)
        unfold low high at h
        have l := L.tiltEq z
        have u := U.tiltEq w
        rw [hz] at l
        rw [hw] at u
        rw [l,u,mul_eq_zero]
        right
        linarith
      simp [U.away hu]
    simp [L.away hl]
  unfold Side.value Side.correction Side.term
  rw [hx]
  linear_combination ε * eq

theorem central_lower (x : C.W.X) (hx : x ∈ slab H.h a b)
    (hc : IsCritical C.W.smooth H.h x) :
    x ∈ A.lower '' {z | z.2.val = 0} := by
  obtain ⟨z,zero,_,uniq⟩ := P.critical
  let p : Handle (q+1) k := (Crossing.disk 0,Crossing.disk 0)
  refine ⟨p,by simp [p,Crossing.disk],?_⟩
  rw [(uniq x hx).mp hc]
  change P.inner (Surgery.blockExchange _ _ _ (place A.first ((A.data.L 1).block p))) = _
  rw [A.data.left.2.2.2.1 1 p (by simp [p,Crossing.disk])]
  apply congrArg P.inner
  apply Subtype.ext
  rw [zero]
  change (raw P.size A.δ (vec p)).swap = 0
  simp [p,Subhandle.raw,vec,Crossing.disk,Quadratic.foot]

theorem central_upper (x : C.W.X) (hx : x ∈ slab H.h b c)
    (hc : IsCritical C.W.smooth H.h x) :
    x ∈ A.upper '' {z | z.2.val = 0} := by
  obtain ⟨z,zero,_,uniq⟩ := Q.critical
  let p : Handle (k+1) q := (Crossing.disk 0,Crossing.disk 0)
  refine ⟨p,by simp [p,Crossing.disk],?_⟩
  rw [(uniq x hx).mp hc]
  change Q.inner (place A.second ((A.data.R 1).block p)) = _
  rw [A.data.right.2.2.2.1 1 p (by simp [p,Crossing.disk])]
  apply congrArg Q.inner
  apply Subtype.ext
  rw [zero]
  change raw Q.size A.δ (vec p) = 0
  simp [p,Subhandle.raw,vec,Crossing.disk,Quadratic.foot]

open private JointTopology.Hessian.transport from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian

theorem perturb {u v : C.W.X → ℝ} (hu : IsSmoothReal C.W.smooth u)
    (hv : IsSmoothReal C.W.smooth v) {x : C.W.X} (hx : ¬ IsCritical C.W.smooth u x) :
    ∀ᶠ p : C.W.X × ℝ in 𝓝 (x,0), ¬IsCritical C.W.smooth (fun y => u y + p.2 * v y) p.1 := by
  obtain ⟨c,hc,hcx⟩ := C.W.smooth.smoothStructure.property.1.1 x
  obtain ⟨U,oU,mU,F,dF,eF⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (hu x)).2 c hc hcx
  obtain ⟨V,oV,mV,G,dG,eG⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (hv x)).2 c hc hcx
  have h0 : fderiv ℝ F (c x).val ≠ 0 := fun h =>
    hx ⟨c,F,⟨hc,hcx,U,oU,mU,dF,eF⟩,h⟩
  let X : C.W.X × ℝ → ModelData.Euclidean (d+1) := fun p => (c p.1).val
  have cx : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hcx)
  have ct : ContinuousAt X (x,0) := cx.comp (f := Prod.fst) (x := (x,(0:ℝ))) continuousAt_fst
  have cf := (dF.contDiffAt (oU.mem_nhds mU)).continuousAt_fderiv (by simp)
  have cg := (dG.contDiffAt (oV.mem_nhds mV)).continuousAt_fderiv (by simp)
  let D := fun p : C.W.X × ℝ => fderiv ℝ F (X p) + p.2 • fderiv ℝ G (X p)
  have cd : ContinuousAt D (x,0) :=
    (cf.comp (f := X) ct).add (continuousAt_snd.smul (cg.comp (f := X) ct))
  have nz : D (x,0) ≠ 0 := by simpa [D,X] using h0
  have ex := ((c.open_source.eventually_mem hcx).and
    ((eventually_eventually_nhds.mpr eF).and (eventually_eventually_nhds.mpr eG)))
  filter_upwards [cd.eventually_ne nz,ct.eventually (oU.eventually_mem mU),
    ct.eventually (oV.eventually_mem mV),ex.prod_nhds (Eventually.of_forall fun _ : ℝ => True.intro)]
    with p hp pu pv hx'
  obtain ⟨⟨mc,ef,eg⟩,_⟩ := hx'
  rintro ⟨c',g',crit⟩
  have ext : IsChartExtension C.W.smooth (fun y => u y + p.2 * v y) p.1 c (F + p.2 • G) :=
    ⟨hc,mc,U ∩ V,oU.inter oV,⟨pu,pv⟩,
      (dF.mono inter_subset_left).add (contDiffOn_const.smul (dG.mono inter_subset_right)),
      (ef.and eg).mono fun y h => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.1,h.2]⟩
  have df := ((dF.contDiffAt (oU.mem_nhds pu)).differentiableAt (by simp)).hasFDerivAt
  have dg := ((dG.contDiffAt (oV.mem_nhds pv)).differentiableAt (by simp)).hasFDerivAt
  exact hp ((df.add (dg.const_smul p.2)).fderiv.symm.trans
    (JointTopology.Hessian.transport ext crit).1.2)

theorem uniform {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {Y : Type*} [TopologicalSpace Y] {t : Y} {p : X → Y → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z : X × Y in 𝓝 (x,t), p z.1 z.2) :
    ∀ᶠ y in 𝓝 t, ∀ x ∈ K, p x y := by
  have inc : K ×ˢ ({t} : Set Y) ⊆ interior {z : X × Y | p z.1 z.2} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = t at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,_,o,ku,mv,sub⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior inc
  exact (o.eventually_mem (mv (mem_singleton _))).mono fun _ hy x hx =>
    interior_subset (s := {z : X × Y | p z.1 z.2}) (sub (show (x,_) ∈ U ×ˢ V from ⟨ku hx,hy⟩))

namespace Side
variable {σ δ : ℝ} {E : Handle (i+1) j → C.W.X} {e : Coordinates i} {f : Coordinates j}
  (D : Side H a b c σ δ E e f)

theorem flatOrInner (emb : IsEmbedding E) {y} (hs : σ * (H.h y - b) ≤ 0) :
    (∀ᶠ x in 𝓝 y, σ * (H.h x - b) ≤ 0 → x ∈ E '' narrow (i+1) j) ∨
    ((∀ᶠ x in 𝓝 y, D.weight x = 1) ∧
      y ∉ E '' {z | z.2.val = 0}) := by
  by_cases h : y ∈ sectionSupport D.mask
  · obtain ⟨z,rfl⟩ := D.sub _ h hs
    by_cases m : ‖z.2.val‖^2 ≤ 1/8
    · left
      have n : narrow (i+1) j ∈ 𝓝 z :=
        ((by fun_prop : Continuous (fun z : Handle (i+1) j => ‖z.2.val‖^2)).continuousAt.eventually
          (gt_mem_nhds (show ‖z.2.val‖^2 < 1/4 by linarith))).mono fun _ h => le_of_lt h
      rw [emb.isInducing.nhds_eq_comap] at n
      obtain ⟨V,hv,sub⟩ := mem_comap.mp n
      filter_upwards [hv,D.one z (show ‖z.2.val‖^2 ≤ 1/4 by linarith)] with x hx he
      intro hx'
      have supp : x ∈ sectionSupport D.mask := subset_closure
        (show D.mask x ≠ 0 by rw [he]; exact one_ne_zero)
      obtain ⟨w,rfl⟩ := D.sub _ supp hx'
      exact ⟨w,sub hx,rfl⟩
    right
    refine ⟨(D.flat z (lt_of_not_ge m)).mono fun x hx => by simp [weight,hx],?_⟩
    rintro ⟨w,hw,eq⟩
    change w.2.val = 0 at hw
    rw [emb.injective eq] at hw
    exact m (by rw [hw]; norm_num)
  right
  refine ⟨?_,?_⟩
  · filter_upwards [isClosed_closure.compl_mem_nhds h] with x hx
    simp [weight,D.away hx]
  · rintro ⟨w,hw,rfl⟩
    change w.2.val = 0 at hw
    have nw : w ∈ narrow (i+1) j := by simp [narrow,hw]
    exact zero_ne_one ((D.away h).symm.trans (D.one _ nw).self_of_nhds)

theorem good {other : C.W.X → ℝ} (ho : IsSmoothReal C.W.smooth other)
    {m s : ℝ} (height : ∀ w, H.h (E w) = b - σ * m * Radial.distance s δ w)
    (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (inc : Increasing f δ) (hm : 0 < m) (hσ : σ ≠ 0)
    (crit : ∀ x, H.h x ∈ Ioo a c → σ * (H.h x - b) ≤ 0 →
      IsCritical C.W.smooth H.h x → x ∈ E '' {z | z.2.val = 0})
    (hb : b ∈ Ioo a c) {K : Set C.W.X} (hk : IsCompact K)
    (hin : MapsTo H.h K (Ioo a c)) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x ∈ K, 0 < ε → σ * (H.h x - b) ≤ 0 →
      D.value other ε x ∈ Ioo a c ∧ ¬ IsCritical C.W.smooth (D.value other ε) x := by
  apply uniform hk
  intro x hx
  have ch := scalarContinuous H.morse.1
  by_cases hs : σ * (H.h x - b) ≤ 0
  · have cv : Continuous (fun p : C.W.X × ℝ => D.value other p.2 p.1) := by
      have cw := scalarContinuous D.weightSmooth
      have cf := scalarContinuous (D.correctionSmooth ho)
      unfold value
      fun_prop
    have mem : D.value other 0 x ∈ Ioo a c := by
      simpa only [value,zero_mul,add_zero] using D.base_value (hin hx) hb hs
    have ev := cv.continuousAt (x := (x,0)) |>.eventually (isOpen_Ioo.eventually_mem mem)
    rcases D.flatOrInner emb hs with inside|⟨flat,out⟩
    · filter_upwards [ev,continuousAt_fst.eventually inside] with p hp he
      exact fun hε h => ⟨hp,D.narrow_regular height emb test inc hm hε hσ (he h)⟩
    have nc := fun h => out (crit x (hin hx) hs h)
    filter_upwards [ev,perturb H.morse.1 (D.correctionSmooth ho) nc,
      continuousAt_fst.eventually (eventually_eventually_nhds.mpr flat)] with p hp hn hf
    refine fun _ _ => ⟨hp,?_⟩
    rintro ⟨c',g,⟨hc,hm,U,o,m,d,eg⟩,hz⟩
    refine hn ⟨c',g,⟨hc,hm,U,o,m,d,eg.trans ?_⟩,hz⟩
    filter_upwards [hf] with y hy
    rw [value,hy]; ring
  · have ct : Continuous (fun p : C.W.X × ℝ => σ * (H.h p.1 - b)) := by fun_prop
    filter_upwards [ct.continuousAt (x := (x,0)) |>.eventually
      (lt_mem_nhds (lt_of_not_ge hs))] with p hp
    exact fun _ h => False.elim (not_le_of_gt hp h)
end Side

/-- Smooth branches on the entire manifold, with a common trace on the
middle level and support control on both sides. -/
structure Branches (H : Height C) (a b c : ℝ) where
  K : Set C.W.X
  compact : IsCompact K
  inside : MapsTo H.h K (Ioo a c)
  lower : C.W.X → ℝ
  upper : C.W.X → ℝ
  smoothL : IsSmoothReal C.W.smooth lower
  smoothU : IsSmoothReal C.W.smooth upper
  sameL : EqOn lower H.h Kᶜ
  sameU : EqOn upper H.h Kᶜ
  trace : ∀ x, H.h x = b → lower x = upper x
  goodL : ∀ x ∈ K, H.h x ≤ b → lower x ∈ Ioo a c ∧ ¬ IsCritical C.W.smooth lower x
  goodU : ∀ x ∈ K, b ≤ H.h x → upper x ∈ Ioo a c ∧ ¬ IsCritical C.W.smooth upper x
  covers : ∀ x ∈ slab H.h a c, IsCritical C.W.smooth H.h x → x ∈ K

variable {A}

theorem branches (L : Lower A) (U : Upper A) (lo : Increasing A.data.lo A.δ)
    (hi : Increasing A.data.hi A.δ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), 0 < ε → ∃ B : Branches H a b c,
      B.lower = L.value U.term ε ∧ B.upper = U.value L.term ε ∧
      B.K = sectionSupport L.mask ∪ sectionSupport U.mask := by
  let K := sectionSupport L.mask ∪ sectionSupport U.mask
  have compact : IsCompact K := L.compact.union U.compact
  have inside : MapsTo H.h K (Ioo a c) := fun _ hx => hx.elim (fun h => L.inside h) (fun h => U.inside h)
  have hb : b ∈ Ioo a c := ⟨P.interval.2.1,Q.interval.2.1⟩
  have l := L.good U.termSmooth (m := (b-a)/2) (s := P.size)
    (fun w => by rw [Radial.lowerHeight,one_mul]) A.lowerEmb.1 A.lowerEmb.2 hi
    (half_pos (sub_pos.mpr hb.1)) one_ne_zero (by
      intro x hx hs
      exact central_lower A x ⟨hx.1.le,by simpa using hs⟩) hb compact inside
  have u := U.good L.termSmooth (m := (c-b)/2) (s := Q.size)
    (fun w => by rw [Radial.upperHeight]; ring) A.upperEmb.1 A.upperEmb.2 lo
    (half_pos (sub_pos.mpr hb.2)) (by norm_num) (by
      intro x hx hs
      exact central_upper A x ⟨by linarith,hx.2.le⟩) hb compact inside
  filter_upwards [l,u] with ε hl hu
  intro hε
  refine ⟨⟨K,compact,inside,_,_,L.valueSmooth U.termSmooth ε,U.valueSmooth L.termSmooth ε,
    ?_,?_,fun x h => common A L U x h ε,
    fun x hx h => hl x hx hε (by simpa using h),
    fun x hx h => hu x hx hε (by linarith),?_⟩,rfl,rfl,rfl⟩
  · intro y hy
    have el := L.away (y := y) fun h => hy (.inl h)
    have eu := U.away (y := y) fun h => hy (.inr h)
    simp [Side.value,Side.correction,Side.weight,Side.term,el,eu]
  · intro y hy
    have el := L.away (y := y) fun h => hy (.inl h)
    have eu := U.away (y := y) fun h => hy (.inr h)
    simp [Side.value,Side.correction,Side.weight,Side.term,el,eu]
  · intro x hx hc
    rcases le_total (H.h x) b with h|h
    · obtain ⟨z,hz,rfl⟩ := central_lower A _ ⟨hx.1,h⟩ hc
      change z.2.val = 0 at hz
      left
      exact subset_closure (show L.mask (A.lower z) ≠ 0 by
        rw [(L.one _ (by simp [narrow,hz])).self_of_nhds]; exact one_ne_zero)
    · obtain ⟨z,hz,rfl⟩ := central_upper A _ ⟨h,hx.2⟩ hc
      change z.2.val = 0 at hz
      right
      exact subset_closure (show U.mask (A.upper z) ≠ 0 by
        rw [(U.one _ (by simp [narrow,hz])).self_of_nhds]; exact one_ne_zero)

theorem branchesExist (ho : Once P Q) : Nonempty (Branches H a b c) := by
  obtain ⟨A,lo,hi⟩ := increasingPair ho
  obtain ⟨⟨L⟩,⟨U⟩⟩ := sides A
  obtain ⟨ε,hε,ok⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (branches L U lo hi)).exists
  exact ⟨(ok hε).choose⟩
end Patch

namespace Patch
open SmoothManifolds
open scoped ContDiff

/-- A radial cutoff with arbitrarily small logarithmic derivative. -/
structure Switch (R η : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  bounds : ∀ x, f x ∈ Icc (0:ℝ) 1
  zero : ∀ᶠ x in 𝓝 0, f x = 0
  one : ∀ x, R ≤ x → f x = 1
  slow : ∀ x, 0 ≤ x → |deriv f x| * x ≤ η

theorem switchExists {R η : ℝ} (hR : 0 < R) (hη : 0 < η) : Nonempty (Switch R η) := by
  let s := Real.smoothTransition
  have sm : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (sm.continuous_deriv (by simp)).continuousOn
  have pos : 0 < |M| + 1 := by positivity
  have bound (x : ℝ) : |deriv s x| ≤ |M| + 1 := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have hh := hM x hx
      rw [Real.norm_eq_abs] at hh
      linarith [le_abs_self M]
    have h : deriv s x = 0 := by
      rcases not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) with h|h
      · apply HasDerivAt.deriv
        exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
          ((gt_mem_nhds (lt_of_not_ge h) : ∀ᶠ t in 𝓝 x, t < 0).mono fun _ ht =>
            Real.smoothTransition.zero_of_nonpos ht.le)
      apply HasDerivAt.deriv
      exact (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds (lt_of_not_ge h) : ∀ᶠ t in 𝓝 x, 1 < t).mono fun _ ht =>
          Real.smoothTransition.one_of_one_le ht.le)
    rw [h,abs_zero]; exact pos.le
  let α := η / (|M|+1)
  have hα : 0 < α := div_pos hη pos
  let v := fun x => α * (Real.log x - Real.log R) + 1
  let f := fun x : ℝ => if 0 < x then s (v x) else 0
  have flat (x : ℝ) (hx : x ≤ 0) : ∀ᶠ y in 𝓝 x, f y = 0 := by
    filter_upwards [gt_mem_nhds (hx.trans_lt (Real.exp_pos (Real.log R - 1/α)))] with y hy
    unfold f
    split
    · next h =>
      apply Real.smoothTransition.zero_of_nonpos
      have hh := (Real.log_le_iff_le_exp h).mpr (le_of_lt hy)
      have := mul_le_mul_of_nonneg_left hh hα.le
      unfold v
      rw [mul_sub,mul_div_cancel₀ _ hα.ne'] at this
      linarith
    · rfl
  have eq (x : ℝ) (hx : 0 < x) : f =ᶠ[𝓝 x] s ∘ v :=
    (eventually_gt_nhds hx).mono fun _ h => ite_eq_left h
  refine ⟨⟨f,contDiff_iff_contDiffAt.mpr ?_,?_,flat _ le_rfl,?_,?_⟩⟩
  · intro x
    by_cases h : 0 < x
    · have dv : ContDiffAt ℝ ∞ v x :=
        (contDiffAt_const.mul ((Real.contDiffAt_log.mpr h.ne').sub contDiffAt_const)).add
          contDiffAt_const
      exact (sm.contDiffAt.comp x dv).congr_of_eventuallyEq (eq x h)
    exact contDiffAt_const.congr_of_eventuallyEq (flat x (le_of_not_gt h))
  · intro x
    unfold f
    split
    · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    · exact left_mem_Icc.mpr zero_le_one
  · intro x hx
    rw [(eq x (hR.trans_le hx)).eq_of_nhds]
    exact Real.smoothTransition.one_of_one_le
      (le_add_of_nonneg_left (mul_nonneg hα.le (sub_nonneg.mpr (Real.log_le_log hR hx))))
  · intro x hx
    rcases hx.eq_or_lt with h|h
    · rw [← h,mul_zero]; exact hη.le
    have dv : HasDerivAt v (α * x⁻¹) x :=
      (((Real.hasDerivAt_log h.ne').sub_const _).const_mul _).add_const _
    rw [(eq x h).deriv_eq,(((sm.differentiable (by simp)) (v x)).hasDerivAt.comp x dv).deriv,
      abs_mul,abs_mul,abs_of_pos hα,abs_of_pos (inv_pos.mpr h)]
    calc
      _ = |deriv s (v x)| * α := by field_simp
      _ ≤ (|M|+1) * α := mul_le_mul_of_nonneg_right (bound _) hα.le
      _ = η := mul_div_cancel₀ _ pos.ne'

open private JointTopology.Hessian.germ_unique JointTopology.Hessian.nearby
  JointTopology.Hessian.smoothAt JointTopology.Hessian.transport from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian

abbrev Atlas (C : Region.{u} d) := ModelData.ModelChart (d+1) C.W.kind C.W.X
abbrev Cov (d : ℕ) := ModelData.Euclidean (d+1) →L[ℝ] ℝ

namespace Diff

def atChart (C : Region.{u} d) (e : Atlas C) (f : C.W.X → ℝ) (x : C.W.X) : Cov d := by
  classical
  exact if h : ∃ g, IsChartExtension C.W.smooth f x e g then fderiv ℝ h.choose (e x).val else 0

variable {e : Atlas C} {f g : C.W.X → ℝ} {x : C.W.X}
variable (he : e ∈ C.W.smooth.smoothStructure.val) (hx : x ∈ e.source)

theorem compute {u} (ext : IsChartExtension C.W.smooth f x e u) :
    atChart C e f x = fderiv ℝ u (e x).val := by
  classical
  have h := (show ∃ u, IsChartExtension C.W.smooth f x e u from ⟨u,ext⟩)
  unfold atChart
  rw [dite_eq_left h]
  exact JointTopology.Hessian.germ_unique ext.2.1
    ((JointTopology.Hessian.smoothAt h.choose_spec).differentiableAt (by simp)).hasFDerivAt
    ((JointTopology.Hessian.smoothAt ext).differentiableAt (by simp)).hasFDerivAt
    (h.choose_spec.2.2.choose_spec.2.2.2.trans ext.2.2.choose_spec.2.2.2.symm)

include he hx

theorem chart (hf : IsSmoothReal C.W.smooth f) :
    ∃ u, IsChartExtension C.W.smooth f x e u := by
  obtain ⟨V,o,m,F,dF,eq⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (hf x)).2 e he hx
  exact ⟨F,he,hx,V,o,m,dF,eq⟩

theorem critical (hf : IsSmoothReal C.W.smooth f) :
    IsCritical C.W.smooth f x ↔ atChart C e f x = 0 := by
  obtain ⟨u,hu⟩ := chart he hx hf
  rw [compute hu]
  exact ⟨by rintro ⟨_,_,h⟩; exact (JointTopology.Hessian.transport hu h).1.2,
    fun h => ⟨e,u,hu,h⟩⟩

theorem continuous (hf : IsSmoothReal C.W.smooth f) :
    ContinuousAt (atChart C e f) x := by
  obtain ⟨u,hu⟩ := chart he hx hf
  have ct : ContinuousAt (fun y => (e y).val) x :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hx)
  exact (((JointTopology.Hessian.smoothAt hu).continuousAt_fderiv (by simp)).comp
    (f := fun y => (e y).val) ct).congr
    ((JointTopology.Hessian.nearby hu).mono fun _ h => (compute h).symm)

theorem const (r : ℝ) : atChart C e (fun _ => r) x = 0 := by
  have h : IsChartExtension C.W.smooth (fun _ => r) x e (fun _ => r) :=
    ⟨he,hx,univ,isOpen_univ,mem_univ _,contDiffOn_const,EventuallyEq.rfl⟩
  rw [compute h,fderiv_const_apply]

theorem add (hf : IsSmoothReal C.W.smooth f) (hg : IsSmoothReal C.W.smooth g) :
    atChart C e (fun y => f y + g y) x = atChart C e f x + atChart C e g x := by
  obtain ⟨u,hu⟩ := chart he hx hf
  obtain ⟨v,hv⟩ := chart he hx hg
  have h : IsChartExtension C.W.smooth (fun y => f y + g y) x e (u+v) := by
    obtain ⟨_,_,U,o,m,d,eu⟩ := hu
    obtain ⟨_,_,V,p,n,l,ev⟩ := hv
    exact ⟨he,hx,U ∩ V,o.inter p,⟨m,n⟩,(d.mono inter_subset_left).add
      (l.mono inter_subset_right),eu.add ev⟩
  rw [compute h,compute hu,compute hv]
  exact (((JointTopology.Hessian.smoothAt hu).differentiableAt (by simp)).hasFDerivAt.add
    ((JointTopology.Hessian.smoothAt hv).differentiableAt (by simp)).hasFDerivAt).fderiv

theorem mul (hf : IsSmoothReal C.W.smooth f) (hg : IsSmoothReal C.W.smooth g) :
    atChart C e (fun y => f y * g y) x =
      f x • atChart C e g x + g x • atChart C e f x := by
  obtain ⟨u,hu⟩ := chart he hx hf
  obtain ⟨v,hv⟩ := chart he hx hg
  have h : IsChartExtension C.W.smooth (fun y => f y * g y) x e (u*v) := by
    obtain ⟨_,_,U,o,m,d,eu⟩ := hu
    obtain ⟨_,_,V,p,n,l,ev⟩ := hv
    exact ⟨he,hx,U ∩ V,o.inter p,⟨m,n⟩,(d.mono inter_subset_left).mul
      (l.mono inter_subset_right),eu.mul ev⟩
  rw [compute h,compute hu,compute hv]
  have eq := (((JointTopology.Hessian.smoothAt hu).differentiableAt (by simp)).hasFDerivAt.mul
    ((JointTopology.Hessian.smoothAt hv).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [eq,hu.2.2.choose_spec.2.2.2.eq_of_nhds,hv.2.2.choose_spec.2.2.2.eq_of_nhds]

theorem comp (hf : IsSmoothReal C.W.smooth f) {v : ℝ → ℝ} (dv : ContDiff ℝ ∞ v) :
    atChart C e (v ∘ f) x = deriv v (f x) • atChart C e f x := by
  obtain ⟨u,hu⟩ := chart he hx hf
  have h : IsChartExtension C.W.smooth (v ∘ f) x e (v ∘ u) := by
    obtain ⟨_,_,U,o,m,d,eu⟩ := hu
    exact ⟨he,hx,U,o,m,dv.comp_contDiffOn d,eu.fun_comp v⟩
  rw [compute h,compute hu,← hu.2.2.choose_spec.2.2.2.eq_of_nhds]
  exact (((dv.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt _
    ((JointTopology.Hessian.smoothAt hu).differentiableAt (by simp)).hasFDerivAt).fderiv

end Diff

theorem smoothSub {f g : C.W.X → ℝ} (hf : IsSmoothReal C.W.smooth f)
    (hg : IsSmoothReal C.W.smooth g) : IsSmoothReal C.W.smooth (f-g) :=
  fun x => ScalarContDiffAt.add (hf x) (ScalarContDiffAt.neg (hg x))

theorem Diff.sub {e : Atlas C} {f g : C.W.X → ℝ} {x : C.W.X}
    (he : e ∈ C.W.smooth.smoothStructure.val) (hx : x ∈ e.source)
    (hf : IsSmoothReal C.W.smooth f) (hg : IsSmoothReal C.W.smooth g) :
    atChart C e (f-g) x = atChart C e f x - atChart C e g x := by
  obtain ⟨u,hu⟩ := chart he hx hf
  obtain ⟨v,hv⟩ := chart he hx hg
  have h : IsChartExtension C.W.smooth (f-g) x e (u-v) := by
    obtain ⟨_,_,U,o,m,d,eu⟩ := hu
    obtain ⟨_,_,V,p,n,l,ev⟩ := hv
    exact ⟨he,hx,U ∩ V,o.inter p,⟨m,n⟩,(d.mono inter_subset_left).sub
      (l.mono inter_subset_right),eu.sub ev⟩
  rw [compute h,compute hu,compute hv]
  exact (((JointTopology.Hessian.smoothAt hu).differentiableAt (by simp)).hasFDerivAt.sub
    ((JointTopology.Hessian.smoothAt hv).differentiableAt (by simp)).hasFDerivAt).fderiv

namespace Branches
variable (B : Branches H a b c)
open Diff

def gap := B.upper - B.lower
def offsetH (H : Height C) (b : ℝ) := H.h - fun _ => b
def scale (x : C.W.X) :=
  offsetH H b x * offsetH H b x + B.gap x * B.gap x

theorem sg : IsSmoothReal C.W.smooth B.gap := smoothSub B.smoothU B.smoothL
theorem sh : IsSmoothReal C.W.smooth (offsetH H b) :=
  smoothSub H.morse.1 (scalarContDiff_const _ _ _)
theorem ss : IsSmoothReal C.W.smooth B.scale :=
  scalarContDiff_add (scalarContDiff_mul sh sh) (scalarContDiff_mul B.sg B.sg)

theorem scale_zero {x} (hx : H.h x = b) : B.scale x = 0 := by
  simp [scale,offsetH,gap,hx,B.trace _ hx]

theorem scale_nonneg (x) : 0 ≤ B.scale x :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

def direction (e : Atlas C) (x : C.W.X) (t u v : ℝ) :=
  atChart C e B.lower x + (t + u) • atChart C e B.gap x + v • atChart C e (offsetH H b) x

def Compatible : Prop :=
  ∀ x ∈ B.K, H.h x = b → ∀ t ∈ Icc (0:ℝ) 1, ∃ e : Atlas C,
    e ∈ C.W.smooth.smoothStructure.val ∧ x ∈ e.source ∧ B.direction e x t 0 0 ≠ 0

variable {R η : ℝ} (w : Switch R η)

def blend (σ : ℝ) (x : C.W.X) := 1/2 + (σ/2) * w.f (B.scale x)
def part (σ : ℝ) (x : C.W.X) := B.lower x + B.blend w σ x * B.gap x

theorem sb (σ : ℝ) : IsSmoothReal C.W.smooth (B.blend w σ) :=
  scalarContDiff_add (scalarContDiff_const _ _ _)
    (scalarContDiff_mul (scalarContDiff_const _ _ _) (compose B.ss w.smooth))

theorem sp (σ : ℝ) : IsSmoothReal C.W.smooth (B.part w σ) :=
  scalarContDiff_add B.smoothL (scalarContDiff_mul (B.sb w σ) B.sg)

def extra (σ : ℝ) (x : C.W.X) := σ * deriv w.f (B.scale x) * B.gap x

theorem dpart (σ : ℝ) {x} {e : Atlas C}
    (he : e ∈ C.W.smooth.smoothStructure.val) (hx : x ∈ e.source) :
    atChart C e (B.part w σ) x = B.direction e x (B.blend w σ x)
      (B.extra w σ x * B.gap x) (B.extra w σ x * offsetH H b x) := by
  unfold part direction
  rw [Diff.add he hx B.smoothL (scalarContDiff_mul (B.sb w σ) B.sg),
    Diff.mul he hx (B.sb w σ) B.sg]
  have d : atChart C e (B.blend w σ) x =
      (σ/2) • deriv w.f (B.scale x) • atChart C e B.scale x := by
    change atChart C e (fun y => 1/2 + (σ/2) * (w.f ∘ B.scale) y) x = _
    rw [Diff.add he hx (scalarContDiff_const _ _ _) (scalarContDiff_mul
      (scalarContDiff_const _ _ _) (compose B.ss w.smooth)),Diff.const he hx,zero_add,
      Diff.mul he hx (scalarContDiff_const _ _ _) (compose B.ss w.smooth),Diff.const he hx,
      smul_zero,add_zero,Diff.comp he hx B.ss w.smooth]
  rw [d]
  conv_lhs =>
    arg 2; arg 2; arg 2; arg 2; arg 2
    unfold scale
    rw [Diff.add he hx (scalarContDiff_mul sh sh) (scalarContDiff_mul B.sg B.sg),
      Diff.mul he hx sh sh,Diff.mul he hx B.sg B.sg]
  unfold extra
  module

theorem error (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x) :
    |B.extra w σ x * B.gap x| ≤ η ∧ |B.extra w σ x * offsetH H b x| ≤ η := by
  have hσ : |σ| = 1 := by rcases hs with rfl|rfl <;> norm_num
  have h (z : ℝ) (hz : |B.gap x| * |z| ≤ B.scale x) : |B.extra w σ x * z| ≤ η := by
    rw [extra,abs_mul,abs_mul,abs_mul,hσ,one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans (w.slow _ (B.scale_nonneg x))
  constructor
  · apply h
    rw [← sq, sq_abs,scale]
    nlinarith [sq_nonneg (offsetH H b x)]
  · apply h
    unfold scale
    nlinarith [sq_abs (B.gap x),sq_abs (offsetH H b x),sq_nonneg (|B.gap x| - |offsetH H b x|),
      sq_nonneg (offsetH H b x),sq_nonneg (B.gap x)]

def Ready (x : C.W.X) (t u v : ℝ) : Prop :=
  B.lower x ∈ Ioo a c ∧ B.upper x ∈ Ioo a c ∧
    ∃ e : Atlas C, e ∈ C.W.smooth.smoothStructure.val ∧ x ∈ e.source ∧
      B.direction e x t u v ≠ 0

theorem margin (hc : B.Compatible) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B.K, B.scale x ≤ r →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ u v, |u| ≤ r → |v| ≤ r → B.Ready x t u v := by
  let I := Icc (-1:ℝ) 1
  let K := B.K ×ˢ (Icc (0:ℝ) 1 ×ˢ (I ×ˢ I))
  have hk : IsCompact K :=
    B.compact.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let p := fun (z : C.W.X × ℝ × ℝ × ℝ) (r : ℝ) =>
    B.scale z.1 ≤ r → B.Ready z.1 z.2.1 (r*z.2.2.1) (r*z.2.2.2)
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ K, p z r := by
    apply uniform hk
    rintro ⟨x,t,u,v⟩ ⟨hx,ht,hu,hv⟩
    let X := (C.W.X × ℝ × ℝ × ℝ) × ℝ
    let z : X := ((x,t,u,v),0)
    have cp : ContinuousAt (fun y : X => y.1.1) z := by fun_prop
    by_cases h : H.h x = b
    · obtain ⟨e,he,xe,ne⟩ := hc x hx h t ht
      have hl := (B.goodL x hx h.le).1
      have hr := (B.goodU x hx h.ge).1
      let D := fun y : X => B.direction e y.1.1 y.1.2.1 (y.2*y.1.2.2.1) (y.2*y.1.2.2.2)
      have cd : ContinuousAt D z := by
        have cl := (Diff.continuous he xe B.smoothL).comp (f := fun y : X => y.1.1) cp
        have cg := (Diff.continuous he xe B.sg).comp (f := fun y : X => y.1.1) cp
        have ch := (Diff.continuous he xe (sh (H := H) (b := b))).comp
          (f := fun y : X => y.1.1) cp
        exact (cl.add ((by fun_prop : ContinuousAt
          (fun y : X => y.1.2.1 + y.2*y.1.2.2.1) z).smul cg)).add
          ((by fun_prop : ContinuousAt (fun y : X => y.2*y.1.2.2.2) z).smul ch)
      have nz : D z ≠ 0 := by simpa [D,z] using ne
      filter_upwards [cd.eventually_ne nz,cp.eventually (e.open_source.eventually_mem xe),
        cp.eventually ((scalarContinuous B.smoothL).continuousAt.eventually (isOpen_Ioo.eventually_mem hl)),
        cp.eventually ((scalarContinuous B.smoothU).continuousAt.eventually (isOpen_Ioo.eventually_mem hr))]
        with y hn hy l r
      exact fun _ => ⟨l,r,e,he,hy,hn⟩
    · have pos : 0 < B.scale x :=
        add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr h)) (mul_self_nonneg _)
      have cs := (scalarContinuous B.ss).continuousAt.comp (f := fun y : X => y.1.1) cp
      have ev : ∀ᶠ y : X in 𝓝 z, y.2 < B.scale y.1.1 :=
        continuousAt_snd.eventually_lt cs pos
      exact ev.mono fun y hy h => False.elim (hy.not_ge h)
  obtain ⟨r,hr,ok⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually ev).exists
  refine ⟨r,hr,fun x hx h t ht u v hu hv => ?_⟩
  have div (y : ℝ) (hy : |y| ≤ r) : y/r ∈ I := by
    obtain ⟨l,m⟩ := abs_le.mp hy
    exact ⟨(le_div_iff₀ hr).mpr (by linarith),(div_le_iff₀ hr).mpr (by linarith)⟩
  have hh : B.Ready x t (r*(u/r)) (r*(v/r)) := ok (x,t,u/r,v/r) ⟨hx,ht,div u hu,div v hv⟩ h
  rwa [mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne'] at hh

def glue (x : C.W.X) :=
  if H.h x ≤ b then B.part w (-1) x else B.part w 1 x

theorem localPart (x) : ∃ σ : ℝ, (σ = -1 ∧ H.h x ≤ b ∨ σ = 1 ∧ b ≤ H.h x) ∧
    B.glue w =ᶠ[𝓝 x] B.part w σ := by
  have ch := scalarContinuous H.morse.1
  rcases lt_trichotomy (H.h x) b with h|h|h
  · refine ⟨-1,.inl ⟨rfl,h.le⟩,?_⟩
    filter_upwards [ch.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_left (le_of_lt hy)
  · refine ⟨-1,.inl ⟨rfl,h.le⟩,?_⟩
    have ct : Tendsto B.scale (𝓝 x) (𝓝 0) := by
      rw [← B.scale_zero h]
      exact (scalarContinuous B.ss).continuousAt
    filter_upwards [ct.eventually w.zero] with y hy
    simp [glue,part,blend,hy]
  · refine ⟨1,.inr ⟨rfl,h.le⟩,?_⟩
    filter_upwards [ch.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact ite_eq_right (not_le_of_gt hy)

theorem smoothGlue : IsSmoothReal C.W.smooth (B.glue w) := by
  intro x
  obtain ⟨σ,_,eq⟩ := B.localPart w x
  exact ScalarContDiffAt.congr (B.sp w σ x) eq.symm

theorem same : EqOn (B.glue w) H.h B.Kᶜ := by
  intro x hx
  simp [glue,part,gap,B.sameL hx,B.sameU hx]

theorem congrRegular {x : C.W.X} {f g : C.W.X → ℝ} (eq : f =ᶠ[𝓝 x] g)
    (h : ¬IsCritical C.W.smooth g x) : ¬IsCritical C.W.smooth f x := by
  rintro ⟨c,u,⟨hc,hx,U,o,m,d,eg⟩,hz⟩
  exact h ⟨c,u,⟨hc,hx,U,o,m,d,eg.trans eq⟩,hz⟩

theorem change (hc : B.Compatible) : ∃ D : Change H a c, D.support = B.K := by
  obtain ⟨r,hr,margin⟩ := B.margin hc
  obtain ⟨w⟩ := switchExists hr hr
  have good (x) (hx : x ∈ B.K) :
      B.glue w x ∈ Ioo a c ∧ ¬ IsCritical C.W.smooth (B.glue w) x := by
    obtain ⟨σ,hs,eq⟩ := B.localPart w x
    by_cases h : B.scale x ≤ r
    · have sg : σ = -1 ∨ σ = 1 := hs.imp And.left And.left
      have ht : B.blend w σ x ∈ Icc (0:ℝ) 1 := by
        obtain ⟨l,u⟩ := w.bounds (B.scale x)
        unfold blend
        rcases sg with rfl|rfl <;> constructor <;> linarith
      obtain ⟨u,v⟩ := B.error w σ sg x
      obtain ⟨hl,hu,e,he,xe,d⟩ := margin _ hx h _ ht _ _ u v
      constructor
      · rw [eq.eq_of_nhds,part,gap,Pi.sub_apply]
        have hc := convex_Ioo a c hl hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)
        simp only [smul_eq_mul] at hc
        convert hc using 1
        ring
      · apply congrRegular eq
        rwa [Diff.critical he xe (B.sp w σ),B.dpart w σ he xe]
    · have ev := (scalarContinuous B.ss).continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))
      rcases hs with ⟨rfl,hs⟩|⟨rfl,hs⟩
      · have eg : B.glue w =ᶠ[𝓝 x] B.lower := eq.trans (ev.mono fun y hy => by
          rw [part,blend,w.one _ (le_of_lt hy)]; ring)
        exact ⟨eg.eq_of_nhds.symm ▸ (B.goodL x hx hs).1,congrRegular eg (B.goodL x hx hs).2⟩
      · have eg : B.glue w =ᶠ[𝓝 x] B.upper := eq.trans (ev.mono fun y hy => by
          rw [part,blend,w.one _ (le_of_lt hy),gap,Pi.sub_apply]; ring)
        exact ⟨eg.eq_of_nhds.symm ▸ (B.goodU x hx hs).1,congrRegular eg (B.goodU x hx hs).2⟩
  exact ⟨⟨B.K,B.compact,B.inside,B.glue w,B.smoothGlue w,B.same w,fun x hx => (good x hx).1,
    fun x hx => (good x hx).2⟩,rfl⟩

theorem cancel (hc : B.Compatible) :
    ∃ (g : C.W.X → ℝ) (S : Set C.W.X),
      IsCompact S ∧ MapsTo H.h S (Ioo a c) ∧ MapsTo g S (Ioo a c) ∧
      EqOn g H.h Sᶜ ∧ IsSmoothReal C.W.smooth g ∧ regular C g a c := by
  obtain ⟨D,eq⟩ := B.change hc
  refine ⟨D.g,D.support,D.compact,D.inside,D.values,D.same,D.smooth,?_⟩
  intro x hx crit
  rw [D.sameSlab] at hx
  obtain ⟨h,old⟩ := D.oldCritical crit
  exact h (eq.symm ▸ B.covers x hx old)

end Branches

open Diff
theorem normal {e : Atlas C} {x} (he : e ∈ C.W.smooth.smoothStructure.val)
    (hx : x ∈ e.source) (hi : x ∉ boundary C.W.smooth)
    (h : H.h x = b) (reg : ¬IsCritical C.W.smooth H.h x)
    {f : C.W.X → ℝ} (hf : IsSmoothReal C.W.smooth f)
    (trace : ∀ y, H.h y = b → f y = 0) :
    ∃ t : ℝ, atChart C e f x = t • atChart C e H.h x := by
  obtain ⟨u,hu⟩ := Diff.chart he hx H.morse.1
  obtain ⟨v,hv⟩ := Diff.chart he hx hf
  have hm : ModelData.modelSet (d+1) C.W.kind ∈ 𝓝 (e x).val := by
    apply mem_interior_iff_mem_nhds.mp
    by_contra hn
    exact hi ⟨e,he,hx,(SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn⟩
  have ct : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have eu := hu.2.2.choose_spec.2.2.2
  have ev := hv.2.2.choose_spec.2.2.2
  have ht : ∀ᶠ z in 𝓝 (e x).val, u z = b → v z = 0 := by
    rw [← nhdsWithin_eq_nhds.mpr hm,← map_nhds_subtype_val]
    change ∀ᶠ z in 𝓝 (e x), u z.val = b → v z.val = 0
    filter_upwards [e.open_target.eventually_mem (e.map_source hx),
      ct.eventually eu,ct.eventually ev] with z hz lu lv
    change u (e (e.symm z)).val = H.h (e.symm z) at lu
    change v (e (e.symm z)).val = f (e.symm z) at lv
    rw [e.right_inv hz] at lu lv
    exact fun m => lv.trans (trace _ (lu.symm.trans m))
  have ext : IsLocalExtrOn v {z | u z = u (e x).val} (e x).val := by
    left
    have base : u (e x).val = b := eu.eq_of_nhds.trans h
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz ez
    exact le_of_eq ((ht.self_of_nhds base).trans (hz (Eq.trans ez base)).symm)
  obtain ⟨a,c,pair,eq⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d
    ((JointTopology.Hessian.smoothAt hu).hasStrictFDerivAt (by simp))
    ((JointTopology.Hessian.smoothAt hv).hasStrictFDerivAt (by simp))
  have nz : c ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at eq
    have ha : a ≠ 0 := fun e => pair (Prod.ext e rfl)
    exact reg ⟨e,u,hu,(smul_eq_zero.mp eq).resolve_left ha⟩
  refine ⟨-a/c,?_⟩
  have eq' := congrArg (fun w : Cov d => c⁻¹ • w) eq
  simp only [smul_add,inv_smul_smul₀ nz,smul_zero] at eq'
  rw [compute hu,compute hv]
  calc
    _ = -(c⁻¹ • a • fderiv ℝ u (e x).val) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq')
    _ = _ := by rw [div_eq_inv_mul]; module

open Tilt
open scoped RealInnerProductSpace
variable {i j : ℕ}

/-- Restrict stationarity to a smooth path in the closed handle. -/
theorem stationary {E : Handle i j → C.W.X}
    (test : ∀ z, matchesAt (handlePlots i j) (charts C.W.smooth) E z)
    {g : C.W.X → ℝ} {z} (h : IsCritical C.W.smooth g (E z))
    (p : unitInterval → Handle i j) (p0 : p 0 = z)
    (v : ℝ → Plane i j) (sv : ContDiff ℝ ∞ v) (ep : ∀ r, vec (p r) = v r.val)
    {f : ℝ → ℝ} {d' : ℝ} (df : HasDerivAt f d' 0)
    (ef : ∀ᶠ r in 𝓝 (0:unitInterval), g (E (p r)) = f r.val) : d' = 0 := by
  obtain ⟨b',G,⟨hb,hx,U,ho,hu,hg,eg⟩,zero⟩ := h
  let L : ℝ → ModelData.Euclidean 1 := fun r _ => r
  let S := {y : ModelData.Euclidean 1 | y 0 ∈ Icc (0:ℝ) 1}
  let ι : unitInterval → S := fun r => ⟨L r.val,r.property⟩
  let q := fun y : S => p ⟨y.val 0,y.property⟩
  have pl : Surgery.CrossingProof.Germ (ι 0) (vec ∘ q) := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun y => v (y 0),
      (sv.comp (contDiff_apply ℝ _ (0 : Fin 1))).contDiffOn,?_⟩
    exact Eventually.of_forall fun y => (ep ⟨y.val 0,y.property⟩).symm
  have q0 : q (ι 0) = z := p0
  have pe := (test z 1 S q (ι 0) q0).mp pl
  obtain ⟨V,oV,mV,F,hF,eF⟩ := pe.2 b' hb (by simpa [q0] using hx)
  have base : (F ∘ L) 0 = (b' (E z)).val := by
    have h : F (L 0) = (b' (E (q (ι 0)))).val := eF.eq_of_nhds
    rwa [q0] at h
  have dg := (hg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  rw [← base] at dg zero
  have dL : DifferentiableAt ℝ L 0 := by unfold L; fun_prop
  have dF := ((hF.contDiffAt (oV.mem_nhds mV)).differentiableAt (by simp)).comp 0 dL
  have der := dg.hasFDerivAt.comp_hasDerivAt _ dF.hasDerivAt
  rw [zero,zero_apply] at der
  have ci : ContinuousAt ι 0 := IsInducing.subtypeVal.continuousAt_iff.mpr
    ((show ContinuousAt L (0 : unitInterval).val from dL.continuousAt).comp continuousAt_subtype_val)
  have ct : Tendsto (E ∘ q) (𝓝 (ι 0)) (𝓝 (E z)) := by
    simpa only [Function.comp_apply,q0] using pe.1.tendsto
  have line : ∀ᶠ r in 𝓝 (0 : unitInterval), (G ∘ F ∘ L) r.val = f r.val := by
    filter_upwards [ci.eventually eF,ci.eventually (ct.eventually eg),ef] with r hr hs heq
    exact (congrArg G hr).trans (hs.trans heq)
  have ee : G ∘ F ∘ L =ᶠ[𝓝[unitInterval] (0 : unitInterval).val] f := by
    rw [← map_nhds_subtype_val (0 : unitInterval)]
    exact line
  have ud := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) _ (left_mem_Icc.mpr zero_le_one)
  exact ud.eq_deriv _ df.hasDerivWithinAt
    (der.hasDerivWithinAt.congr_of_eventuallyEq ee.symm line.self_of_nhds.symm)

namespace Side
variable {σ δ : ℝ} {E : Handle (i+1) j → C.W.X} {e : Coordinates i} {f : Coordinates j}
  (D : Side H a b c σ δ E e f)
  {other : C.W.X → ℝ} {ε m s t : ℝ}

theorem transZero (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (inc : Increasing f δ) (hε : 0 < ε) (hσ : σ ≠ 0)
    {z} (hz : z ∈ narrow (i+1) j) (wallTime : ∀ w, ‖w.1.val‖ = 1 → H.h (E w) = b)
    (hw : ‖z.1.val‖ = 1)
    (crit : IsCritical C.W.smooth (fun x => D.value other ε x - t * H.h x) (E z)) :
    z.2.val = 0 := by
  by_contra ne
  let p : unitInterval → Handle (i+1) j := fun r =>
    (z.1,⟨(1-r.val) • z.2.val,by
      rw [norm_smul_of_nonneg (sub_nonneg.mpr r.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ r.property.1)).trans z.2.property⟩)
  have p0 : p 0 = z := Prod.ext rfl (Subtype.ext (by simp [p]))
  have cp : Continuous p := by unfold p; fun_prop
  let F := fun y : V j => transverse f (δ • y)
  have pos : 0 < fderiv ℝ F z.2.val z.2.val := inc z.2 ne
  have diff : DifferentiableAt ℝ F z.2.val := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h,zero_apply] at pos
    exact lt_irrefl _ pos
  have dr := ((hasDerivAt_id' (0:ℝ)).const_sub 1).smul_const z.2.val
  have df := (show DifferentiableAt ℝ F ((1-(0:ℝ)) • z.2.val) by simpa).hasFDerivAt.comp_hasDerivAt 0 dr
  have dg := (((((df.const_sub (loss e z.1.val)).const_mul σ).const_mul ε).const_add b).sub_const (t*b))
  have nz := stationary test crit p p0 (fun r => (z.1.val,(1-r) • z.2.val))
    (by fun_prop) (fun _ => rfl) dg (by
      have ev := (emb.continuous.comp cp).continuousAt (x := 0)
      apply (ev.eventually (by rw [Function.comp_apply,p0]; exact D.one _ hz :
        ∀ᶠ y in 𝓝 ((E ∘ p) 0), D.mask y = 1)).mono
      intro r hr
      change D.mask (E (p r)) = 1 at hr
      simp only [value,correction,hr,D.tiltEq]
      rw [wallTime (p r) hw]
      simp [profile,p,F,transverse])
  simp only [sub_zero,one_smul,neg_smul,map_neg,neg_neg] at nz
  exact (mul_ne_zero hε.ne' (mul_ne_zero hσ pos.ne')) nz

theorem axialSign (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (height : ∀ w, H.h (E w) = b - σ * m * Radial.distance s δ w)
    (hm : 0 < m) (hε : 0 < ε) (hσ : σ ≠ 0)
    {z} (hz : z.2.val = 0) (hw : ‖z.1.val‖ = 1)
    (crit : IsCritical C.W.smooth (fun x => D.value other ε x - t * H.h x) (E z)) :
    (t < 0 ↔ z.1.val = pole e) := by
  let v := z.1.val
  let u := pole e
  have eq (w : V (i+1)) (nw : ‖w‖ ≤ 1) :
      ε * (⟪u,w⟫ - ⟪u,v⟫) + t * m * 2 * (⟪v,w⟫ - 1) = 0 := by
    let a := fun r : ℝ => (1-r) • v + r • w
    have av (r : unitInterval) : ‖a r.val‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg (sub_nonneg.mpr r.property.2),
        norm_smul_of_nonneg r.property.1,show ‖v‖ = 1 from hw]
      nlinarith [r.property.1]
    let p : unitInterval → Handle (i+1) j := fun r => (⟨a r.val,av r⟩,z.2)
    have p0 : p 0 = z := Prod.ext (Subtype.ext (by simp [p,a,v])) rfl
    have cp : Continuous p := by unfold p a; fun_prop
    have da : HasDerivAt a (w-v) 0 := by
      have dr := hasDerivAt_id' (0:ℝ)
      simpa [a,sub_eq_neg_add,Pi.add_def] using (((dr.const_sub 1).smul_const v).add (dr.smul_const w))
    have d1 := (((hasDerivAt_const (0:ℝ) u).inner ℝ da).const_sub 1)
    have d2 := ((da.norm_sq.const_sub 1).const_mul (σ*m)).const_sub b
    have df := (((d1.const_mul ε).const_mul σ).const_add b).sub (d2.const_mul t)
    have h := stationary test crit p p0 (fun r => (a r,z.2.val)) (by unfold a; fun_prop)
      (fun _ => rfl) df (by
      have nt : z ∈ narrow (i+1) j := by simp [narrow,hz]
      have ev := D.narrow_germ (other := other) ε height emb nt
      have ct : Tendsto p (𝓝 0) (𝓝 z) := by simpa [p0] using cp.continuousAt (x := 0) |>.tendsto
      filter_upwards [ct.eventually ev] with r hr
      rw [hr,height,tapered_zero _ _ _ _ _ _ (p r) (by simp [p,hz])]
      simp [profile,p,hz,Radial.distance,Radial.weight,loss,u,pole,
        (f.symm 0).property])
    rw [show a 0 = v by simp [a]] at h
    simp only [inner_zero_left,add_zero,inner_sub_right,real_inner_self_eq_norm_sq,
      show ‖v‖ = 1 from hw,one_pow] at h
    apply (mul_eq_zero.mp (show σ * (ε * (⟪u,w⟫ - ⟪u,v⟫) +
      t * m * 2 * (⟪v,w⟫ - 1)) = 0 by linear_combination -h)).resolve_left hσ
  have nu : ‖u‖ = 1 := unit e
  have hu := eq u nu.le
  have h0 := eq 0 (by simp)
  rw [real_inner_self_eq_norm_sq,nu,real_inner_comm u v] at hu
  simp only [inner_zero_right] at h0
  constructor
  · intro ht
    by_contra ne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have lt : ⟪u,v⟫ < 1 := by
      have hh := norm_sub_sq_real v u
      rw [real_inner_comm u v,nu,show ‖v‖ = 1 from hw] at hh
      nlinarith [show 0 < ‖v-u‖ by exact hp]
    have : 0 < (ε - t*m*2) * (1 - ⟪u,v⟫) :=
      mul_pos (by nlinarith [mul_neg_of_neg_of_pos ht hm]) (by linarith)
    nlinarith
  · intro hp
    have ev : v = u := hp
    rw [ev,real_inner_self_eq_norm_sq,nu] at h0
    by_contra! h
    nlinarith [mul_nonneg h hm.le]

def center (E : Handle (i+1) j → C.W.X) (e : Coordinates i) :=
  E (⟨pole e,(unit e).le⟩,Crossing.disk 0)

theorem signRule (ho : IsSmoothReal C.W.smooth other)
    (emb : IsEmbedding E)
    (test : ∀ z, matchesAt (handlePlots (i+1) j) (charts C.W.smooth) E z)
    (height : ∀ w, H.h (E w) = b - σ * m * Radial.distance s δ w)
    (inc : Increasing f δ) (hm : 0 < m) (hσ : σ ≠ 0)
    {K : Set C.W.X} (hk : IsCompact K)
    (reg : ∀ x, H.h x = b → ¬IsCritical C.W.smooth H.h x) :
    ∀ᶠ ε in 𝓝 (0:ℝ), 0 < ε → ∀ x ∈ K, H.h x = b →
      ∀ c : Atlas C, c ∈ C.W.smooth.smoothStructure.val → x ∈ c.source →
      ∀ t : ℝ, atChart C c (D.value other ε) x = t • atChart C c H.h x →
        (t < 0 ↔ x = center E e) := by
  have hc := D.correctionSmooth ho
  have compact := hk.inter_right
    (isClosed_eq (scalarContinuous H.morse.1) (continuous_const (y := b)))
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ K ∩ {x | H.h x = b},
      ¬IsCritical C.W.smooth (fun y => H.h y + r * D.correction other y) x :=
    uniform compact (fun x hx => perturb H.morse.1 hc (reg x hx.2))
  obtain ⟨ρ,hρ,sub⟩ := Metric.nhds_basis_ball.mem_iff.mp ev
  filter_upwards [gt_mem_nhds hρ] with ε hερ
  intro hε x hx hb c' he hx' t eq
  by_cases n : x ∈ E '' narrow (i+1) j
  · obtain ⟨z,hz,rfl⟩ := n
    have wallTime (w) (hw : ‖w.1.val‖ = 1) : H.h (E w) = b := by
      rw [height]; simp [Radial.distance,hw]
    have hw : ‖z.1.val‖ = 1 := by
      rw [height,Radial.distance] at hb
      have hz' := mul_eq_zero.mp (sub_eq_self.mp hb)
      have zz := (mul_eq_zero.mp (hz'.resolve_left (mul_ne_zero hσ hm.ne'))).resolve_left
        (Radial.weight_pos _ _ _).ne'
      nlinarith [norm_nonneg z.1.val]
    have crit : IsCritical C.W.smooth (fun x => D.value other ε x - t * H.h x) (E z) := by
      have st : IsSmoothReal C.W.smooth (fun x => t * H.h x) :=
        scalarContDiff_mul (scalarContDiff_const _ _ t) H.morse.1
      apply (Diff.critical he hx' (smoothSub (D.valueSmooth ho ε) st)).mpr
      rw [Diff.sub he hx' (D.valueSmooth ho ε) st,
        Diff.mul he hx' (scalarContDiff_const _ _ t) H.morse.1,Diff.const he hx',eq]
      simp
    have zero := D.transZero emb test inc hε hσ hz wallTime hw crit
    rw [D.axialSign emb test height hm hε hσ zero hw crit]
    exact ⟨fun h => congrArg E (Prod.ext (Subtype.ext h)
      (Subtype.ext (zero.trans disk_zero.symm))),fun h =>
        congrArg (fun w => w.1.val) (emb.injective h)⟩
  have wn := D.weight_eq (show σ * (H.h x - b) ≤ 0 by simp [hb]) n
  have away : x ≠ center E e := by
    rintro rfl
    exact n ⟨_,by simp [narrow,Crossing.disk],rfl⟩
  refine iff_of_false ?_ away
  intro neg
  have st : IsSmoothReal C.W.smooth (fun y => H.h y + -b) :=
    scalarContDiff_add H.morse.1 (scalarContDiff_const _ _ _)
  unfold value at eq
  rw [Diff.add he hx' (scalarContDiff_add (scalarContDiff_const _ _ b)
      (scalarContDiff_mul D.weightSmooth st)) (scalarContDiff_mul (scalarContDiff_const _ _ ε) hc),
    Diff.add he hx' (scalarContDiff_const _ _ b) (scalarContDiff_mul D.weightSmooth st),
    Diff.mul he hx' D.weightSmooth st,Diff.add he hx' H.morse.1 (scalarContDiff_const _ _ (-b)),
    Diff.mul he hx' (scalarContDiff_const _ _ ε) hc,Diff.const he hx',Diff.const he hx',
    Diff.const he hx',wn,hb] at eq
  simp only [add_neg_cancel,zero_smul,smul_zero,one_smul,zero_add,add_zero] at eq
  have pos : 0 < 1-t := by linarith
  have hr : ε/(1-t) ∈ Metric.ball (0:ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (div_pos hε pos)]
    exact (div_le_self hε.le (by linarith : 1 ≤ 1-t)).trans_lt hερ
  apply sub hr x ⟨hx,hb⟩
  apply (Diff.critical he hx' (scalarContDiff_add H.morse.1
    (scalarContDiff_mul (scalarContDiff_const _ _ (ε/(1-t))) hc))).mpr
  rw [Diff.add he hx' H.morse.1 (scalarContDiff_mul (scalarContDiff_const _ _ _) hc),
    Diff.mul he hx' (scalarContDiff_const _ _ _) hc,Diff.const he hx',smul_zero,add_zero]
  apply (smul_right_injective (Cov d) pos.ne')
  dsimp only
  rw [smul_zero,smul_add,smul_smul,mul_div_cancel₀ _ pos.ne']
  linear_combination (norm := module) eq

end Side

theorem Branches.compatible (B : Branches H a b c)
    (reg : ∀ x, H.h x = b → ¬IsCritical C.W.smooth H.h x)
    (hi : ∀ x, H.h x = b → x ∉ boundary C.W.smooth)
    (signs : ∀ x ∈ B.K, H.h x = b → ∀ e : Atlas C,
      e ∈ C.W.smooth.smoothStructure.val → x ∈ e.source → ∀ u v : ℝ,
      atChart C e B.lower x = u • atChart C e H.h x →
      atChart C e B.upper x = v • atChart C e H.h x → (u < 0 ↔ v < 0)) :
    B.Compatible := by
  intro x hx hb t ht
  obtain ⟨e,he,xe⟩ := C.W.smooth.smoothStructure.property.1.1 x
  refine ⟨e,he,xe,?_⟩
  obtain ⟨r,dr⟩ := normal he xe (hi x hb) hb (reg x hb) B.sg
    (fun y hy => sub_eq_zero.mpr (B.trace y hy).symm)
  intro h
  rw [Branches.direction,add_zero,zero_smul,add_zero,dr] at h
  have l : atChart C e B.lower x = (-(t*r)) • atChart C e H.h x := by
    rw [eq_neg_of_add_eq_zero_left h]
    module
  have u : atChart C e B.upper x = ((1-t)*r) • atChart C e H.h x := by
    rw [Branches.gap,Diff.sub he xe B.smoothU B.smoothL,l] at dr
    rw [sub_eq_iff_eq_add.mp dr]
    module
  have sn := signs x hx hb e he xe _ _ l u
  have nl := (Diff.critical he xe B.smoothL).not.mp (B.goodL x hx hb.le).2
  have nu := (Diff.critical he xe B.smoothU).not.mp (B.goodU x hx hb.ge).2
  have left : -(t*r) ≠ 0 := fun h => nl (by rw [l,h,zero_smul])
  have right : (1-t)*r ≠ 0 := fun h => nu (by rw [u,h,zero_smul])
  rcases le_total 0 r with hr|hr
  · exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr ht.2) hr))
      (sn.mp (lt_of_le_of_ne (neg_nonpos.mpr (mul_nonneg ht.1 hr)) left))
  · exact (not_lt_of_ge (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hr)))
      (sn.mpr (lt_of_le_of_ne (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hr) right))

theorem compatibleExists (ho : Once P Q) : ∃ B : Branches H a b c, B.Compatible := by
  obtain ⟨A,lo,hi⟩ := increasingPair ho
  obtain ⟨⟨L⟩,⟨U⟩⟩ := sides A
  have reg : ∀ x, H.h x = b → ¬IsCritical C.W.smooth H.h x := by
    intro x hx hc
    have ht := criticalTime P x (show H.h x ∈ Icc a b by rw [hx]; exact right_mem_Icc.mpr P.interval.2.1.le) hc
    linarith [P.interval.2.1]
  have interior : ∀ x, H.h x = b → x ∉ boundary C.W.smooth := by
    intro x hx hy
    rw [← C.ends,← H.bottom,← H.top] at hy
    have a0 := P.interval.1
    have c1 := Q.interval.2.2
    rcases hy with h|h
    · change H.h x = 0 at h
      linarith [P.interval.2.1]
    · change H.h x = 1 at h
      linarith [Q.interval.2.1]
  have K := L.compact.union U.compact
  have l := L.signRule U.termSmooth A.lowerEmb.1 A.lowerEmb.2
    (m := (b-a)/2) (s := P.size) (fun w => by rw [Radial.lowerHeight,one_mul])
    hi (half_pos (sub_pos.mpr P.interval.2.1)) one_ne_zero K reg
  have u := U.signRule L.termSmooth A.upperEmb.1 A.upperEmb.2
    (m := (c-b)/2) (s := Q.size) (fun w => by rw [Radial.upperHeight]; ring)
    lo (half_pos (sub_pos.mpr Q.interval.2.1)) (by norm_num) K reg
  have mid : Side.center A.lower A.data.lo = Side.center A.upper A.data.hi := by
    refine (A.meet _ _).mpr ⟨Crossing.disk 0,Crossing.disk 0,?_,?_⟩ <;>
      simp [wall,Crossing.disk,pole]
  obtain ⟨ε,hε,hb,hl,hu⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((branches L U lo hi).and (l.and u))).exists
  obtain ⟨B,bl,bu,bk⟩ := hb hε
  refine ⟨B,B.compatible reg interior ?_⟩
  intro x hx h e he xe s t dl du
  rw [bk] at hx
  rw [bl] at dl
  rw [bu] at du
  rw [hl hε x hx h e he xe s dl,hu hε x hx h e he xe t du,mid]

end Patch
end Pair
end Cancellation

/-- Cancel the scalar critical pair on a compact subset of the open slab.
No index lower bound is needed for either piece. -/
theorem cancelScalar :
    ∀ {d k q : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
      (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q),
      Once P Q → ∃ (g : C.W.X → ℝ) (S : Set C.W.X),
        IsCompact S ∧ MapsTo H.h S (Ioo a c) ∧ MapsTo g S (Ioo a c) ∧
        EqOn g H.h Sᶜ ∧ IsSmoothReal C.W.smooth g ∧ regular C g a c := by
  intro d k q C H a b c P Q ho
  obtain ⟨B,hB⟩ := Cancellation.Pair.Patch.compatibleExists ho
  exact B.cancel hB

end IndexGeometry.TOP08.SideMorse
