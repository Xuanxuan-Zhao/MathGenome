import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandPaste
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandTile

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandPaste
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandSeams
noncomputable section
namespace JointTopology.Bands.DiskBand
open SmoothManifolds hiding Sphere Euclidean
open HandleData Cap Cap.Polar ModelData Set Filter Topology
open scoped ContDiff
universe u

open Planar (Strip coords)
open private local_sheet from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandTile

abbrev Cylinder := Sphere 2 × unitInterval

def project (p : Strip) : Cylinder :=
  (⟨plane (ray (period*p.1)), by rw [plane.norm_map, ray_norm]⟩,
   ⟨(p.2.val+1)/2, by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

def liftAt (a : ℝ) (p : Cylinder) : Strip :=
  (Polar.angle a (plane.symm p.1.val) / period,
   ⟨2*p.2.val-1, by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

theorem per : 0 < period := by unfold period; positivity

theorem project_lift (a : ℝ) (p : Cylinder) : project (liftAt a p) = p := by
  apply Prod.ext <;> apply Subtype.ext
  · have h := ray_angle a (plane.symm p.1.val)
    rw [plane.symm.norm_map,p.1.property,Complex.ofReal_one, one_mul] at h
    change plane (ray (period * (_ / period))) = _
    rw [mul_div_cancel₀ _ per.ne', h, plane.apply_symm_apply]
  · change (2*p.2.val-1+1)/2 = p.2.val
    ring

theorem fibers (p r : Strip) : project p = project r ↔
    ∃ n : ℤ, r.1 = p.1 + n ∧ r.2.val = p.2.val := by
  rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  change plane (ray (period*p.1)) = plane (ray (period*r.1)) ∧
    (p.2.val+1)/2 = (r.2.val+1)/2 ↔ _
  rw [plane.injective.eq_iff, eq_comm (a := ray _)]
  have e : ray (period*r.1) = ray (period*p.1) ↔
      ∃ n : ℤ, period*r.1 = period*p.1 + n*period :=
    Subtype.ext_iff.symm.trans _root_.Circle.exp_eq_exp
  rw [e]
  constructor
  · rintro ⟨⟨n,h⟩,k⟩
    exact ⟨n,mul_left_cancel₀ per.ne' (by rw [h]; ring),by linarith⟩
  · rintro ⟨n,h,k⟩
    exact ⟨⟨n,by rw [h]; ring⟩,by rw [k]⟩

theorem lift_cont (a : ℝ) (p : Cylinder) (ha : ray a = plane.symm p.1.val) :
    ContinuousAt (liftAt a) p := by
  have h : ContDiffAt ℝ ∞ (Polar.angle a) (plane.symm p.1.val) := ha ▸ angle_at a
  have c : Continuous (fun z : Cylinder => plane.symm z.1.val) :=
    plane.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have u : Continuous (fun z : Cylinder => (liftAt a z).2) := by
    apply Continuous.subtype_mk
    fun_prop
  exact ((h.continuousAt.comp_of_eq (c.continuousAt (x := p)) rfl).div_const period).prodMk_nhds
    u.continuousAt

theorem angle_exists (p : Cylinder) : ∃ a, ray a = plane.symm p.1.val := by
  refine ⟨(plane.symm p.1.val).arg,?_⟩
  simpa only [plane.symm.norm_map,p.1.property,Complex.ofReal_one,one_mul] using
    ray_arg (plane.symm p.1.val)


def cylPlots : Plots Cylinder := pair (ambient Subtype.val) (ambient Subtype.val)

variable {d : ℕ} {s : Set (Euclidean d)} {x : s}

theorem lift_plots (a : ℝ) (f : s → Cylinder)
    (ha : ray a = plane.symm (f x).1.val) :
    cylPlots s f x ↔ ambient coords s (liftAt a ∘ f) x := by
  constructor
  · rintro ⟨h,k⟩
    have h₁ : ambient (fun p : Sphere 2 => Polar.angle a (plane.symm p.val)/period)
        s (Prod.fst ∘ f) x := by
      apply DiskAtlas.post h (T := fun v => Polar.angle a (plane.symm v)/period)
        (U := {v | plane.symm v / ray a ∈ Complex.slitPlane})
        (Complex.isOpen_slitPlane.preimage (plane.symm.continuous.div_const _))
      · change plane.symm (f x).1.val / ray a ∈ Complex.slitPlane
        rw [← ha,div_self (ray_ne a)]
        exact Complex.one_mem_slitPlane
      · intro v hv
        exact (((angle_smooth hv).comp v plane.symm.contDiff.contDiffAt).div_const _).contDiffWithinAt
      · exact Eventually.of_forall fun _ => rfl
    obtain ⟨U,o,m,g,c,e⟩ := h₁
    obtain ⟨V',o',m',g',c',e'⟩ := k
    refine ⟨U ∩ V',o.inter o',⟨m,m'⟩,fun t => (g t,2*g' t-1),
      (c.mono inter_subset_left).prodMk
        ((contDiffOn_const.mul (c'.mono inter_subset_right)).sub contDiffOn_const),?_⟩
    filter_upwards [e,e'] with y hy hy'
    exact Prod.ext hy (congrArg (fun r : ℝ => 2*r-1) hy')
  · intro h
    have sm : ContDiff ℝ ∞ (fun v : Plane => plane (ray (period*v.1))) :=
      plane.contDiff.comp (ray_smooth.comp (contDiff_const.mul contDiff_fst))
    have st : ContDiff ℝ ∞ (fun v : Plane => (v.2+1)/2) :=
      (contDiff_snd.add contDiff_const).div_const _
    constructor
    · obtain ⟨U,o,m,g,c,e⟩ := h
      refine ⟨U,o,m,_,sm.comp_contDiffOn c,?_⟩
      filter_upwards [e] with y hy
      exact (congrArg (fun v : Plane => plane (ray (period*v.1))) hy).trans
        (congrArg (fun p : Cylinder => p.1.val) (project_lift a (f y)))
    · obtain ⟨U,o,m,g,c,e⟩ := h
      refine ⟨U,o,m,_,st.comp_contDiffOn c,?_⟩
      filter_upwards [e] with y hy
      exact (congrArg (fun v : Plane => (v.2+1)/2) hy).trans
        (congrArg (fun p : Cylinder => p.2.val) (project_lift a (f y)))

theorem cyl_cont {f : s → Cylinder} (h : cylPlots s f x) : ContinuousAt f x := by
  obtain ⟨⟨U,o,m,g,c,e⟩,⟨V',o',m',g',c',e'⟩⟩ := h
  have p := ((c.continuousOn.continuousAt (o.mem_nhds m)).comp
    (continuous_subtype_val.continuousAt (x := x))).congr e
  have r := ((c'.continuousOn.continuousAt (o'.mem_nhds m')).comp
    (continuous_subtype_val.continuousAt (x := x))).congr e'
  exact (IsInducing.subtypeVal.continuousAt_iff.mpr p).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr r)

variable {b : Prop} [Decidable b]

/-- A single covering criterion for the two possible return maps. -/
def HasStrip (Y : Body.{u} 2) (straight : Prop) [Decidable straight] : Prop :=
  ∃ q : Strip → Y.X, Continuous q ∧ Function.Surjective q ∧
    (∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → Strip) (x : s),
      ContinuousAt f x → (ambient coords s f x ↔ charts Y.smooth s (q ∘ f) x)) ∧
    (∀ p, q p ∈ boundary Y.smooth ↔ |p.2.val| = 1) ∧
    ∀ p r, q p = q r ↔ ∃ n : ℤ, r.1 = p.1 + n ∧
      r.2.val = (if straight ∨ Even n then p.2.val else -p.2.val)

theorem annulus {Y : Body.{u} 2} {b : Prop} [Decidable b]
    (h : HasStrip Y b) (hb : b) : Annuli Y 1 := by
  obtain ⟨q,loc,sur,plots,bd,deck⟩ := h
  have same (p r : Strip) : q p = q r ↔ project p = project r := by
    rw [deck,fibers]
    simp only [hb,true_or,ite_true]
  let j : Cylinder → Y.X := q ∘ liftAt 0
  have eq (a : ℝ) : j = q ∘ liftAt a := by
    funext p
    exact (same _ _).mpr ((project_lift 0 p).trans (project_lift a p).symm)
  have bij : Function.Bijective j := by
    constructor
    · intro p r he
      simpa only [project_lift] using (same (liftAt 0 p) (liftAt 0 r)).mp he
    · intro y
      obtain ⟨p,rfl⟩ := sur y
      exact ⟨project p,(same _ _).mpr (project_lift 0 _)⟩
  have cj : Continuous j := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨a,ha⟩ := angle_exists p
    rw [eq a]
    exact loc.continuousAt.comp (lift_cont a p ha)
  have : CompactSpace (Sphere 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  have := Y.smooth.topologicalManifold.hausdorff
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j bij) cj
  refine ⟨(Homeomorph.uniqueProd (Fin 1) Cylinder).trans E,?_,?_⟩
  · intro i p d s f x _
    change cylPlots s f x ↔ charts Y.smooth s (j ∘ f) x
    by_cases cf : ContinuousAt f x
    · obtain ⟨a,ha⟩ := angle_exists (f x)
      rw [eq a]
      exact (lift_plots a f ha).trans (plots d s _ x ((lift_cont a _ ha).comp cf))
    · exact iff_of_false (fun hf => cf (cyl_cont hf))
        (fun hf => cf (E.isInducing.continuousAt_iff.mpr hf.1))
  · intro i p
    change q (liftAt 0 p) ∈ boundary Y.smooth ↔ _
    rw [bd,abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    change 2*p.2.val-1 = 1 ∨ 2*p.2.val-1 = -1 ↔ _
    rw [Subtype.ext_iff (a1 := p.2) (a2 := 0),Subtype.ext_iff (a1 := p.2) (a2 := 1)]
    change _ ↔ p.2.val = 0 ∨ p.2.val = 1
    constructor <;> rintro (h|h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith

theorem classification {Y : Body.{u} 2} {b : Prop} [Decidable b]
    (h : HasStrip Y b) : if b then Annuli Y 1 else Mobius Y := by
  split
  · exact annulus h ‹b›
  · obtain ⟨q,loc,sur,plots,bd,deck⟩ := h
    refine ⟨q,local_sheet (Y := Y) (b := b) q loc sur deck,sur,plots,bd,fun p r => ?_⟩
    simpa only [‹¬ b›,false_or] using deck p r


theorem one_sq (x : V 1) : ‖x‖ ^ 2 = (x 0)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

theorem two_sq (x : V 2) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem signs (x : Sphere 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
  have h := one_sq x.val
  rw [x.property] at h
  exact eq_or_eq_neg_of_sq_eq_sq _ _ h.symm

def plus : Sphere 1 := ⟨!₂[1],by
  have h := one_sq !₂[1]
  change ‖(!₂[1] : V 1)‖ ^ 2 = (1:ℝ)^2 at h
  nlinarith [norm_nonneg (!₂[1] : V 1)]⟩

def minus : Sphere 1 := ⟨-plus.val,by rw [norm_neg,plus.property]⟩
def center : Disk 1 := ⟨0,by simp⟩

abbrev Span := Icc (-(4/5):ℝ) (4/5)
def topArc (t : Span) : V 2 := !₂[t.val,Real.sqrt (1-t.val^2)]

theorem arc_height (t : Span) : 3/5 ≤ topArc t 1 := by
  change (3:ℝ)/5 ≤ Real.sqrt (1-t.val^2)
  apply Real.le_sqrt_of_sq_le
  nlinarith [t.property.1,t.property.2]

theorem arc_norm (t : Span) : ‖topArc t‖ = 1 := by
  have h := two_sq (topArc t)
  change ‖topArc t‖^2 = t.val^2 + Real.sqrt (1-t.val^2)^2 at h
  rw [Real.sq_sqrt (by nlinarith [t.property.1,t.property.2])] at h
  nlinarith [norm_nonneg (topArc t)]

def arc (t : Span) : Disk 2 := ⟨topArc t,(arc_norm t).le⟩

theorem arc_cont : Continuous arc := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val
  · exact (continuous_const.sub (continuous_subtype_val.pow 2)).sqrt

variable {W : Body.{u} 2} {a : Wall 1 1 → W.X}

/-- The feet are parametrized by height on opposite sides of the disk.
Only the positions of their centers and the height functions are needed. -/
structure Feet (W : Body.{u} 2) (a : Wall 1 1 → W.X) (b : Prop) [Decidable b] where
  disk : Disk 2 ≃ₜ W.X
  bd : ∀ p, disk p ∈ boundary W.smooth ↔ ‖p.val‖ = 1
  centers : ∀ x, (disk.symm (a (x,center))).val 0 = x.val 0
  height : ∀ x y, (disk.symm (a (x,y))).val 1 =
    (if b then 1 else x.val 0) * (3/5) * y.val 0

theorem Feet.nonzero (F : Feet W a b) (z : W.X)
    (hz : z ∈ boundary W.smooth \ (a '' {p | ‖p.2.val‖ < 1})) :
    (F.disk.symm z).val 1 ≠ 0 := by
  intro h
  have k := (F.bd (F.disk.symm z)).mp (by simpa using hz.1)
  have e := two_sq (F.disk.symm z).val
  rw [k,h,zero_pow (by decide : 2 ≠ 0), add_zero] at e
  have m : (F.disk.symm z).val 0 = 1 ∨ (F.disk.symm z).val 0 = -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ e.symm
  obtain ⟨x,hx⟩ : ∃ x : Sphere 1, x.val 0 = (F.disk.symm z).val 0 := by
    rcases m with v|v
    · exact ⟨plus,v.symm⟩
    · exact ⟨minus,v.symm⟩
  apply hz.2
  refine ⟨(x,center),by change ‖(0 : V 1)‖ < 1; simp,F.disk.symm.injective ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (F.centers x).trans hx
  · change (F.disk.symm (a (x,center))).val 1 = (F.disk.symm z).val 1
    rw [F.height,h]
    change _ * (0:ℝ) = 0
    ring

theorem Feet.test (F : Feet W a b) (h : framed W a) : Untwisted (W := W) a ↔ b := by
  constructor
  · rintro ⟨y,s,con,sub,ends⟩
    by_contra hn
    let H : W.X → ℝ := fun z => (F.disk.symm z).val 1
    have ch : Continuous H :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
        (continuous_subtype_val.comp F.disk.symm.continuous)
    have hp : H (a (rim (plus,y))) = 3/5 * y.val 0 := by
      change (F.disk.symm (a (plus,_))).val 1 = _
      rw [F.height, ite_eq_right hn]
      change 1 * (3/5) * y.val 0 = _
      ring
    have hm : H (a (rim (minus,y))) = -(3/5 * y.val 0) := by
      change (F.disk.symm (a (minus,_))).val 1 = _
      rw [F.height, ite_eq_right hn]
      change -1 * (3/5) * y.val 0 = _
      ring
    have m : (0:ℝ) ∈ H '' s := by
      rcases le_total 0 (3/5 * y.val 0) with k|k
      · apply con.intermediate_value (ends minus) (ends plus) ch.continuousOn
        rw [hp,hm]
        exact ⟨neg_nonpos.mpr k,k⟩
      · apply con.intermediate_value (ends plus) (ends minus) ch.continuousOn
        rw [hp,hm]
        exact ⟨k,neg_nonneg.mpr k⟩
    obtain ⟨z,hz,e⟩ := m
    exact F.nonzero z (sub hz) e
  · intro hb
    have : PreconnectedSpace Span := Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨plus,range (F.disk ∘ arc),isPreconnected_range (F.disk.continuous.comp arc_cont),?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      refine ⟨(F.bd _).mpr (arc_norm t),?_⟩
      rintro ⟨⟨x,y⟩,hy,e⟩
      change ‖y.val‖ < 1 at hy
      have k := F.height x y
      change a (x,y) = F.disk (arc t) at e
      rw [e,F.disk.symm_apply_apply,ite_eq_left hb] at k
      change topArc t 1 = 1 * (3/5) * y.val 0 at k
      have lt : y.val 0 < 1 := by nlinarith [one_sq y.val,norm_nonneg y.val]
      linarith [arc_height t]
    · intro x
      let z := a (rim (x,plus))
      have hz : z ∈ boundary W.smooth := h.2.1 (mem_range_self _)
      have k := (F.bd (F.disk.symm z)).mp (by simpa using hz)
      have e := two_sq (F.disk.symm z).val
      have v : (F.disk.symm z).val 1 = 3/5 := by
        unfold z rim
        rw [F.height,ite_eq_left hb]
        change 1 * (3/5) * (1:ℝ) = _
        ring
      rw [k,v] at e
      let t : Span := ⟨(F.disk.symm z).val 0,by constructor <;> nlinarith⟩
      refine ⟨t,F.disk.symm.injective ?_⟩
      change F.disk.symm (F.disk (arc t)) = F.disk.symm z
      rw [F.disk.symm_apply_apply]
      apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · change Real.sqrt (1-((F.disk.symm z).val 0)^2) = (F.disk.symm z).val 1
        rw [v,show 1-((F.disk.symm z).val 0)^2 = (3/5:ℝ)^2 by linarith,
          Real.sqrt_sq (by norm_num)]

open Classical in
theorem of_coordinates {Y : Body.{u} 2} (A : Attachment W Y a)
    (F : Feet W a b) (S : HasStrip Y b) :
    if Untwisted (W := W) a then Annuli Y 1 else Mobius Y := by
  have e := F.test A.foot
  by_cases hb : b
  · simpa only [e.mpr hb, hb, ite_true] using classification S
  · simpa only [mt e.mp hb, hb, ite_false] using classification S


/-- Disk parametrizations keep both directions of the smooth germ test. -/
structure Param (W : Body.{u} 2) where
  d : Disk 2 ≃ₜ W.X
  plots : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) d z
  bd : ∀ z, d z ∈ boundary W.smooth ↔ ‖z.val‖ = 1

theorem param_of_disks (hd : Disks W 1) : Nonempty (Param W) := by
  obtain ⟨e,g,h⟩ := hd
  exact ⟨⟨(Homeomorph.uniqueProd (Fin 1) (Disk 2)).symm.trans e,g 0,h 0⟩⟩

def circlePoint (t : ℝ) : Disk 2 := rimPoint (point t)

theorem Param.reparam (M : Param W) (h : ℝ → ℝ) (H : Lift h) :
    ∃ N : Param W, ∀ t, N.d (circlePoint t) = M.d (circlePoint (h t)) := by
  obtain ⟨g,_,hg⟩ := descend H
  let c := AddCircle.homeomorphCircle'
  let e := (c.symm.trans (g.trans c)).toEquiv
  have he (t : ℝ) : point (h t) = e (point t) := by
    change c (h t : Cap.Circle) = c (g (c.symm (c (t : Cap.Circle))))
    rw [Homeomorph.symm_apply_apply,hg]
  obtain ⟨F,sm,si,norm,ef⟩ := extendPositive e h H he
  have ni (z : ℂ) : ‖F.symm z‖ = ‖z‖ := by
    rw [← norm (F.symm z),Equiv.apply_symm_apply]
  let f := diskFn F norm
  let j := diskFn F.symm ni
  have l : Function.LeftInverse j f := by
    intro z
    apply Subtype.ext
    simp only [j,f,diskFn,plane.symm_apply_apply,F.symm_apply_apply,plane.apply_symm_apply]
  have r : Function.RightInverse j f := by
    intro z
    apply Subtype.ext
    simp only [j,f,diskFn,plane.symm_apply_apply,F.apply_symm_apply,plane.apply_symm_apply]
  let E : Disk 2 ≃ₜ Disk 2 := ⟨⟨f,j,l,r⟩,
    (plane.continuous.comp (sm.continuous.comp
      (plane.symm.continuous.comp continuous_subtype_val))).subtype_mk _,
    (plane.continuous.comp (si.continuous.comp
      (plane.symm.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  refine ⟨⟨E.trans M.d,?_,?_⟩,?_⟩
  · intro z d s p x _
    refine Iff.trans ?_ (M.plots _ d s (f ∘ p) x rfl)
    constructor
    · rintro ⟨U,o,m,b',cb,eb⟩
      exact ⟨U,o,m,_,(plane.contDiff.comp (sm.comp plane.symm.contDiff)).comp_contDiffOn cb,
        eb.fun_comp (plane ∘ F ∘ plane.symm)⟩
    · rintro ⟨U,o,m,b',cb,eb⟩
      refine ⟨U,o,m,_,(plane.contDiff.comp (si.comp plane.symm.contDiff)).comp_contDiffOn cb,?_⟩
      exact (eb.fun_comp (plane ∘ F.symm ∘ plane.symm)).trans
        (Eventually.of_forall fun y => congrArg Subtype.val (l (p y)))
  · intro z
    change M.d (f z) ∈ boundary W.smooth ↔ _
    rw [M.bd]
    simp only [f,diskFn,plane.norm_map,norm,plane.symm.norm_map]
  · intro t
    apply congrArg M.d
    apply Subtype.ext
    change plane (F (plane.symm (plane (point t)))) = plane (point (h t))
    rw [plane.symm_apply_apply,ef,he]


theorem circle_re (t : ℝ) : (circlePoint t).val 0 = Real.cos t := by
  change (Complex.orthonormalBasisOneI.repr (ray t)) 0 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  exact Complex.exp_ofReal_mul_I_re t

theorem circle_im (t : ℝ) : (circlePoint t).val 1 = Real.sin t := by
  change (Complex.orthonormalBasisOneI.repr (ray t)) 1 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  exact Complex.exp_ofReal_mul_I_im t

open Classical in
def footAngle (b : Prop) [Decidable b] (p : Wall 1 1) : ℝ :=
  let t := Real.arcsin ((if b then 1 else p.1.val 0) * (3/5) * p.2.val 0)
  if p.1.val 0 = 1 then t else Real.pi - t

theorem foot_center (x : Sphere 1) : Real.cos (footAngle b (x,center)) = x.val 0 := by
  rcases signs x with e|e <;> norm_num [footAngle,center,e]

theorem foot_height (x : Sphere 1) (y : Disk 1) :
    Real.sin (footAngle b (x,y)) = (if b then 1 else x.val 0) * (3/5) * y.val 0 := by
  have k : (y.val 0)^2 ≤ 1 := by
    rw [← one_sq]
    nlinarith [y.property,norm_nonneg y.val]
  have lo : -1 ≤ y.val 0 := by nlinarith
  have hi : y.val 0 ≤ 1 := by nlinarith
  unfold footAngle
  dsimp only
  split
  · apply Real.sin_arcsin <;> split <;> rcases signs x with e|e <;> (try rw [e]) <;> linarith
  · rw [Real.sin_pi_sub]
    apply Real.sin_arcsin <;> split <;> rcases signs x with e|e <;> (try rw [e]) <;> linarith

theorem standard_feet (M : Param W) (e : ∀ p, M.d (circlePoint (footAngle b p)) = a p) :
    Nonempty (Feet W a b) := by
  refine ⟨⟨M.d,M.bd,?_,?_⟩⟩
  · intro x
    rw [← e,M.d.symm_apply_apply,circle_re,foot_center]
  · intro x y
    rw [← e,M.d.symm_apply_apply,circle_im,foot_height]

open Classical in
theorem of_angles {Y : Body.{u} 2} (A : Attachment W Y a) (M : Param W)
    (h : ℝ → ℝ) (H : Lift h) (eq : ∀ p, M.d (circlePoint (h (footAngle b p))) = a p)
    (model : ∀ N : Param W, (∀ p, N.d (circlePoint (footAngle b p)) = a p) → HasStrip Y b) :
    if Untwisted (W := W) a then Annuli Y 1 else Mobius Y := by
  obtain ⟨N,hN⟩ := M.reparam h H
  have e : ∀ p, N.d (circlePoint (footAngle b p)) = a p :=
    fun p => (hN _).trans (eq p)
  obtain ⟨F⟩ := standard_feet N e
  exact of_coordinates A F (model N e)

abbrev J := Icc (-1:ℝ) 1
abbrev Line := Euclidean 1
def line (x : ℝ) : Line := fun _ => x

theorem line_sm : ContDiff ℝ ∞ line := contDiff_pi.mpr fun _ => contDiff_id

def over (D : Set ℝ) : Set Line := {v | v 0 ∈ D}

theorem read_germ {D : Set ℝ} {x : ℝ} (hx : x ∈ D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (h : ambient id (over D) (fun v => f (v.val 0)) ⟨line x,hx⟩) :
    ∃ F : ℝ → E, (∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ F t) ∧ F =ᶠ[𝓝[D] x] f := by
  obtain ⟨U,o,m,g,c,e⟩ := h
  refine ⟨g ∘ line,?_,?_⟩
  · filter_upwards [line_sm.continuous.continuousAt.eventually
      (o.mem_nhds (show line x ∈ U from m))] with y hy
    exact (c.contDiffAt (o.mem_nhds hy)).comp y line_sm.contDiffAt
  · have l : Continuous (fun t : D => (⟨line t.val,t.property⟩ : over D)) :=
      (line_sm.continuous.comp continuous_subtype_val).subtype_mk _
    rw [EventuallyEq,nhdsWithin_eq_map_subtype_coe hx,eventually_map]
    exact e.comp_tendsto (l.continuousAt (x := (⟨x,hx⟩ : D)))

theorem glue_germs {f : ℝ → ℝ}
    (h : ∀ x ∈ J, ∃ F : ℝ → ℝ, (∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ F t) ∧
      F =ᶠ[𝓝[J] x] f) :
    ∃ F : ℝ → ℝ, EqOn F f J ∧ ∀ x ∈ J, ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ F t := by
  obtain ⟨l,hl,el⟩ := h (-1) (by constructor <;> norm_num)
  obtain ⟨r,hr,er⟩ := h 1 (by constructor <;> norm_num)
  let F := fun t : ℝ => if t < -1 then l t else if 1 < t then r t else f t
  have eq : EqOn F f J := fun t ht => by simp [F,not_lt.mpr ht.1,not_lt.mpr ht.2]
  refine ⟨F,eq,?_⟩
  have inner (x : ℝ) (hx : -1 < x) (hy : x < 1) : ContDiffAt ℝ ∞ F x := by
    obtain ⟨g,c,e⟩ := h x ⟨hx.le,hy.le⟩
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx hy)] at e
    apply c.self_of_nhds.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx hy,e] with y hy he
    exact (eq hy).trans he.symm
  intro x hx
  filter_upwards [show ∀ᶠ t in 𝓝 x, t < -1 → ContDiffAt ℝ ∞ l t from by
    rcases hx.1.eq_or_lt with e|lt
    · subst x; exact hl.mono fun t ht _ => ht
    · filter_upwards [lt_mem_nhds lt] with y hy a; exact False.elim (not_lt.mpr hy.le a),
    show ∀ᶠ t in 𝓝 x, 1 < t → ContDiffAt ℝ ∞ r t from by
      rcases hx.2.eq_or_lt with e|lt
      · subst x; exact hr.mono fun t ht _ => ht
      · filter_upwards [gt_mem_nhds lt] with y hy a; exact False.elim (not_lt.mpr hy.le a)]
    with y yl yr
  rcases lt_trichotomy y (-1) with a|a|a
  · apply (yl a).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds a] with z hz
    simp [F,hz]
  · subst y
    apply hl.self_of_nhds.congr_of_eventuallyEq
    filter_upwards [eventually_nhdsWithin_iff.mp el,gt_mem_nhds (by norm_num : (-1:ℝ) < 1)] with z hz z1
    by_cases z0 : z < -1
    · simp [F,z0]
    have m : z ∈ J := ⟨le_of_not_gt z0,z1.le⟩
    exact (eq m).trans (hz m).symm
  rcases lt_trichotomy y 1 with b|b|b
  · exact inner y a b
  · subst y
    apply hr.self_of_nhds.congr_of_eventuallyEq
    filter_upwards [eventually_nhdsWithin_iff.mp er,lt_mem_nhds (by norm_num : (-1:ℝ) < 1)] with z hz z0
    by_cases z1 : 1 < z
    · simp [F,z1,not_lt.mpr z0.le]
    have m : z ∈ J := ⟨z0.le,le_of_not_gt z1⟩
    exact (eq m).trans (hz m).symm
  · apply (yr b).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds b] with z hz
    simp [F,hz,show ¬ z < -1 by linarith]

theorem deriv_cont {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (deriv f) x :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem inverse_regular {g : ℝ → ℝ} (inj : InjOn g J)
    (inv : ∀ (s : Set Line) (f : s → ℝ) (z : s), (∀ y, f y ∈ J) →
      ambient id s (g ∘ f) z → ambient id s f z)
    {x : ℝ} (hx : x ∈ J) (sm : ContDiffAt ℝ ∞ g x) : deriv g x ≠ 0 := by
  let D := g '' J
  let k := Function.invFunOn g J
  have right (t : ℝ) (ht : t ∈ D) : g (k t) = t := Function.invFunOn_eq ht
  have left (t : ℝ) (ht : t ∈ J) : k (g t) = t := inj.leftInvOn_invFunOn ht
  have hx' : g x ∈ D := mem_image_of_mem _ hx
  have plot : ambient id (over D) (fun v => k (v.val 0)) ⟨line (g x),hx'⟩ := by
    apply inv
    · exact fun v => Function.invFunOn_mem (show v.val 0 ∈ g '' J from v.property)
    · exact ⟨univ,isOpen_univ,mem_univ _,fun v => v 0,
        (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,
        Eventually.of_forall fun v => (right _ v.property).symm⟩
  obtain ⟨K,c,e⟩ := read_germ hx' k plot
  have tg : Tendsto g (𝓝[J] x) (𝓝[D] (g x)) :=
    sm.continuousAt.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)
  have eq : K ∘ g =ᶠ[𝓝[J] x] id :=
    (e.comp_tendsto tg).trans (eventually_mem_nhdsWithin.mono fun t ht => left t ht)
  have hd := (c.self_of_nhds.differentiableAt (by simp)).hasDerivAt.comp x
    (sm.differentiableAt (by simp)).hasDerivAt
  have un := uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1) x hx
  have d := (hd.hasDerivWithinAt.congr_of_eventuallyEq eq.symm
    (eq.eq_of_nhdsWithin hx).symm).derivWithin un
  rw [(hasDerivAt_id x).hasDerivWithinAt.derivWithin un] at d
  intro h
  rw [h,mul_zero] at d
  exact one_ne_zero d

def RegularArc (g : ℝ → ℝ) := ∀ x ∈ J,
  (∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t) ∧ deriv g x ≠ 0

theorem RegularArc.sign {g : ℝ → ℝ} (h : RegularArc g) :
    (∀ x ∈ J, 0 < deriv g x) ∨ (∀ x ∈ J, deriv g x < 0) := by
  have c : ContinuousOn (deriv g) J := fun x hx =>
    (deriv_cont (h x hx).1.self_of_nhds).continuousWithinAt
  by_contra! hn
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := hn
  obtain ⟨z,hz,ez⟩ := isPreconnected_Icc.intermediate_value hx hy c
    (show (0:ℝ) ∈ Icc _ _ from ⟨ex,ey⟩)
  exact (h z hz).2 ez

def coord (t : ℝ) : V 1 := t • plus.val
theorem coord_sm : ContDiff ℝ ∞ coord := contDiff_id.smul contDiff_const
theorem coord_zero (t : ℝ) : coord t 0 = t := mul_one _

def footParam (t : ℝ) : Disk 1 :=
  ⟨coord (max (-1) (min 1 t)),by
    rw [coord,norm_smul,plus.property,mul_one,Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem footParam_cont : Continuous footParam :=
  (coord_sm.continuous.comp (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _

theorem footParam_val {t : ℝ} (ht : t ∈ J) : (footParam t).val = coord t := by
  simp only [footParam,min_eq_right ht.2,max_eq_right ht.1]

theorem footParam_coord {t : ℝ} (ht : t ∈ J) : (footParam t).val 0 = t := by
  rw [footParam_val ht,coord_zero]

theorem footParam_inv (y : Disk 1) : y.val 0 ∈ J ∧ footParam (y.val 0) = y := by
  have h : y.val 0 ∈ J := by
    constructor <;> nlinarith [one_sq y.val,norm_nonneg y.val,y.property]
  refine ⟨h,Subtype.ext ?_⟩
  ext i
  rw [Subsingleton.elim i 0,footParam_coord h]

theorem footParam_plot {s : Set Line} {f : s → ℝ} (hf : ∀ y, f y ∈ J) (p : s)
    (i : Sphere 1) :
    ambient id s f p ↔ wallPlots 1 1 s (fun v => (i,footParam (f v))) p := by
  constructor
  · rintro ⟨U,o,m,F,c,e⟩
    refine ⟨U,o,m,fun v => (i.val,coord (F v)),contDiffOn_const.prodMk (coord_sm.comp_contDiffOn c),?_⟩
    filter_upwards [e] with y hy
    exact Prod.ext rfl ((congrArg coord hy).trans (footParam_val (hf y)).symm)
  · rintro ⟨U,o,m,F,c,e⟩
    have sm : ContDiff ℝ ∞ (fun w : V 1 × V 1 => w.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).contDiff.comp contDiff_snd)
    refine ⟨U,o,m,_,sm.comp_contDiffOn c,?_⟩
    filter_upwards [e] with y hy
    exact (congrArg (fun w : V 1 × V 1 => w.2 0) hy).trans (footParam_coord (hf y))

def Tracks (M : Param W) (a : Wall 1 1 → W.X) (i : Sphere 1) (g : ℝ → ℝ) :=
  ∀ t ∈ J, M.d (circlePoint (g t)) = a (i,footParam t)

theorem Tracks.plots {M : Param W} {i : Sphere 1} {g : ℝ → ℝ}
    (e : Tracks M a i g) (ha : framed W a) {s : Set Line} {f : s → ℝ}
    (hf : ∀ y, f y ∈ J) (p : s) :
    ambient id s f p ↔ ambient id s (fun y => ray (g (f y))) p := by
  let u := fun y => (i,footParam (f y))
  let v := fun y => circlePoint (g (f y))
  have he : a ∘ u = M.d ∘ v := funext fun y => (e _ (hf y)).symm
  refine (footParam_plot hf p i).trans ((ha.2.2.2 _ _ s u p rfl).trans ?_)
  rw [he,← M.plots _ _ _ v p rfl]
  constructor
  · rintro ⟨U,o,m,F,c,k⟩
    refine ⟨U,o,m,_,plane.symm.contDiff.comp_contDiffOn c,?_⟩
    exact (k.fun_comp plane.symm).trans (Eventually.of_forall fun y =>
      plane.symm_apply_apply (ray (g (f y))))
  · rintro ⟨U,o,m,F,c,k⟩
    exact ⟨U,o,m,_,plane.contDiff.comp_contDiffOn c,k.fun_comp plane⟩

theorem Tracks.regular {M : Param W} {i : Sphere 1} {g : ℝ → ℝ}
    (e : Tracks M a i g) (ha : framed W a)
    (sm : ∀ x ∈ J, ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t) : RegularArc g := by
  intro x hx
  refine ⟨sm x hx,inverse_regular ?_ ?_ hx (sm x hx).self_of_nhds⟩
  · intro y hy z hz he
    have h := ha.2.2.1.injective ((e _ hy).symm.trans
      ((congrArg (M.d ∘ circlePoint) he).trans (e _ hz)))
    simpa only [footParam_coord hy,footParam_coord hz] using
      congrArg (fun w : Wall 1 1 => w.2.val 0) h
  · intro s f p hf h
    apply (e.plots ha hf p).mpr
    obtain ⟨U,o,m,F,c,k⟩ := h
    exact ⟨U,o,m,_,ray_smooth.comp_contDiffOn c,k.fun_comp ray⟩

theorem Tracks.smooth {M : Param W} {i : Sphere 1} {g : ℝ → ℝ}
    (e : Tracks M a i g) (ha : framed W a) (cg : Continuous g) :
    ∃ G, Tracks M a i G ∧ RegularArc G := by
  suffices ∃ G : ℝ → ℝ, EqOn G g J ∧ ∀ x ∈ J, ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ G t by
    obtain ⟨G,eq,sm⟩ := this
    have ee : Tracks M a i G := fun t ht => by rw [eq ht,e _ ht]
    exact ⟨G,ee,ee.regular ha sm⟩
  apply glue_germs
  intro x hx
  have hg := (e.plots ha (s := over J) (f := fun y => y.val 0)
    (fun y => y.property) ⟨line x,hx⟩).mp
    ⟨univ,isOpen_univ,mem_univ _,fun v => v 0,
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,.rfl⟩
  obtain ⟨F,c,k⟩ := read_germ hx (ray ∘ g) hg
  have ex : F x = ray (g x) := k.eq_of_nhdsWithin hx
  have o : ∀ᶠ t in 𝓝 x, F t / ray (g x) ∈ Complex.slitPlane := by
    apply ((c.self_of_nhds.continuousAt.div_const _).eventually
      (Complex.isOpen_slitPlane.eventually_mem ?_))
    change F x / ray (g x) ∈ Complex.slitPlane
    rw [ex,div_self (ray_ne _)]
    exact Complex.one_mem_slitPlane
  refine ⟨Polar.angle (g x) ∘ F,?_,?_⟩
  · filter_upwards [c,o] with t ht ho
    exact (angle_smooth ho).comp t ht
  · exact (k.fun_comp _).trans
      ((angle_ray _).comp_tendsto cg.continuousAt.continuousWithinAt)

theorem lift_foot (M : Param W) (ha : framed W a) (i : Sphere 1) :
    ∃ g, Tracks M a i g ∧ RegularArc g := by
  let p := fun t => M.d.symm (a (i,footParam t))
  have cp : Continuous p := M.d.symm.continuous.comp
    (ha.2.2.1.continuous.comp (continuous_const.prodMk footParam_cont))
  have hp (t) : ‖(p t).val‖ = 1 := (M.bd _).mp (by
    unfold p
    rw [Homeomorph.apply_symm_apply]
    exact ha.2.1 (mem_range_self _))
  let f : C(ℝ,U) := ⟨fun t => ⟨plane.symm (p t).val,by
      change dist _ 0 = 1
      rw [dist_zero_right,plane.symm.norm_map,hp]⟩,
    continuous_induced_rng.mpr (plane.symm.continuous.comp (continuous_subtype_val.comp cp))⟩
  obtain ⟨u,hu⟩ := _root_.Circle.exp_surjective (f 0)
  obtain ⟨g,⟨_,eg⟩,_⟩ := _root_.Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 u hu
  apply Tracks.smooth (g := g) _ ha g.continuous
  intro t _
  have k : point (g t) = f t := congrFun eg t
  have he : circlePoint (g t) = p t := by
    apply Subtype.ext
    change plane (point (g t)) = _
    rw [k]
    exact plane.apply_symm_apply _
  rw [he]
  exact M.d.apply_symm_apply _

def Increasing (g : ℝ → ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ g t ∧ 0 < deriv g t

theorem Increasing.cont {g : ℝ → ℝ} {S : Set ℝ} (h : Increasing g S) :
    ContinuousOn g S := fun x hx => (h x hx).self_of_nhds.1.continuousAt.continuousWithinAt

theorem Increasing.mono {g : ℝ → ℝ} {u v : ℝ} (h : Increasing g (Icc u v)) :
    StrictMonoOn g (Icc u v) :=
  strictMonoOn_of_deriv_pos (convex_Icc u v) h.cont
    (fun x hx => (h x (interior_subset hx)).self_of_nhds.2)

theorem Increasing.comp {g f : ℝ → ℝ} {S : Set ℝ} (h : RegularArc g)
    (sm : ContDiff ℝ ∞ f) (m : MapsTo f S J)
    (p : ∀ t ∈ S, 0 < deriv g (f t) * deriv f t) : Increasing (g ∘ f) S := by
  intro x hx
  have a := h _ (m hx)
  have d := (a.1.self_of_nhds.differentiableAt (by simp)).hasDerivAt.comp x
    (sm.differentiable (by simp) x).hasDerivAt
  have e : 0 < deriv (g ∘ f) x := d.deriv.symm ▸ p x hx
  have c := deriv_cont (a.1.self_of_nhds.comp x sm.contDiffAt)
  filter_upwards [sm.continuous.continuousAt.eventually a.1,c.eventually (lt_mem_nhds e)]
    with t ht hp
  exact ⟨ht.comp t sm.contDiffAt,hp⟩

theorem Increasing.offset {g : ℝ → ℝ} {S : Set ℝ} (h : Increasing g S) (r : ℝ) :
    Increasing (fun t => g t + r) S := by
  intro x hx
  filter_upwards [h x hx] with t ht
  exact ⟨ht.1.add contDiffAt_const,by rw [deriv_add_const]; exact ht.2⟩

theorem Param.reverse (M : Param W) :
    ∃ N : Param W, ∀ t, N.d (circlePoint (-t)) = M.d (circlePoint t) := by
  let R := (plane.symm.trans Complex.conjLIE).trans plane
  let r : Disk 2 → Disk 2 := fun z => ⟨R z.val,by rw [R.norm_map]; exact z.property⟩
  have rr : Function.Involutive r := by
    intro z
    apply Subtype.ext
    change plane (Complex.conjLIE (plane.symm
      (plane (Complex.conjLIE (plane.symm z.val))))) = _
    rw [plane.symm_apply_apply]
    have h (x : ℂ) : Complex.conjLIE (Complex.conjLIE x) = x := by simp
    rw [h,plane.apply_symm_apply]
  have cr : Continuous r := (R.continuous.comp continuous_subtype_val).subtype_mk _
  let E : Disk 2 ≃ₜ Disk 2 := ⟨⟨r,r,rr,rr⟩,cr,cr⟩
  refine ⟨⟨E.trans M.d,?_,?_⟩,?_⟩
  · intro z d s p x _
    refine Iff.trans ?_ (M.plots _ d s (r ∘ p) x rfl)
    constructor
    · rintro ⟨U,o,m,F,c,k⟩
      exact ⟨U,o,m,_,R.contDiff.comp_contDiffOn c,k.fun_comp R⟩
    · rintro ⟨U,o,m,F,c,k⟩
      exact ⟨U,o,m,_,R.contDiff.comp_contDiffOn c,(k.fun_comp R).trans
        (Eventually.of_forall fun y => congrArg Subtype.val (rr (p y)))⟩
  · intro z
    change M.d (r z) ∈ boundary W.smooth ↔ _
    rw [M.bd]
    exact (R.norm_map z.val).congr_left
  · intro t
    apply congrArg M.d
    apply Subtype.ext
    change plane (Complex.conjLIE (plane.symm (plane (point (-t))))) = plane (point t)
    rw [plane.symm_apply_apply]
    apply congrArg plane
    rw [point,_root_.Circle.exp_neg,_root_.Circle.coe_inv_eq_conj]
    simp

theorem orient_right (hd : Disks W 1) (ha : framed W a) :
    ∃ (M : Param W) (g : ℝ → ℝ), Tracks M a plus g ∧ RegularArc g ∧
      ∀ t ∈ J, 0 < deriv g t := by
  obtain ⟨M⟩ := param_of_disks hd
  obtain ⟨g,e,h⟩ := lift_foot M ha plus
  rcases h.sign with p|p
  · exact ⟨M,g,e,h,p⟩
  obtain ⟨N,n⟩ := M.reverse
  have en : Tracks N a plus (-g) := fun t ht => (n _).trans (e t ht)
  refine ⟨N,-g,en,en.regular ha ?_,?_⟩
  · intro t ht
    exact (h _ ht).1.mono fun y hy => hy.neg
  · intro t ht
    rw [deriv.neg]
    exact neg_pos.mpr (p t ht)

def alpha := Real.arcsin (3/5)
theorem alpha_pos : 0 < alpha := Real.arcsin_pos.mpr (by norm_num)
theorem alpha_lt : alpha < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
abbrev east := Icc (-alpha) alpha
abbrev west := Icc (Real.pi-alpha) (Real.pi+alpha)
def height (t : ℝ) := 5/3 * Real.sin t

theorem height_east : MapsTo height east J := by
  intro t ht
  have hi := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ t by linarith [alpha_lt,ht.1]) alpha_lt.le ht.2
  have lo := Real.sin_le_sin_of_le_of_le_pi_div_two
    (neg_le_neg alpha_lt.le) (le_trans ht.2 alpha_lt.le) ht.1
  have k : Real.sin alpha = 3/5 := Real.sin_arcsin (by norm_num) (by norm_num)
  rw [Real.sin_neg,k] at lo
  rw [k] at hi
  unfold height
  constructor <;> linarith

theorem height_west : MapsTo height west J := by
  intro t ht
  have h := height_east (show Real.pi-t ∈ east by constructor <;> linarith [ht.1,ht.2])
  simpa only [height, Real.sin_pi_sub] using h

theorem height_deriv (t : ℝ) : deriv height t = 5/3 * Real.cos t :=
  ((Real.hasDerivAt_sin t).const_mul (5/3)).deriv

theorem height_inc (t : ℝ) (ht : t ∈ east) : 0 < deriv height t := by
  rw [height_deriv]
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
    (by constructor <;> linarith [alpha_lt,ht.1,ht.2]))

theorem height_dec (t : ℝ) (ht : t ∈ west) : deriv height t < 0 := by
  have k := height_inc (Real.pi-t) (by constructor <;> linarith [ht.1,ht.2])
  rw [height_deriv,Real.cos_pi_sub] at k
  rw [height_deriv]
  linarith

def westHeight (b : Prop) [Decidable b] (t : ℝ) := if b then height t else -height t

theorem height_sm : ContDiff ℝ ∞ height := contDiff_const.mul Real.contDiff_sin

theorem west_inc {g : ℝ → ℝ} (h : RegularArc g) :
    ∃ b : Prop, ∃ d : Decidable b, Increasing (g ∘ @westHeight b d) west := by
  rcases h.sign with hp|hn
  · refine ⟨False,inferInstance,?_⟩
    change Increasing (g ∘ (-height)) west
    apply Increasing.comp h height_sm.neg
    · intro t ht
      have h' := height_west ht
      change -height t ∈ J
      constructor <;> linarith [h'.1,h'.2]
    · intro t ht
      change 0 < deriv g (-height t) * deriv (-height) t
      rw [deriv.neg]
      have h' := height_west ht
      exact mul_pos (hp _ (show -height t ∈ J by constructor <;> linarith [h'.1,h'.2]))
        (neg_pos.mpr (height_dec _ ht))
  · exact ⟨True,inferInstance,Increasing.comp h height_sm height_west
      (fun t ht => mul_pos_of_neg_of_neg (hn _ (height_west ht)) (height_dec t ht))⟩


theorem west_maps : MapsTo (westHeight b) west J := by
  intro t ht
  have m := height_west ht
  unfold westHeight
  split
  · exact m
  · constructor <;> linarith [m.1,m.2]

theorem unit_angle {t : ℝ} (ht : t ∈ J) : Real.arcsin (3/5*t) ∈ east := by
  unfold east alpha
  rw [← Real.arcsin_neg]
  exact ⟨Real.arcsin_le_arcsin (by linarith [ht.1]),Real.arcsin_le_arcsin (by linarith [ht.2])⟩

theorem east_inverse (y : Disk 1) : footAngle b (plus,y) ∈ east ∧
    footParam (height (footAngle b (plus,y))) = y := by
  have h : plus.val 0 = 1 := rfl
  constructor
  · simpa [footAngle,h] using unit_angle (footParam_inv y).1
  · rw [height,foot_height,h]
    simp only [ite_self]
    convert (footParam_inv y).2 using 2
    ring

theorem west_inverse (y : Disk 1) : footAngle b (minus,y) ∈ west ∧
    footParam (westHeight b (footAngle b (minus,y))) = y := by
  have h : minus.val 0 = -1 := rfl
  constructor
  · have m := (footParam_inv y).1
    have l := unit_angle m
    have k := unit_angle (show -(y.val 0) ∈ J by constructor <;> linarith [m.1,m.2])
    simp only [footAngle,h,show (-1:ℝ) ≠ 1 by norm_num,ite_false]
    split
    · rw [one_mul]
      constructor <;> linarith [l.1,l.2]
    · rw [neg_one_mul,neg_mul,← mul_neg]
      constructor <;> linarith [k.1,k.2]
  · unfold westHeight height
    rw [foot_height,h]
    convert (footParam_inv y).2 using 2
    split <;> ring

theorem circlePoint_add (t : ℝ) (n : ℤ) : circlePoint (t+n*period) = circlePoint t :=
  congrArg rimPoint (_root_.Circle.exp_eq_exp.mpr ⟨n,rfl⟩)

theorem align {f g : ℝ → ℝ} (hf : Increasing f east) (hg : Increasing g west)
    (disj : ∀ t ∈ east, ∀ u ∈ west, circlePoint (f t) ≠ circlePoint (g u)) :
    ∃ k : ℝ → ℝ, Increasing k west ∧
      (∀ t, circlePoint (k t) = circlePoint (g t)) ∧
      f alpha < k (Real.pi-alpha) ∧ k (Real.pi+alpha) < f (-alpha)+period := by
  let x := f (-alpha)
  let p := Real.pi-alpha
  let q := Real.pi+alpha
  let n := -toIcoDiv per x (g p)
  let k := fun t => g t + n*period
  have eq (t) : circlePoint (k t) = circlePoint (g t) := circlePoint_add _ _
  have mem : k p ∈ Ico x (x+period) := by
    have m := toIcoMod_add_toIcoDiv_zsmul per x (g p)
    rw [zsmul_eq_mul] at m
    have e : k p = toIcoMod per x (g p) := by
      unfold k n
      rw [Int.cast_neg]
      linarith
    rw [e]
    exact toIcoMod_mem_Ico _ _ _
  have ck : Increasing k west := hg.offset _
  have pq : p ≤ q := by unfold p q; linarith [alpha_pos]
  have lr : -alpha ≤ alpha := by linarith [alpha_pos]
  refine ⟨k,ck,eq,?_,?_⟩
  · by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc lr hf.cont ⟨mem.1,h⟩
    exact disj t ht p ⟨le_rfl,pq⟩ ((congrArg circlePoint e).trans (eq p))
  · by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc pq ck.cont ⟨mem.2.le,h⟩
    have m : circlePoint (x+period) = circlePoint x := by
      simpa using circlePoint_add x 1
    exact disj _ ⟨le_rfl,lr⟩ t ht (m.symm.trans
      ((congrArg circlePoint e.symm).trans (eq t)))

theorem join_arcs {f g : ℝ → ℝ} (hf : Increasing f east) (hg : Increasing g west)
    (disj : ∀ t ∈ east, ∀ u ∈ west, circlePoint (f t) ≠ circlePoint (g u)) :
    ∃ h, Lift h ∧ (∀ t ∈ east, circlePoint (h t) = circlePoint (f t)) ∧
      ∀ t ∈ west, circlePoint (h t) = circlePoint (g t) := by
  obtain ⟨k,hk,eq,lt,cyc⟩ := align hf hg disj
  have le : -alpha < alpha := by linarith [alpha_pos]
  have lw : Real.pi-alpha < Real.pi+alpha := by linarith [alpha_pos]
  have a1 := hf.mono (left_mem_Icc.mpr le.le) (right_mem_Icc.mpr le.le) le
  have a2 := hk.mono (left_mem_Icc.mpr lw.le) (right_mem_Icc.mpr lw.le) lw
  let A : Fin 2 → ℝ := ![-alpha,Real.pi-alpha]
  let B : Fin 2 → ℝ := ![alpha,Real.pi+alpha]
  let G : Fin 2 → ℝ → ℝ := ![f,k]
  have len : ∀ i, A i < B i := by
    intro i
    fin_cases i
    · exact le
    · exact lw
  have ord : ∀ i j, i < j → B i < A j ∧ G i (B i) < G j (A j) := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact ⟨show alpha < Real.pi-alpha by linarith [alpha_lt],lt⟩
  have wrap : ∀ i j, B i < A j + period ∧ G i (B i) < G j (A j) + period := by
    intro i j
    have u : B i ≤ Real.pi+alpha ∧ G i (B i) ≤ k (Real.pi+alpha) := by
      fin_cases i
      · exact ⟨show alpha ≤ Real.pi+alpha by linarith [Real.pi_pos],(lt.trans a2).le⟩
      · exact ⟨le_rfl,le_rfl⟩
    have v : -alpha ≤ A j ∧ f (-alpha) ≤ G j (A j) := by
      fin_cases j
      · exact ⟨le_rfl,le_rfl⟩
      · exact ⟨show -alpha ≤ Real.pi-alpha by linarith [Real.pi_pos],(a1.trans lt).le⟩
    exact ⟨by unfold period; linarith [u.1,v.1,alpha_lt],by linarith [u.2,v.2]⟩
  have sm : ∀ i, Increasing (G i) (Icc (A i) (B i)) := by
    intro i
    fin_cases i
    · exact hf
    · exact hk
  obtain ⟨h,H,e⟩ := intervals 2 A B G len ord wrap sm
  exact ⟨h,H,fun t ht => congrArg circlePoint (e 0 t ht).eq_of_nhds,
    fun t ht => (congrArg circlePoint (e 1 t ht).eq_of_nhds).trans (eq t)⟩

theorem two_ends (i : Sphere 1) : i = plus ∨ i = minus := by
  rcases signs i with h|h
  · left
    apply Subtype.ext
    ext j
    rw [Subsingleton.elim j 0]
    exact h
  · right
    apply Subtype.ext
    ext j
    rw [Subsingleton.elim j 0]
    exact h

/-- Every framed pair can be put in the indicated angular coordinates
by choosing a smooth disk parametrization, including all endpoint germs. -/
theorem normalize_feet (hd : Disks W 1) (ha : framed W a) :
    ∃ (N : Param W) (b : Prop) (d : Decidable b),
      ∀ p, N.d (circlePoint (@footAngle b d p)) = a p := by
  obtain ⟨M,r,er,hr,pos⟩ := orient_right hd ha
  obtain ⟨l,el,hl⟩ := lift_foot M ha minus
  obtain ⟨b,d,q⟩ := west_inc hl
  let : Decidable b := d
  have u := Increasing.comp hr height_sm height_east
    (fun t ht => mul_pos (pos _ (height_east ht)) (height_inc _ ht))
  have disj : ∀ t ∈ east, ∀ z ∈ west,
      circlePoint ((r ∘ height) t) ≠ circlePoint ((l ∘ westHeight b) z) := by
    intro t ht z hz h
    have k := ha.2.2.1.injective ((er _ (height_east ht)).symm.trans
      ((congrArg M.d h).trans (el _ (west_maps hz))))
    have bad : (1:ℝ) = -1 := congrArg (fun p : Wall 1 1 => p.1.val 0) k
    norm_num at bad
  obtain ⟨h,H,e,w⟩ := join_arcs u q disj
  obtain ⟨N,hn⟩ := M.reparam h H
  refine ⟨N,b,d,?_⟩
  rintro ⟨x,y⟩
  rw [hn]
  rcases two_ends x with rfl|rfl
  · obtain ⟨hy,ey⟩ := east_inverse (b := b) y
    rw [e _ hy,Function.comp_apply,er _ (height_east hy),ey]
  · obtain ⟨hy,ey⟩ := west_inverse (b := b) y
    rw [w _ hy,Function.comp_apply,el _ (west_maps hy),ey]

open Classical in
theorem reduce_standard (model : ∀ (W : Body.{u} 2) (a : Wall 1 1 → W.X)
    (Y : Body.{u} 2), Attachment W Y a → ∀ (N : Param W) (b : Prop) [Decidable b],
    (∀ p, N.d (circlePoint (footAngle b p)) = a p) → HasStrip Y b) :
    classifyDiskBandType.{u} := by
  intro W a Y hd A
  obtain ⟨N,b,d,e⟩ := normalize_feet hd A.foot
  let : Decidable b := d
  obtain ⟨F⟩ := standard_feet N e
  exact of_coordinates A F (model W a Y A N b e)

namespace Corner
open private rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

def fromSum (w q : ℝ) : Plane := ((q+w)/2,(q-w)/2)
theorem fromSum_sub (w q : ℝ) : (fromSum w q).1 - (fromSum w q).2 = w := by
  unfold fromSum; dsimp; ring
theorem fromSum_add (w q : ℝ) : (fromSum w q).1 + (fromSum w q).2 = q := by
  unfold fromSum; dsimp; ring
theorem fromSum_inv (p : Plane) : fromSum (p.1-p.2) (p.1+p.2) = p := by
  apply Prod.ext <;> simp only [fromSum] <;> ring

theorem in_square (r w q : ℝ) : fromSum w q ∈ square r ↔ |w|+|q| < 2*r := by
  change |(q+w)/2| < r ∧ |(q-w)/2| < r ↔ _
  rw [abs_lt,abs_lt]
  rcases le_total 0 w with hw|hw <;> rcases le_total 0 q with hq|hq <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hw,hq] <;> constructor
  all_goals
    · intro h
      first | linarith | constructor <;> constructor <;> linarith

theorem in_angle (w q : ℝ) :
    (0 ≤ (fromSum w q).1 ∨ 0 ≤ (fromSum w q).2) ↔ -|w| ≤ q := by
  change 0 ≤ (q+w)/2 ∨ 0 ≤ (q-w)/2 ↔ _
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw]
    constructor
    · rintro (h|h) <;> linarith
    · intro h; left; linarith
  · rw [abs_of_nonpos hw]
    constructor
    · rintro (h|h) <;> linarith
    · intro h; right; linarith

def Unchanged (r s : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ w q : ℝ, |w|+|q| < 2*r → 2*s ≤ |w|+|q| → (g w ≤ q ↔ -|w| ≤ q)

theorem unchanged {Y : Body.{u} 2} {P : Pushout W Y a} (R : Rounding P) :
    ∃ s : ℝ, R.support < s ∧ s < R.radius ∧ Unchanged R.radius s R.graph := by
  let K := (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
    {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  have : CompactSpace K := isCompact_iff_compactSpace.mp kc
  have sub : K ⊆ HandleData.angle R.radius := by
    rintro p ⟨⟨h,k⟩,e⟩
    exact ⟨⟨(abs_le.mpr h).trans_lt R.small,(abs_le.mpr k).trans_lt R.small⟩,e⟩
  let j := fun p : K => R.change (inclusion sub p)
  have cj : Continuous j := R.change.continuous.comp (continuous_inclusion sub)
  let B := fun p : K => max |(j p).val.1| |(j p).val.2|
  have cb : Continuous B := by unfold B; fun_prop
  have h0 : (0,0) ∈ K :=
    ⟨⟨abs_le.mp (by rw [abs_zero]; exact R.pos.le),
      abs_le.mp (by rw [abs_zero]; exact R.pos.le)⟩,Or.inl le_rfl⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    ⟨(⟨_,h0⟩ : K),mem_univ _⟩ cb.continuousOn
  have hb : B z < R.radius := by
    have subd : R.domain ⊆ square R.radius := by rw [R.shape]; exact fun _ h => h.1
    have h := subd (j z).property
    exact max_lt h.1 h.2
  obtain ⟨s,hs,sr⟩ := exists_between (max_lt R.small hb)
  obtain ⟨ls,bs⟩ := max_lt_iff.mp hs
  refine ⟨s,ls,sr,?_⟩
  intro w q hr hs'
  let p := fromSum w q
  have ip : p ∈ square R.radius := (in_square _ _ _).mpr hr
  have np : p ∉ square s := fun h => not_lt.mpr hs' ((in_square _ _ _).mp h)
  have eq : p ∈ R.domain ↔ 0 ≤ p.1 ∨ 0 ≤ p.2 := by
    constructor
    · intro hp
      let y := R.change.symm ⟨p,hp⟩
      have ey : (R.change y).val = p := congrArg Subtype.val (R.change.apply_symm_apply _)
      by_cases hy : y.val ∈ square R.support
      · have m : y.val ∈ K := ⟨⟨abs_le.mp hy.1.le,abs_le.mp hy.2.le⟩,y.property.2⟩
        have b : max |(R.change y).val.1| |(R.change y).val.2| < s :=
          lt_of_le_of_lt (hz (mem_univ (⟨_,m⟩ : K))) bs
        rw [ey] at b
        exact False.elim (np (max_lt_iff.mp b))
      · rw [← ey,R.fixed y hy]
        exact y.property.2
    · intro he
      let x : HandleData.angle R.radius := ⟨p,ip,he⟩
      have hx : x.val ∉ square R.support :=
        fun h => np ⟨h.1.trans ls,h.2.trans ls⟩
      rw [← show (R.change x).val = p from R.fixed x hx]
      exact (R.change x).property
  rw [R.shape] at eq
  simpa only [mem_ofPred_eq,ip,true_and,p,fromSum_sub,fromSum_add,in_angle] using eq

variable {r s : ℝ} {g : ℝ → ℝ}

theorem Unchanged.bounds (h : Unchanged r s g) (sr : s < r) {w : ℝ}
    (hw : |w| ≤ s) : |w| + |g w| ≤ 2*s := by
  have hi : g w ≤ 2*s-|w| := by
    apply (h w _ ?_ ?_).mpr
    · linarith [abs_nonneg w]
    all_goals rw [abs_of_nonneg (by linarith [abs_nonneg w] : 0 ≤ 2*s-|w|)]; linarith
  have lo : |w|-2*s ≤ g w := by
    by_contra! he
    obtain ⟨q,hm,hq⟩ := exists_between (max_lt he (by linarith : |w|-2*r < |w|-2*s))
    obtain ⟨gq,qr⟩ := max_lt_iff.mp hm
    have e := (h w q ?_ ?_).mp gq.le
    · linarith
    all_goals rw [abs_of_nonpos (by linarith [abs_nonneg w] : q ≤ 0)]; linarith
  have := abs_le.mpr (show -(2*s-|w|) ≤ g w ∧ g w ≤ 2*s-|w| from ⟨by linarith,hi⟩)
  linarith

theorem Unchanged.tail (h : Unchanged r s g) {w : ℝ}
    (hw : s ≤ |w|) (hr : |w| < r) : g w = -|w| := by
  apply le_antisymm
  · exact (h w (-|w|) (by rw [abs_neg,abs_abs]; linarith)
      (by rw [abs_neg,abs_abs]; linarith)).mpr le_rfl
  by_contra! he
  obtain ⟨q,hm,hq⟩ := exists_between (max_lt he (by linarith : |w|-2*r < -|w|))
  obtain ⟨gq,qr⟩ := max_lt_iff.mp hm
  apply (not_le.mpr hq) ((h w q ?_ ?_).mp gq.le)
  all_goals rw [abs_of_nonpos (by linarith [abs_nonneg w] : q ≤ 0)]; linarith

def extendGraph (r : ℝ) (g : ℝ → ℝ) (w : ℝ) := if |w| < r then g w else -|w|

theorem Unchanged.extend_tail (h : Unchanged r s g) {w : ℝ} (hw : s ≤ |w|) :
    extendGraph r g w = -|w| := by
  unfold extendGraph
  split
  · exact h.tail hw ‹_›
  · rfl

theorem Unchanged.extend_smooth (h : Unchanged r s g) (hs : 0 < s)
    (sr : s < r) (sm : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (extendGraph r g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  by_cases hw : |w| < r
  · apply (sm.contDiffAt (x := w)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hw)] with v hv
    exact ite_eq_left hv
  · have k : s < |w| := sr.trans_le (le_of_not_gt hw)
    have e : extendGraph r g =ᶠ[𝓝 w] fun v => -|v| := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds k)] with v hv
      exact h.extend_tail hv.le
    exact (contDiffAt_id.abs (abs_pos.mp (hs.trans k))).neg.congr_of_eventuallyEq e

theorem Unchanged.extend_iff (h : Unchanged r s g) (sr : s < r) {w q : ℝ}
    (hw : |w|+|q| < 2*r) : extendGraph r g w ≤ q ↔ g w ≤ q := by
  unfold extendGraph
  split
  · rfl
  rename_i he
  have a := le_of_not_gt he
  have low : |w|-2*r < q := by linarith [neg_le_abs q]
  have l : -|w| ≤ q := by linarith
  refine iff_of_true l ?_
  obtain ⟨t,ht,tk⟩ := exists_between (lt_min low (by linarith : |w|-2*r < |w|-2*s))
  obtain ⟨tq,ts⟩ := lt_min_iff.mp tk
  have right : g w ≤ t := by
    apply (h w t ?_ ?_).mpr
    · linarith
    · rcases le_total 0 t with u|u
      · rw [abs_of_nonneg u]; linarith [le_abs_self q]
      · rw [abs_of_nonpos u]; linarith
    · linarith [neg_le_abs t]
  exact right.trans tq.le

/-- Lower a graph from C to g by translating the lower part of each vertical line.
There is no slope restriction on either graph. -/
def lower (C g : ℝ → ℝ) (δ w q : ℝ) :=
  q + (C w-g w) * (Real.smoothTransition ((q-C w)/δ) - 1)

variable {C : ℝ → ℝ} {δ : ℝ}

theorem lower_at (C g : ℝ → ℝ) (δ w : ℝ) : lower C g δ w (C w) = g w := by
  simp only [lower,sub_self,zero_div,Real.smoothTransition.zero]
  ring

theorem lower_off (d : 0 < δ) {w q : ℝ} (h : C w + δ ≤ q) :
    lower C g δ w q = q := by
  rw [lower,Real.smoothTransition.one_of_one_le ((le_div_iff₀ d).mpr (by linarith))]
  ring

theorem lower_sm (hc : ContDiff ℝ ∞ C) (hg : ContDiff ℝ ∞ g) (δ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (lower C g δ)) := by
  exact contDiff_snd.add (((hc.comp contDiff_fst).sub (hg.comp contDiff_fst)).mul
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub (hc.comp contDiff_fst)).div_const δ)).sub contDiff_const))

theorem lower_pos (d : 0 < δ) (le : g ≤ C) (w q : ℝ) : 0 < deriv (lower C g δ w) q := by
  let f := fun t : ℝ => (C w-g w) * (Real.smoothTransition ((t-C w)/δ) - 1)
  have m : Monotone f := fun x y e => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right e _) d.le)) _) (sub_nonneg.mpr (le w))
  have sm : ContDiff ℝ ∞ f := contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ)).sub contDiff_const)
  have eq := ((hasDerivAt_id' q).add ((sm.differentiable (by simp) q).hasDerivAt)).deriv
  change deriv (lower C g δ w) q = 1 + deriv f q at eq
  rw [eq]
  exact add_pos_of_pos_of_nonneg zero_lt_one m.deriv_nonneg

theorem lower_onto (d : 0 < δ) (le : g ≤ C) (w : ℝ) :
    Function.Surjective (lower C g δ w) := by
  intro q
  let b := max q (C w+δ)
  have qb : q ≤ b := le_max_left _ _
  have h : lower C g δ w q ≤ q := by
    apply add_le_of_nonpos_right
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le w))
      (sub_nonpos.mpr (Real.smoothTransition.le_one _))
  have c : Continuous (lower C g δ w) := continuous_iff_continuousAt.mpr
    fun t => (differentiableAt_of_deriv_ne_zero (lower_pos d le w t).ne').continuousAt
  obtain ⟨t,_,e⟩ := intermediate_value_Icc qb c.continuousOn
    (show q ∈ Icc _ _ from ⟨h,by rw [lower_off d (le_max_right _ _)]; exact qb⟩)
  exact ⟨t,e⟩

def raiseGraph (C g : ℝ → ℝ) (δ w : ℝ) := Function.invFun (lower C g δ w)

theorem lower_raise (d : 0 < δ) (le : g ≤ C) (w q : ℝ) :
    lower C g δ w (raiseGraph C g δ w q) = q :=
  Function.rightInverse_invFun (lower_onto d le w) _

theorem raise_lower (d : 0 < δ) (le : g ≤ C) (w q : ℝ) :
    raiseGraph C g δ w (lower C g δ w q) = q :=
  Function.leftInverse_invFun (strictMono_of_deriv_pos (lower_pos d le w)).injective _

theorem raise_sm (d : 0 < δ) (le : g ≤ C) (hc : ContDiff ℝ ∞ C) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (raiseGraph C g δ)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let L := fun p : Plane × ℝ => lower C g δ p.1.1 p.2 - p.1.2
  refine rootSmooth (L := L) isOpen_univ (mem_univ _) (sub_eq_zero.mpr
    (lower_raise d le _ _)) ?_ ?_ ?_
  · exact (((lower_sm hc hg δ).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)).contDiffAt
  · unfold L
    dsimp only
    rw [deriv_sub_const]
    exact lower_pos d le _ _
  · filter_upwards with p
    intro y _ hy
    exact (strictMono_of_deriv_pos (lower_pos d le p.1)).injective
      ((lower_raise d le _ _).trans (sub_eq_zero.mp hy).symm)

def slide (C g h : ℝ → ℝ) (δ w q : ℝ) :=
  lower C h δ w (raiseGraph C g δ w q)

variable {h : ℝ → ℝ}

theorem slide_sm (d : 0 < δ) (le : g ≤ C) (hc : ContDiff ℝ ∞ C)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (Function.uncurry (slide C g h δ)) :=
  (lower_sm hc hh δ).comp (contDiff_fst.prodMk (raise_sm d le hc hg))

theorem slide_inv (d : 0 < δ) (lg : g ≤ C) (lh : h ≤ C) (w q : ℝ) :
    slide C h g δ w (slide C g h δ w q) = q := by
  rw [slide,slide,raise_lower d lh,lower_raise d lg]

theorem slide_mono (d : 0 < δ) (lg : g ≤ C) (lh : h ≤ C) (w : ℝ) :
    StrictMono (slide C g h δ w) := by
  intro p q hp
  apply strictMono_of_deriv_pos (lower_pos d lh w)
  apply (strictMono_of_deriv_pos (lower_pos d lg w)).lt_iff_lt.mp
  rwa [lower_raise d lg,lower_raise d lg]

theorem slide_at (d : 0 < δ) (lg : g ≤ C) (w : ℝ) :
    slide C g h δ w (g w) = h w := by
  rw [← lower_at C g δ w,slide,raise_lower d lg,lower_at]

theorem slide_same (d : 0 < δ) (lg : g ≤ C) {w : ℝ} (eq : g w = h w) (q : ℝ) :
    slide C g h δ w q = q := by
  unfold slide
  have k : lower C h δ w = lower C g δ w := by unfold lower; rw [eq]
  rw [k,lower_raise d lg]

theorem slide_off (d : 0 < δ) (lg : g ≤ C) {w q : ℝ} (hi : C w + δ ≤ q) :
    slide C g h δ w q = q := by
  have k := raise_lower d lg w q
  rw [lower_off d hi] at k
  rw [slide,k,lower_off d hi]

/-- In sum and difference coordinates, each vertical fiber of the new
domain is a half-open interval, possibly truncated by the square. -/
def region (r : ℝ) (g : ℝ → ℝ) := {p : Plane | p ∈ square r ∧ g (p.1-p.2) ≤ p.1+p.2}

def vertical (F : ℝ → ℝ → ℝ) (p : Plane) :=
  fromSum (p.1-p.2) (F (p.1-p.2) (p.1+p.2))

theorem vertical_sm {F : ℝ → ℝ → ℝ} (c : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (vertical F) := by
  have w : ContDiff ℝ ∞ (fun p : Plane => p.1-p.2) := contDiff_fst.sub contDiff_snd
  have q := c.comp (w.prodMk (contDiff_fst.add contDiff_snd))
  exact ((q.add w).div_const 2).prodMk ((q.sub w).div_const 2)

theorem vertical_inv (d : 0 < δ) (lg : g ≤ C) (lh : h ≤ C) (p : Plane) :
    vertical (slide C h g δ) (vertical (slide C g h δ) p) = p := by
  unfold vertical
  rw [fromSum_sub,fromSum_add,slide_inv d lg lh,fromSum_inv]

theorem vertical_region (d : 0 < δ) (lg : extendGraph r g ≤ C)
    (lh : extendGraph r h ≤ C) (ug : Unchanged r s g) (uh : Unchanged r s h)
    {t : ℝ} (st : s < t) (tr : t < r)
    (cap : ∀ w, |w| ≤ s → |w| + C w + δ ≤ 2*t)
    (p : Plane) (hp : p ∈ region r g) :
    let T := vertical (slide C (extendGraph r g) (extendGraph r h) δ)
    T p ∈ region r h ∧ (p ∉ square t → T p = p) := by
  let w := p.1-p.2
  let q := p.1+p.2
  have eq : fromSum w q = p := fromSum_inv _
  have ip : |w|+|q| < 2*r := (in_square _ _ _).mp (eq.symm ▸ hp.1)
  have sr := st.trans tr
  let F := slide C (extendGraph r g) (extendGraph r h) δ w
  have m : StrictMono F := slide_mono d lg lh w
  have l : extendGraph r h w ≤ F q := by
    have e : F (extendGraph r g w) = extendGraph r h w := slide_at d lg w
    exact e ▸ m.monotone ((ug.extend_iff sr ip).mpr hp.2)
  have same (hs : s ≤ |w|) : F q = q :=
    slide_same d lg ((ug.extend_tail hs).trans (uh.extend_tail hs).symm) q
  have upper (hs : |w| ≤ s) : F (2*t-|w|) = 2*t-|w| :=
    slide_off d lg (by linarith [cap w hs])
  have bound : |w|+|F q| < 2*r := by
    rcases le_total s |w| with hw|hw
    · rwa [same hw]
    have bot := uh.bounds sr hw
    rw [show extendGraph r h w = h w from ite_eq_left (hw.trans_lt sr)] at l
    rw [← lt_sub_iff_add_lt',abs_lt]
    constructor
    · linarith [neg_le_abs (h w)]
    · rcases le_total q (2*t-|w|) with a|a
      · linarith [m.monotone a,upper hw]
      · have k : F q = q := slide_off d lg (by linarith [cap w hw])
        linarith [le_abs_self q]
  change fromSum w (F q) ∈ region r h ∧ (p ∉ square t → fromSum w (F q) = p)
  refine ⟨⟨(in_square _ _ _).mpr bound,?_⟩,?_⟩
  · rw [fromSum_sub,fromSum_add]
    exact (uh.extend_iff sr bound).mp l
  · intro far
    have k : 2*t ≤ |w|+|q| := le_of_not_gt fun hl => far (eq ▸ (in_square _ _ _).mpr hl)
    suffices F q = q by rw [this,eq]
    rcases le_total s |w| with hw|hw
    · exact same hw
    have bot := ug.bounds sr hw
    have gq : g w ≤ q := hp.2
    apply slide_off d lg
    rcases le_total 0 q with a|a
    · rw [abs_of_nonneg a] at k
      linarith [cap w hw]
    · rw [abs_of_nonpos a] at k
      linarith [neg_le_abs (g w)]

structure Comparison (r t : ℝ) (g h : ℝ → ℝ) where
  F : Plane → Plane
  G : Plane → Plane
  sm : ContDiff ℝ ∞ F
  si : ContDiff ℝ ∞ G
  left : Function.LeftInverse G F
  right : Function.LeftInverse F G
  into : MapsTo F (region r g) (region r h)
  back : MapsTo G (region r h) (region r g)
  fixed : ∀ p ∈ region r g, p ∉ square t → F p = p

theorem compare_graphs (ug : Unchanged r s g) (uh : Unchanged r s h)
    (cg : ContDiff ℝ ∞ g) (ch : ContDiff ℝ ∞ h)
    (hs : 0 < s) {t : ℝ} (st : s < t) (tr : t < r) :
    Nonempty (Comparison r t g h) := by
  let d := t-s
  have hd : 0 < d := sub_pos.mpr st
  obtain ⟨φ,_,_,_,cφ,mφ⟩ := DRound.exists_rounding d hd
  let f := extendGraph r g
  let k := extendGraph r h
  let c := fun w => DRound.smoothMax φ (f w) (k w)
  have cf := ug.extend_smooth hs (st.trans tr) cg
  have ck := uh.extend_smooth hs (st.trans tr) ch
  have cc : ContDiff ℝ ∞ c := cφ.comp (cf.prodMk ck)
  have lf : f ≤ c := fun w => le_trans (le_max_left _ _) (mφ _ _).1
  have lk : k ≤ c := fun w => le_trans (le_max_right _ _) (mφ _ _).1
  have cap (w : ℝ) (hw : |w| ≤ s) : |w| + c w + d ≤ 2*t := by
    have a := ug.bounds (st.trans tr) hw
    have b := uh.bounds (st.trans tr) hw
    have m : max (f w) (k w) ≤ 2*s-|w| := by
      simp only [f,k,extendGraph,ite_eq_left (hw.trans_lt (st.trans tr))]
      exact max_le (by linarith [le_abs_self (g w)]) (by linarith [le_abs_self (h w)])
    have u : c w ≤ max (f w) (k w) + d/2 := (mφ _ _).2.1
    unfold d at *
    linarith
  exact ⟨⟨_,_,vertical_sm (slide_sm hd lf cc cf ck),vertical_sm (slide_sm hd lk cc ck cf),
    vertical_inv hd lf lk,vertical_inv hd lk lf,
    fun p hp => (vertical_region hd lf lk ug uh st tr cap p hp).1,
    fun p hp => (vertical_region hd lk lf uh ug st tr cap p hp).1,
    fun p hp => (vertical_region hd lf lk ug uh st tr cap p hp).2⟩⟩

variable {Y : Body.{u} 2} {P : Pushout W Y a}
variable (R : Rounding P) {t : ℝ} (E : Comparison R.radius t R.graph h)

def move (R : Rounding P) (E : Comparison R.radius t R.graph h) :
    R.domain ≃ₜ region R.radius h := by
  have e : R.domain = region R.radius R.graph := R.shape
  let f : R.domain → region R.radius h := fun p => ⟨E.F p.val,E.into (e.subset p.property)⟩
  let k : region R.radius h → R.domain := fun p => ⟨E.G p.val,e.symm.subset (E.back p.property)⟩
  exact ⟨⟨f,k,fun p => Subtype.ext (E.left _),fun p => Subtype.ext (E.right _)⟩,
    continuous_induced_rng.mpr (E.sm.continuous.comp continuous_subtype_val),
    continuous_induced_rng.mpr (E.si.continuous.comp continuous_subtype_val)⟩

def transport := (Homeomorph.refl (Rim 1 1)).prodCongr (move R E).symm

theorem transport_pair (i : Rim 1 1) (p : R.domain) :
    transport R E (i,move R E p) = (i,p) :=
  Prod.ext rfl ((move R E).symm_apply_apply p)

theorem transport_plots (p) :
    matchesAt (seamPlots 1 1 (region R.radius h)) (seamPlots 1 1 R.domain)
      (transport R E) p := by
  intro d s u x _
  let T := fun (f : Plane → Plane) (v : V 1 × V 1 × Plane) => (v.1,v.2.1,f v.2.2)
  have sm (f : Plane → Plane) (c : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (T f) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (c.comp (contDiff_snd.comp contDiff_snd)))
  constructor
  · rintro ⟨U,o,m,b,k,e⟩
    exact ⟨U,o,m,_,(sm _ E.si).comp_contDiffOn k,e.fun_comp (T E.G)⟩
  · rintro ⟨U,o,m,b,k,e⟩
    exact ⟨U,o,m,_,(sm _ E.sm).comp_contDiffOn k,(e.fun_comp (T E.F)).trans
      (Eventually.of_forall fun y => Prod.ext rfl (Prod.ext rfl (E.right _)))⟩

variable (hs : R.support < t) (ht : t < R.radius) (ch : ContDiff ℝ ∞ h)

def replaceGraph (E : Comparison R.radius t R.graph h)
    (hs : R.support < t) (ht : t < R.radius) (ch : ContDiff ℝ ∞ h) : Rounding P where
  radius := R.radius
  support := t
  pos := R.pos.trans hs
  small := ht
  graph := h
  smooth := ch
  domain := region R.radius h
  shape := rfl
  change := R.change.trans (move R E)
  fixed p hp := by
    have ip : p.val ∉ square R.support := fun k => hp ⟨k.1.trans hs,k.2.trans hs⟩
    have e := R.fixed p ip
    change E.F (R.change p).val = p.val
    rw [e]
    apply E.fixed _ _ hp
    have m : R.domain = region R.radius R.graph := R.shape
    exact e ▸ m.subset (R.change p).property
  chart := R.chart ∘ transport R E
  product := ⟨R.product.1.comp (transport R E).isOpenEmbedding,fun p d s u x he =>
    (transport_plots R E p d s u x he).trans
      (R.product.2 _ d s (transport R E ∘ u) x rfl)⟩
  left := R.left
  right := R.right
  leftProduct := R.leftProduct
  rightProduct := R.rightProduct
  leftFace := R.leftFace
  rightWall := R.rightWall
  rightFree := R.rightFree
  center := R.center
  oldChart p := by
    rw [R.oldChart]
    rw [Function.comp_apply,Homeomorph.trans_apply,transport_pair]
  blockChart p := by
    rw [R.blockChart]
    rw [Function.comp_apply,Homeomorph.trans_apply,transport_pair]

theorem zone_subset : R.zone ⊆ (replaceGraph R E hs ht ch).zone := by
  rintro _ ⟨⟨i,p⟩,hp,rfl⟩
  refine ⟨(i,move R E p),?_,?_⟩
  · change (R.change.symm ((move R E).symm (move R E p))).val ∈ square t
    rw [Homeomorph.symm_apply_apply]
    exact ⟨hp.1.trans hs,hp.2.trans hs⟩
  · change R.chart (i,(move R E).symm (move R E p)) = _
    rw [Homeomorph.symm_apply_apply]

theorem profile_unchanged {e : ℝ} (φ : RoundCompare.Profile e) (he : 0 < e) (es : 2*e ≤ s) :
    Unchanged r s (-φ.f) := by
  intro w q _ far
  change -φ.f w ≤ q ↔ _
  rcases le_total e |w| with hw|hw
  · rw [φ.tail w hw]
  have l := φ.bounds w
  rcases le_total 0 q with hq|hq
  · exact iff_of_true (by linarith [abs_nonneg w,l.1]) (by linarith [abs_nonneg w])
  rw [abs_of_nonpos hq] at far
  exact iff_of_false (by linarith [l.2]) (by linarith)

theorem normalize_rounding (A : Attachment W Y a) (e : ℝ) (he : 0 < e)
    (es : 2*e ≤ A.rounding.support) (φ : RoundCompare.Profile e) :
    ∃ B : Attachment W Y a, B.toPushout = A.toPushout ∧
      B.rounding.graph = -φ.f ∧ B.rounding.radius = A.rounding.radius ∧
      HEq B.rounding.left A.rounding.left ∧ HEq B.rounding.right A.rounding.right := by
  obtain ⟨s,ls,sr,u⟩ := unchanged A.rounding
  obtain ⟨t,st,tr⟩ := exists_between sr
  have v : Unchanged A.rounding.radius s (-φ.f) := profile_unchanged φ he (es.trans ls.le)
  obtain ⟨E⟩ := compare_graphs u v A.rounding.smooth φ.smooth.neg
    (A.rounding.pos.trans ls) st tr
  let B := replaceGraph A.rounding E (ls.trans st) tr φ.smooth.neg
  have sub : A.rounding.zone ⊆ B.zone := zone_subset A.rounding E (ls.trans st) tr φ.smooth.neg
  exact ⟨⟨A.toPushout,A.foot,B,fun x hx => A.original x (mt (@sub _) hx),
    fun p hp => A.added p (mt (@sub _) hp),fun z hz => A.glue z (mt (@sub _) hz)⟩,
    rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩

theorem small_profile (A : Attachment W Y a) (ε : ℝ) (he : 0 < ε) :
    ∃ (B : Attachment W Y a) (e : ℝ) (φ : RoundCompare.Profile e),
      0 < e ∧ e < ε ∧ B.rounding.graph = -φ.f ∧
      B.toPushout = A.toPushout ∧ B.rounding.radius = A.rounding.radius ∧
      HEq B.rounding.left A.rounding.left ∧ HEq B.rounding.right A.rounding.right := by
  obtain ⟨e,ep,es⟩ := exists_between (lt_min he (half_pos A.rounding.pos))
  obtain ⟨f,c,_,hf,_⟩ := DRound.exists_rounding e ep
  let φ : RoundCompare.Profile e := ⟨f,c,fun w => ⟨(hf w).1,(hf w).2.1⟩,
    fun w => (hf w).2.2.1,fun w => (hf w).2.2.2⟩
  obtain ⟨B,hb,eq,rest⟩ := normalize_rounding A e ep
    (by linarith [(lt_min_iff.mp es).2]) φ
  exact ⟨B,e,φ,ep,(lt_min_iff.mp es).1,eq,hb,rest⟩

end Corner

namespace Core
variable {Y : Body.{u} 2} {P : Pushout W Y a}

theorem extend_embedding {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {j : X → Z} (hj : IsOpenEmbedding j) {f : X → X}
    (cf : Continuous f) (inj : Function.Injective f) {K : Set X} (hk : IsCompact K)
    (fixed : ∀ x ∉ K, f x = x) :
    ∃ F : Z → Z, Continuous F ∧ Function.Injective F ∧
      (∀ x, F (j x) = j (f x)) ∧ (∀ z ∉ range j, F z = z) := by
  let F := Function.extend j (j ∘ f) id
  have onj (x : X) : F (j x) = j (f x) := hj.injective.extend_apply _ _ _
  have off (z : Z) (hz : z ∉ range j) : F z = z := Function.extend_apply' _ _ _ hz
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,?_,onj,off⟩
  · intro z
    by_cases hz : z ∈ range j
    · obtain ⟨x,rfl⟩ := hz
      apply hj.continuousAt_iff.mp
      rw [show F ∘ j = j ∘ f from funext onj]
      exact (hj.continuous.comp cf).continuousAt
    · have u : z ∈ (j '' K)ᶜ := fun h => hz (image_subset_range _ _ h)
      apply continuousAt_id.congr
      filter_upwards [(hk.image hj.continuous).isClosed.isOpen_compl.mem_nhds u] with y hy
      by_cases k : y ∈ range j
      · obtain ⟨x,rfl⟩ := k
        exact ((onj x).trans (congrArg j (fixed x (fun h => hy ⟨x,h,rfl⟩)))).symm
      · exact (off _ k).symm
  · intro x y e
    by_cases hx : x ∈ range j
    · obtain ⟨p,rfl⟩ := hx
      rw [onj] at e
      by_cases hy : y ∈ range j
      · obtain ⟨q,rfl⟩ := hy
        rw [onj] at e
        exact congrArg j (inj (hj.injective e))
      · rw [off y hy] at e
        exact False.elim (hy ⟨_,e⟩)
    rw [off x hx] at e
    by_cases hy : y ∈ range j
    · obtain ⟨q,rfl⟩ := hy
      rw [onj] at e
      exact False.elim (hx ⟨_,e.symm⟩)
    rwa [off y hy] at e

def sector (R : Rounding P) : Rim 1 1 × HandleData.angle R.radius → Y.X :=
  fun p => R.chart (p.1,R.change p.2)

theorem sector_open (R : Rounding P) : IsOpenEmbedding (sector R) :=
  R.product.1.comp ((Homeomorph.refl (Rim 1 1)).prodCongr R.change).isOpenEmbedding

theorem compact_part (R : Rounding P) :
    ∃ K : Set (HandleData.angle R.radius), IsCompact K ∧
      ∀ x : HandleData.angle R.radius, x.val ∈ square R.support → x ∈ K := by
  let K := (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
    {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  have sub : K ⊆ HandleData.angle R.radius := by
    rintro p ⟨⟨h,k⟩,e⟩
    exact ⟨⟨(abs_le.mpr h).trans_lt R.small,(abs_le.mpr k).trans_lt R.small⟩,e⟩
  refine ⟨Subtype.val ⁻¹' K,IsInducing.subtypeVal.isCompact_preimage' kc ?_,?_⟩
  · rwa [Subtype.range_val]
  · intro x hx
    exact ⟨⟨abs_le.mp hx.1.le,abs_le.mp hx.2.le⟩,x.property.2⟩

/-- The original angle sits in a rounded epigraph with graph below -|w|.
The map sends pre-rounding points to the same coordinates in the smooth chart. -/
theorem insert_angle (R : Rounding P) (sub : HandleData.angle R.radius ⊆ R.domain) :
    ∃ F : Y.X → Y.X, Continuous F ∧ Function.Injective F ∧
      (∀ i x, F (sector R (i,x)) = R.chart (i,inclusion sub x)) ∧
      (∀ z ∉ R.zone, F z = z) := by
  have := Y.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
  let f : Rim 1 1 × HandleData.angle R.radius → Rim 1 1 × HandleData.angle R.radius :=
    fun p => (p.1,R.change.symm (inclusion sub p.2))
  have cf : Continuous f := continuous_fst.prodMk
    (R.change.symm.continuous.comp ((continuous_inclusion sub).comp continuous_snd))
  have inj : Function.Injective f := by
    intro p q e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have e3 := R.change.symm.injective (show R.change.symm (inclusion sub p.2) =
      R.change.symm (inclusion sub q.2) from e2)
    have e4 := congrArg Subtype.val e3
    exact Prod.ext e1 (Subtype.ext e4)
  have fixed (p : Rim 1 1 × HandleData.angle R.radius) (hp : p.2.val ∉ square R.support) : f p = p := by
    refine Prod.ext rfl ?_
    exact R.change.symm_apply_eq.mpr (Subtype.ext (R.fixed _ hp).symm)
  obtain ⟨K,hk,m⟩ := compact_part R
  obtain ⟨F,c,u,hj,off⟩ := extend_embedding (sector_open R) cf inj (isCompact_univ.prod hk)
    (fun p hp => fixed p fun h => hp ⟨mem_univ _,m _ h⟩)
  refine ⟨F,c,u,?_,?_⟩
  · intro i x
    rw [hj]
    simp only [sector,f,Homeomorph.apply_symm_apply]
  · intro z hz
    by_cases e : z ∈ range (sector R)
    · obtain ⟨p,rfl⟩ := e
      have h : p.2.val ∉ square R.support := by
        intro hp
        apply hz
        refine ⟨(p.1,R.change p.2),?_,rfl⟩
        change (R.change.symm (R.change p.2)).val ∈ square R.support
        rwa [Homeomorph.symm_apply_apply]
      rw [hj,fixed p h]
    exact off z e

theorem profile_inclusion (R : Rounding P) {e : ℝ} (φ : RoundCompare.Profile e)
    (eq : R.graph = -φ.f) : HandleData.angle R.radius ⊆ R.domain := by
  intro p hp
  rw [R.shape]
  refine ⟨hp.1,?_⟩
  have h := (φ.bounds (p.1-p.2)).1
  rw [eq]
  change -φ.f (p.1-p.2) ≤ p.1+p.2
  rcases hp.2 with k|k
  · linarith [le_abs_self (p.1-p.2)]
  · linarith [neg_le_abs (p.1-p.2)]

def lip (R : Rounding P) : Set Y.X :=
  R.chart '' {p | p.2.val.1 < 0 ∧ p.2.val.2 < 0}

structure Pieces (A : Attachment W Y a) where
  i : W.X → Y.X
  j : Handle 1 1 → Y.X
  left : IsEmbedding i
  right : IsEmbedding j
  meet : ∀ x p, i x = j p ↔ ∃ z, a z = x ∧ wall z = p
  cover : range i ∪ range j = (lip A.rounding)ᶜ
  old : ∀ x, A.old x ∉ A.rounding.zone → i x = A.old x
  block : ∀ p, A.block p ∉ A.rounding.zone → j p = A.block p
  diskCoord : ∀ p : Rim 1 1 × leftHalf A.rounding.radius, ∃ q : A.rounding.domain, q.val = p.2.val ∧
    i (A.rounding.left p) = A.rounding.chart (p.1,q)
  bandCoord : ∀ p : Rim 1 1 × quadrant A.rounding.radius, ∃ q : A.rounding.domain, q.val = p.2.val ∧
    j (A.rounding.right p) = A.rounding.chart (p.1,q)

theorem pieces (hd : Disks W 1) (A : Attachment W Y a)
    (sub : HandleData.angle A.rounding.radius ⊆ A.rounding.domain) :
    Nonempty (Pieces A) := by
  let R := A.rounding
  obtain ⟨F,c,inj,onC,off⟩ := insert_angle A.rounding sub
  have := Y.smooth.topologicalManifold.hausdorff
  have disk : CompactSpace (Disk 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 2) 1
  have interval : CompactSpace (Disk 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V 1) 1
  obtain ⟨M⟩ := param_of_disks hd
  have := M.d.surjective.compactSpace M.d.continuous
  refine ⟨⟨F ∘ A.old,F ∘ A.block,
    ((c.comp A.oldEmb.continuous).isClosedEmbedding (inj.comp A.oldEmb.injective)).isEmbedding,
    ((c.comp A.blockEmb.continuous).isClosedEmbedding (inj.comp A.blockEmb.injective)).isEmbedding,
    fun x p => inj.eq_iff.trans (A.meet x p),?_,fun _ => off _,fun _ => off _,?_,?_⟩⟩
  · have e : range (F ∘ A.old) ∪ range (F ∘ A.block) = range F := by
      apply Subset.antisymm (union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _))
      rintro _ ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := A.quotientMap.surjective y
      cases x with
      | inl x => exact Or.inl ⟨x,rfl⟩
      | inr x => exact Or.inr ⟨x,rfl⟩
    rw [e]
    ext z
    constructor
    · rintro ⟨y,rfl⟩ ⟨⟨i,q⟩,hq,eq⟩
      by_cases hy : y ∈ R.zone
      · obtain ⟨⟨k,t⟩,_,rfl⟩ := hy
        have h := onC k (A.rounding.change.symm t)
        simp only [sector,Homeomorph.apply_symm_apply] at h
        have he := R.product.1.injective (eq.trans h)
        have hq' : q = inclusion sub (A.rounding.change.symm t) := congrArg Prod.snd he
        have mem : q.val ∈ HandleData.angle R.radius := by
          rw [hq']
          exact (R.change.symm t).property
        exact mem.2.elim (not_le.mpr hq.1) (not_le.mpr hq.2)
      · rw [off y hy] at eq
        have hm : (R.change.symm q).val ∉ square R.support :=
          fun m => hy ⟨(i,q),m,eq⟩
        have h := R.fixed (R.change.symm q) hm
        rw [Homeomorph.apply_symm_apply] at h
        have mem : q.val ∈ HandleData.angle R.radius := h.symm ▸ (R.change.symm q).property
        exact mem.2.elim (not_le.mpr hq.1) (not_le.mpr hq.2)
    · intro hz
      by_cases hy : z ∈ R.zone
      · obtain ⟨⟨i,q⟩,_,rfl⟩ := hy
        have hs : q.val ∈ square R.radius := by
          have k : R.domain ⊆ square R.radius := by rw [R.shape]; exact fun _ h => h.1
          exact k q.property
        have he : 0 ≤ q.val.1 ∨ 0 ≤ q.val.2 := by
          by_contra! hn
          exact hz ⟨(i,q),hn,rfl⟩
        exact ⟨_,onC i ⟨q.val,hs,he⟩⟩
      · exact ⟨z,off _ hy⟩
  · intro p
    let x : HandleData.angle R.radius := ⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩
    refine ⟨inclusion sub x,rfl,?_⟩
    rw [Function.comp_apply,A.rounding.oldChart]
    exact onC _ x
  · intro p
    let x : HandleData.angle R.radius := ⟨p.2.val,p.2.property.1,Or.inr p.2.property.2.2⟩
    refine ⟨inclusion sub x,rfl,?_⟩
    rw [Function.comp_apply,A.rounding.blockChart]
    exact onC _ x

theorem Param_disks (N : Param W) : Disks W 1 := by
  refine ⟨(Homeomorph.uniqueProd (Fin 1) (Disk 2)).trans N.d,?_,?_⟩
  · exact fun i p => N.plots p
  · exact fun i p => N.bd p

theorem reduce_pieces (model : ∀ (W : Body.{u} 2) (a : Wall 1 1 → W.X)
    (Y : Body.{u} 2) (A : Attachment W Y a) (N : Param W) (b : Prop) [Decidable b],
    (∀ p, N.d (circlePoint (footAngle b p)) = a p) →
    ∀ (e : ℝ) (φ : RoundCompare.Profile e), 0 < e → 2*e < A.rounding.radius →
    A.rounding.graph = -φ.f → Pieces A → HasStrip Y b) :
    classifyDiskBandType.{u} := by
  apply reduce_standard
  intro W a Y A N b d h
  obtain ⟨B,e,φ,ep,es,graph,_,eq,_⟩ :=
    Corner.small_profile A _ (half_pos (A.rounding.pos.trans A.rounding.small))
  obtain ⟨D⟩ := pieces (Param_disks N) B (profile_inclusion B.rounding φ graph)
  exact model W a Y B N b h e φ ep (by rw [eq]; linarith) graph D

section Plots
variable {X : Type*} [TopologicalSpace X] {U : Type*} [TopologicalSpace U]

def Good (P : Plots X) : Prop :=
  (∀ {d} {s : Set (Euclidean d)} {f : s → X} {x : s}, P s f x → ContinuousAt f x) ∧
  ∀ {d} {s : Set (Euclidean d)} {f g : s → X} {x : s}, f =ᶠ[𝓝 x] g → (P s f x ↔ P s g x)

theorem body_good (W : Body.{u} 2) : Good (charts W.smooth) :=
  ⟨fun h => h.1,fun e => DGlue.chartsCongr W.smooth e⟩

theorem band_good : Good (handlePlots 1 1) := by
  constructor
  · intro d s f x h
    obtain ⟨V,o,m,g,c,k⟩ := h
    have e := ((c.continuousOn.continuousAt (o.mem_nhds m)).comp
      (continuous_subtype_val.continuousAt (x := x))).congr k
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr e.fst).prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr e.snd)
  · intro d s f g x e
    constructor
    · rintro ⟨V,o,m,F,c,k⟩
      exact ⟨V,o,m,F,c,k.trans (e.fun_comp _)⟩
    · rintro ⟨V,o,m,F,c,k⟩
      exact ⟨V,o,m,F,c,k.trans (e.symm.fun_comp _)⟩

theorem pull_match {i : X → Y.X} (hi : IsEmbedding i)
    {Q : Plots X} (hq : Good Q) {B : Plots U} {l : U → X}
    (hl : openProduct B Q l)
    (hm : ∀ p, matchesAt B (charts Y.smooth) (i ∘ l) p)
    (p : U) : matchesAt Q (charts Y.smooth) i (l p) := by
  intro d s f x hx
  by_cases c : ContinuousAt f x
  · let : Nonempty U := ⟨p⟩
    let g := Function.invFun l ∘ f
    have eg : l ∘ g =ᶠ[𝓝 x] f :=
      (c.eventually (hl.1.isOpen_range.eventually_mem ⟨p,hx.symm⟩)).mono
        fun _ h => Function.invFun_eq h
    exact (hq.2 eg).symm.trans (((hl.2 _ d s g x rfl).symm.trans
      (hm _ d s g x rfl)).trans (DGlue.chartsCongr Y.smooth (eg.fun_comp i)))
  · exact iff_of_false (fun h => c (hq.1 h)) (fun h => c (hi.isInducing.continuousAt_iff.mpr h.1))

theorem sector_match {D : Set Plane} {R : Rounding P}
    {i : X → Y.X} (hi : IsEmbedding i)
    {Q : Plots X} (hq : Good Q) {l : Rim 1 1 × D → X}
    (hl : openProduct (seamPlots 1 1 D) Q l)
    (hm : ∀ p : Rim 1 1 × D, ∃ q : R.domain, q.val = p.2.val ∧ i (l p) = R.chart (p.1,q))
    (p) : matchesAt Q (charts Y.smooth) i (l p) := by
  choose v hv he using hm
  let r := fun z : Rim 1 1 × D => (z.1,v z)
  apply pull_match hi hq hl _ p
  intro u d s f x _
  rw [show i ∘ l = R.chart ∘ r from funext he]
  refine Iff.trans ?_ (R.product.2 _ d s (r ∘ f) x rfl)
  unfold seamPlots ambient
  simp only [Function.comp_def,r,hv]

variable {A : Attachment W Y a}

theorem Pieces.match_disk (D : Pieces A) (p) :
    matchesAt (charts W.smooth) (charts Y.smooth) D.i (A.rounding.left p) :=
  sector_match D.left (body_good W) A.rounding.leftProduct (R := A.rounding) D.diskCoord p

theorem Pieces.match_band (D : Pieces A) (p) :
    matchesAt (handlePlots 1 1) (charts Y.smooth) D.j (A.rounding.right p) :=
  sector_match D.right band_good A.rounding.rightProduct (R := A.rounding) D.bandCoord p
end Plots

theorem signed_match {z : Wall 1 1} (hs : signedPatch P z) :
    matchesAt (charts W.smooth) (charts Y.smooth) P.old (a z) ∧
    matchesAt (handlePlots 1 1) (charts Y.smooth) P.block (wall z) := by
  obtain ⟨U,r,o,hz,hr,_,j,l,h,hj,hl,hh,zero,patch⟩ := hs
  let p : U × Ico (0:ℝ) r := (⟨z,hz⟩,⟨0,le_rfl,hr⟩)
  have el : l p = a z := (zero p rfl).1
  have eh : h p = wall z := (zero p rfl).2
  let pos : Ico (0:ℝ) r → Ioo (-r) r := fun y =>
    ⟨y.val,(neg_lt_zero.mpr hr).trans_le y.property.1,y.property.2⟩
  let neg : Ico (0:ℝ) r → Ioo (-r) r := fun y =>
    ⟨-y.val,neg_lt_neg y.property.2,(neg_nonpos.mpr y.property.1).trans_lt hr⟩
  rw [← el,← eh]
  constructor
  · apply pull_match P.oldEmb (body_good W) hl _ p
    intro v d s f x _
    let g : s → Band U r := fun y => ((f y).1,pos (f y).2)
    rw [show (P.old ∘ l) ∘ f = j ∘ g from funext fun y =>
      (patch (f y) (pos (f y).2) rfl).1.symm]
    exact hj.2 _ d s g x rfl
  · apply pull_match P.blockEmb band_good hh _ p
    intro v d s f x _
    let g : s → Band U r := fun y => ((f y).1,neg (f y).2)
    have e : (P.block ∘ h) ∘ f = j ∘ g :=
      funext fun y => ((patch (f y) (pos (f y).2) rfl).2 (neg (f y).2) rfl).symm
    rw [e]
    refine Iff.trans ?_ (hj.2 _ d s g x rfl)
    let T := fun w : V 1 × V 1 × ℝ => (w.1,w.2.1,-w.2.2)
    have sm : ContDiff ℝ ∞ T := contDiff_fst.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd).neg)
    constructor
    · rintro ⟨V,o,m,F,c,k⟩
      exact ⟨V,o,m,_,sm.comp_contDiffOn c,k.fun_comp T⟩
    · rintro ⟨V,o,m,F,c,k⟩
      exact ⟨V,o,m,_,sm.comp_contDiffOn c,(k.fun_comp T).trans
        (Eventually.of_forall fun y => Prod.ext rfl (Prod.ext rfl (neg_neg _)))⟩

theorem off_chart (R : Rounding P) {y : Y.X} (hy : y ∉ range (sector R)) :
    ∀ᶠ z in 𝓝 y, z ∉ R.zone := by
  have := Y.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere 1) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 1) 1
  obtain ⟨K,hk,m⟩ := compact_part R
  have c := ((isCompact_univ.prod hk).image (sector_open R).continuous).isClosed
  filter_upwards [c.isOpen_compl.mem_nhds (show y ∈ (sector R '' (univ ×ˢ K))ᶜ from
    fun h => hy (image_subset_range _ _ h))] with z hz
  rintro ⟨⟨i,t⟩,ht,rfl⟩
  apply hz
  exact ⟨(i,R.change.symm t),⟨mem_univ _,m _ ht⟩,by simp [sector]⟩

variable {A : Attachment W Y a}

theorem in_left {x} (hx : A.old x ∈ range (sector A.rounding)) :
    x ∈ range A.rounding.left := by
  obtain ⟨⟨i,t⟩,ht⟩ := hx
  by_cases hu : 0 ≤ t.val.1
  · let u : leftHalf A.rounding.radius := ⟨t.val,t.property.1,hu⟩
    exact ⟨(i,u),A.oldEmb.injective ((A.rounding.oldChart (i,u)).trans ht)⟩
  have hv := t.property.2.resolve_left hu
  let v : quadrant A.rounding.radius := ⟨t.val,t.property.1,(le_of_not_ge hu),hv⟩
  have e := (A.rounding.blockChart (i,v)).trans ht
  obtain ⟨z,_,he⟩ := (A.meet _ _).mp e.symm
  exact False.elim (hu ((A.rounding.rightWall (i,v)).mp ⟨z,he⟩).ge)

theorem not_wall_eventually (p : Handle 1 1) :
    ¬ (∀ᶠ z in 𝓝 p, z ∈ range (@wall 1 1)) := by
  intro h
  obtain ⟨z,hz⟩ := h.self_of_nhds
  subst p
  let t := z.1.val 0
  have cf : Continuous (fun r => (footParam r,z.2)) :=
    footParam_cont.prodMk continuous_const
  have fp : (footParam t,z.2) = wall z := Prod.ext (footParam_inv (wall z).1).2 rfl
  have ev : ∀ᶠ r in 𝓝 t, (footParam r,z.2) ∈ range (@wall 1 1) := by
    apply (cf.continuousAt (x := t)).eventually
    dsimp only
    rw [fp]
    exact h
  have avoid : ∀ᶠ r in 𝓝 t, r ∉ Ioo (-1:ℝ) 1 := by
    filter_upwards [ev] with r hr
    intro hri
    obtain ⟨w,hw⟩ := hr
    have e : w.1.val 0 = (footParam r).val 0 :=
      congrArg (fun u : Handle 1 1 => u.1.val 0) hw
    rw [footParam_coord (Ioo_subset_Icc_self hri)] at e
    rcases signs w.1 with k|k <;> linarith [hri.1,hri.2]
  have cl : t ∈ closure (Ioo (-1:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact (footParam_inv (wall z).1).1
  exact (mem_closure_iff_frequently.mp cl) avoid

theorem in_right {p} (hp : A.block p ∈ range (sector A.rounding)) :
    p ∈ range A.rounding.right := by
  obtain ⟨⟨i,t⟩,ht⟩ := hp
  by_cases h : t.val.1 ≤ 0 ∧ 0 ≤ t.val.2
  · let v : quadrant A.rounding.radius := ⟨t.val,t.property.1,h⟩
    exact ⟨(i,v),A.blockEmb.injective ((A.rounding.blockChart (i,v)).trans ht)⟩
  let D := {v : Rim 1 1 × HandleData.angle A.rounding.radius |
    0 < v.2.val.1 ∨ v.2.val.2 < 0}
  have o : IsOpen D := by
    have m : Continuous (fun v : Rim 1 1 × HandleData.angle A.rounding.radius => v.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) m.fst).union
      (isOpen_lt m.snd (continuous_const (y := (0 : ℝ))))
  have m : (i,t) ∈ D := by
    change 0 < t.val.1 ∨ t.val.2 < 0
    by_contra! k
    exact h k
  have v := (sector_open A.rounding).isOpenMap D o
  apply False.elim
  apply not_wall_eventually p
  filter_upwards [A.blockEmb.continuous.continuousAt.eventually
    (v.eventually_mem ⟨(i,t),m,ht⟩)] with q hq
  obtain ⟨⟨k,u⟩,hu,e⟩ := hq
  have l : 0 ≤ u.val.1 := by
    rcases hu with l|l
    · exact l.le
    · exact u.property.2.resolve_right (not_le.mpr l)
  let b : leftHalf A.rounding.radius := ⟨u.val,u.property.1,l⟩
  obtain ⟨z,_,ez⟩ := (A.meet _ _).mp ((A.rounding.oldChart (k,b)).trans e)
  exact ⟨z,ez⟩

theorem off_match {X : Type*} [TopologicalSpace X] {Q : Plots X} (hq : Good Q)
    {i j : X → Y.X} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (R : Rounding P) (off : ∀ z, j z ∉ R.zone → i z = j z) {x : X}
    (hx : j x ∉ range (sector R))
    (h : matchesAt Q (charts Y.smooth) j x) : matchesAt Q (charts Y.smooth) i x := by
  intro d s f z e
  by_cases cf : ContinuousAt f z
  · have k : ∀ᶠ w in 𝓝 z, (j ∘ f) w ∉ R.zone :=
      (hj.continuous.continuousAt.comp cf).eventually
        (off_chart R (show j (f z) ∉ range (sector R) by rw [e]; exact hx))
    exact (h d s f z e).trans (DGlue.chartsCongr Y.smooth
      (k.mono fun w hw => (off (f w) hw).symm))
  · exact iff_of_false (fun h => cf (hq.1 h)) (fun h => cf (hi.isInducing.continuousAt_iff.mpr h.1))

theorem Pieces.disk_plots (D : Pieces A) (x : W.X) :
    matchesAt (charts W.smooth) (charts Y.smooth) D.i x := by
  by_cases hx : A.old x ∈ range (sector A.rounding)
  · obtain ⟨p,rfl⟩ := in_left hx
    exact D.match_disk p
  have off := (off_chart A.rounding hx).self_of_nhds
  apply off_match (body_good W) D.left A.oldEmb A.rounding D.old hx
  by_cases e : x ∈ range a
  · obtain ⟨z,rfl⟩ := e
    exact (signed_match (A.glue z off)).1
  exact A.original x off e

theorem Pieces.band_plots (D : Pieces A) (p : Handle 1 1) :
    matchesAt (handlePlots 1 1) (charts Y.smooth) D.j p := by
  by_cases hp : A.block p ∈ range (sector A.rounding)
  · obtain ⟨v,rfl⟩ := in_right hp
    exact D.match_band v
  have off := (off_chart A.rounding hp).self_of_nhds
  apply off_match band_good D.right A.blockEmb A.rounding D.block hp
  by_cases e : p ∈ range wall
  · obtain ⟨z,rfl⟩ := e
    have eq := (A.meet _ _).mpr ⟨z,rfl,rfl⟩
    exact (signed_match (A.glue z (eq.symm ▸ off))).2
  exact A.added p off e

end Core

/-- The two angular arcs give the Cartesian attaching maps, including the
choice of transverse sign on the left arc. -/
theorem circlePoint_footAngle (b : Prop) [Decidable b] (z : Wall 1 1) :
    circlePoint (footAngle b z) = Fitting.standard b z := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change (circlePoint (footAngle b z)).val 0 =
      z.1.val 0 * Real.sqrt (1 - Fitting.c^2 * (z.2.val 0)^2)
    rw [circle_re]
    let t := Fitting.σ b (z.1.val 0) * Fitting.c * z.2.val 0
    have hc : Real.cos (Real.arcsin t) =
        Real.sqrt (1 - Fitting.c^2 * (z.2.val 0)^2) := by
      unfold t
      rw [Real.cos_arcsin, mul_pow, mul_pow, Fitting.σ_sq, one_mul]
    change Real.cos (if z.1.val 0 = 1 then Real.arcsin t else Real.pi - Real.arcsin t) = _
    split
    · rw [hc, ‹z.1.val 0 = 1›, one_mul]
    · rw [Real.cos_pi_sub, hc, (signs z.1).resolve_left ‹_›, neg_one_mul]
  · exact (circle_im _).trans (foot_height (b := b) z.1 z.2)

/-- Fitting uses the original side charts. Changing the rounded graph
while preserving these charts leaves the fitted coordinates valid. -/
theorem fitted_of_same_charts {Y : Body.{u} 2} {A B : Attachment W Y a}
    {ρ : ℝ} {d : Disk 2 ≃ₜ W.X} {k : Handle 1 1 ≃ₜ Handle 1 1}
    (H : Fitting.Fitted A b ρ d k) (hr : B.rounding.radius = A.rounding.radius)
    (hl : HEq B.rounding.left A.rounding.left) (hk : HEq B.rounding.right A.rounding.right) :
    Fitting.Fitted B b ρ d k := by
  refine ⟨H.disk, H.band, H.walls, H.free, H.meet, ?_, ?_⟩
  · generalize B.rounding.left = l at hl ⊢
    revert l
    rw [hr]
    intro l he
    rw [eq_of_heq he]
    exact H.left
  · generalize B.rounding.right = r at hk ⊢
    revert r
    rw [hr]
    intro r he
    rw [eq_of_heq he]
    exact H.right

theorem Core.Pieces.coreMaps {Y : Body.{u} 2} {A : Attachment W Y a} (D : Core.Pieces A) :
    Seams.CoreMaps A D.i D.j :=
  ⟨D.left, D.right, D.meet, D.cover, D.diskCoord, D.bandCoord, D.disk_plots, D.band_plots⟩

end JointTopology.Bands.DiskBand

namespace JointTopology.Bands
open DiskBand
universe u

/-- Disk with a single band (TOP02-5.10-A2, before capping). Fit the
corners first, so the normalized rounding can be chosen inside them. -/
theorem classifyDiskBand_conditional
    (fitCorners : Fitting.fitCornersType.{u})
    (pasteTile : Planar.pasteTileType.{u})
    (fitSeams : Seams.fitSeamsType.{u}) :
    classifyDiskBandType.{u} := by
  apply reduce_standard
  intro W a Y A N b inst h
  have hs : ∀ z, N.d (Fitting.standard b z) = a z := by
    intro z
    rw [← circlePoint_footAngle, h]
  obtain ⟨ρ, hρ, hsmall, d, k, fit⟩ :=
    fitCorners W Y a A b N.d ⟨N.plots, N.bd⟩ hs
  obtain ⟨B, e, φ, he, heρ, graph, _, radius, left, right⟩ :=
    Corner.small_profile A (ρ/100) (by positivity)
  have small : ρ < min B.rounding.radius (1/100) := by rw [radius]; exact hsmall
  have fitB := fitted_of_same_charts (B := B) fit radius left right
  obtain ⟨D⟩ := Core.pieces (Core.Param_disks N) B
    (Core.profile_inclusion B.rounding φ graph)
  obtain ⟨d', k', fit', cross⟩ := fitSeams W Y a B b ρ hρ small d k fitB
    e φ he heρ graph D.i D.j D.coreMaps
  have tile := pasteTile W Y a B b ρ hρ small e φ he heρ graph D.i D.j D.coreMaps
    d' k' fit' cross
  have he' : e < 1/100 := by linarith [(lt_min_iff.mp small).2]
  exact Planar.coverOfTile he he' tile

end JointTopology.Bands

universe v8_closure_e68effacd739a396_u0
theorem _root_.«JointTopology».«Bands».«classifyDiskBand» : _root_.«JointTopology».«Bands».«classifyDiskBandType».{v8_closure_e68effacd739a396_u0} :=
  @_root_.«JointTopology».«Bands».«classifyDiskBand_conditional».{v8_closure_e68effacd739a396_u0} (@_root_.«JointTopology».«Bands».«Fitting».«fitCorners».{v8_closure_e68effacd739a396_u0}) (@_root_.«JointTopology».«Bands».«Planar».«pasteTile».{v8_closure_e68effacd739a396_u0}) (@_root_.«JointTopology».«Bands».«Seams».«fitSeams».{v8_closure_e68effacd739a396_u0})
