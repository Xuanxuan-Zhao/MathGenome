import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

noncomputable section
namespace JointTopology.Bands.Annulus.Planar
open Set Filter Topology HandleData Cap.Polar
open scoped ContDiff
universe u

variable {F : Action}

private theorem shift (F : Action) (z : ℂ) (a b : ℝ) :
    F (a-b) (F b z) = F a z := by rw [← F.map_add, sub_add_cancel]

private theorem low (e : Ends F) {z : ℂ} {a b : ℝ} (h : (F b z).im ≤ 0) (l : a ≤ b) :
    (F a z).im = (F b z).im + (a-b) := by
  have H := e (F b z) (a-b) (.inl ⟨by linarith, by linarith⟩)
  rw [shift] at H
  simpa using congrArg Complex.im H

private theorem high (e : Ends F) {z : ℂ} {a b : ℝ} (h : 1 ≤ (F b z).im) (l : b ≤ a) :
    (F a z).im = (F b z).im + (a-b) := by
  have H := e (F b z) (a-b) (.inr ⟨by linarith, by linarith⟩)
  rw [shift] at H
  simpa using congrArg Complex.im H

private theorem uniqueTop (e : Ends F) {z : ℂ} {a b : ℝ}
    (ha : (F a z).im = 1) (hb : (F b z).im = 1) : a = b := by
  rcases le_total a b with h|h
  · linarith [high e ha.ge h]
  · linarith [high e hb.ge h]

private theorem arrival (e : Ends F) (p : Passes F) (x : ℝ) :
    ∃ t : ℝ, (F t x).im = 1 := by
  obtain ⟨a,_,ha⟩ := (p x (by simp) (by simp)).1
  refine ⟨(1 - (F a x).im) + a, ?_⟩
  rw [F.map_add, e _ _ (.inr ⟨by linarith, by linarith⟩)]
  simp

private abbrev Cyl := Sphere 2 × unitInterval
variable {T : Body.{u} 2} {f : Cyl ≃ₜ T.X}

private structure Times (F : Action) where
  ends : Ends F
  deck : Deck F
  passes : Passes F
  τ : ℝ → ℝ
  top : ∀ x : ℝ, (F (τ x) x).im = 1

namespace Times
variable (A : Times F)
private theorem pos (x : ℝ) : 0 < A.τ x := by
  by_contra! h
  have H := high A.ends (A.top x).ge h
  rw [F.map_zero_apply, Complex.ofReal_im] at H
  linarith [A.top x]

private theorem periodic (x : ℝ) (n : ℤ) : A.τ (x+n) = A.τ x := by
  apply uniqueTop A.ends (A.top _)
  rw [Complex.ofReal_add, Complex.ofReal_intCast, A.deck]
  simp [A.top]

private theorem strip (x t : ℝ) :
    (F t x).im ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc 0 (A.τ x) := by
  have z : (F 0 x).im = 0 := by simp
  have u := A.top x
  constructor
  · rintro ⟨a,b⟩
    constructor
    · by_contra! h
      linarith [low A.ends z.le h.le]
    · by_contra! h
      linarith [high A.ends u.ge h.le]
  · rintro ⟨a,b⟩
    constructor
    · by_contra! h
      linarith [low A.ends h.le a]
    · by_contra! h
      linarith [high A.ends h.le b]



private theorem near (x : ℝ) :
    ∃ b : ℝ, ∀ᶠ y : ℝ in 𝓝 x,
      (F b y).im ∈ Ioo (15/16 : ℝ) 1 ∧ A.τ y = b + 1 - (F b y).im := by
  let b := A.τ x - 1/32
  have h := A.top x
  have H := A.ends (F (A.τ x) x) (b - A.τ x)
    (.inr ⟨by linarith, by unfold b; linarith⟩)
  rw [shift] at H
  have hb : (F b x).im ∈ Ioo (15/16 : ℝ) 1 := by
    rw [H]
    simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, h, mem_Ioo]
    unfold b
    constructor <;> linarith
  have c : Continuous (fun y : ℝ => (F b y).im) :=
    Complex.continuous_im.comp ((F.continuous_toFun b).comp Complex.continuous_ofReal)
  refine ⟨b, ?_⟩
  filter_upwards [c.continuousAt.eventually (isOpen_Ioo.eventually_mem hb)] with y hy
  refine ⟨hy, uniqueTop A.ends (A.top _) ?_⟩
  change 15/16 < (F b y).im ∧ (F b y).im < 1 at hy
  rw [show b + 1 - (F b y).im = (1 - (F b y).im) + b by ring, F.map_add,
    A.ends _ _ (.inr ⟨hy.1.le, by linarith⟩)]
  simp

private theorem cont : Continuous A.τ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨b,h⟩ := A.near x
  have c : Continuous (fun y : ℝ => (F b y).im) :=
    Complex.continuous_im.comp ((F.continuous_toFun b).comp Complex.continuous_ofReal)
  exact (continuous_const.sub c).continuousAt.congr (h.mono fun _ hy => hy.2.symm)

end Times


private abbrev k := 2 * Real.pi
private theorem kn : k ≠ 0 := by unfold k; positivity

private def read (z : Sphere 2) := plane.symm z.val
private theorem read_norm (z : Sphere 2) : ‖read z‖ = 1 := by
  rw [read, LinearIsometryEquiv.norm_map, z.property]

private def liftAt (z w : Sphere 2) : ℝ := angle (read z).arg (read w) / k

private theorem section_eq (z w : Sphere 2) : circlePoint (liftAt z w) = w := by
  have h := ray_angle (read z).arg (read w)
  rw [read_norm, Complex.ofReal_one, one_mul] at h
  apply Subtype.ext
  change plane (ray (k * (angle (read z).arg (read w) / k))) = w.val
  rw [mul_div_cancel₀ _ kn, h, read, plane.apply_symm_apply]

private theorem cp_eq (a b : ℝ) :
    circlePoint a = circlePoint b ↔ ∃ n : ℤ, a = b + n := by
  rw [Subtype.ext_iff]
  change plane (ray (k*a)) = plane (ray (k*b)) ↔ _
  rw [plane.injective.eq_iff,ray,ray,Circle.coe_inj, Circle.exp_eq_exp]
  apply exists_congr
  intro n
  constructor
  · intro h
    apply mul_left_cancel₀ kn
    rw [h]
    unfold k
    ring
  · intro h
    rw [h]
    unfold k
    ring

private theorem cp_sm : ContDiff ℝ ∞ (fun x => (circlePoint x).val) :=
  plane.contDiff.comp (ray_smooth.comp (contDiff_const.mul contDiff_id))

private theorem cp_cont : Continuous circlePoint := cp_sm.continuous.subtype_mk _

private def branch (z : Sphere 2) (v : V 2) := angle (read z).arg (plane.symm v) / k
private def domain (z : Sphere 2) :=
  {v : V 2 | plane.symm v / ray (read z).arg ∈ Complex.slitPlane}

private theorem branch_open (z : Sphere 2) : IsOpen (domain z) :=
  Complex.isOpen_slitPlane.preimage (plane.symm.continuous.div_const _)

private theorem branch_mem (z : Sphere 2) : z.val ∈ domain z := by
  have h := ray_arg (read z)
  rw [read_norm, Complex.ofReal_one, one_mul] at h
  change read z / ray (read z).arg ∈ Complex.slitPlane
  have hn := ray_ne (read z).arg
  rw [h] at hn
  rw [h, div_self hn]
  exact Complex.one_mem_slitPlane

private theorem branch_sm (z : Sphere 2) : ContDiffOn ℝ ∞ (branch z) (domain z) := by
  intro v hv
  exact (((angle_smooth (a := (read z).arg) (z := plane.symm v) hv).comp v
    plane.symm.contDiff.contDiffAt).div_const k).contDiffWithinAt

private theorem lift_cont (z : Sphere 2) : ContinuousAt (liftAt z) z :=
  ((branch_sm z).continuousOn.continuousAt ((branch_open z).mem_nhds (branch_mem z))).comp
    continuous_subtype_val.continuousAt

section Plots
variable {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)} {x : s}
  {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {a : s → E} {b : s → G}

private theorem plotCont (ha : ambient id s a x) : ContinuousAt a x := by
  obtain ⟨U,o,m,g,c,h⟩ := ha
  exact ((c.continuousOn.continuousAt (o.mem_nhds m)).comp
    (continuous_subtype_val.continuousAt (x := x))).congr h

private theorem plotMap (ha : ambient id s a x) {g : E → G} {U : Set E}
    (o : IsOpen U) (m : a x ∈ U) (c : ContDiffOn ℝ ∞ g U) :
    ambient id s (g ∘ a) x := by
  obtain ⟨W,p,n,l,t,h⟩ := ha
  have hx : l x.val = a x := h.eq_of_nhds
  refine ⟨W ∩ l ⁻¹' U,t.continuousOn.isOpen_inter_preimage p o,
    ⟨n,show l x.val ∈ U by rwa [hx]⟩,g ∘ l,
    c.comp (t.mono inter_subset_left) (fun _ hy => hy.2),?_⟩
  exact h.mono fun _ hy => congrArg g hy

private theorem plotGlobal (ha : ambient id s a x) {g : E → G} (c : ContDiff ℝ ∞ g) :
    ambient id s (g ∘ a) x := plotMap ha isOpen_univ (mem_univ _) c.contDiffOn

private theorem plotPair (ha : ambient id s a x) (hb : ambient id s b x) :
    ambient id s (fun y => (a y,b y)) x := by
  obtain ⟨U,o,m,g,c,h⟩ := ha
  obtain ⟨W,p,n,l,t,j⟩ := hb
  exact ⟨U ∩ W,o.inter p,⟨m,n⟩,fun y => (g y,l y),
    (c.mono inter_subset_left).prodMk (t.mono inter_subset_right),
    (h.and j).mono fun _ hy => Prod.ext hy.1 hy.2⟩

end Plots



namespace Times
variable (A : Times F)
private def pointAt (x : ℝ) (r : unitInterval) := F (r.val * A.τ x) x

private theorem valid (x : ℝ) (r : unitInterval) :
    (A.pointAt x r).im ∈ Icc (0 : ℝ) 1 :=
  (A.strip _ _).mpr ⟨mul_nonneg r.property.1 (A.pos x).le,
    mul_le_of_le_one_left (A.pos x).le r.property.2⟩

private def run (x : ℝ) (r : unitInterval) : Cyl :=
  (circlePoint (A.pointAt x r).re, ⟨_, A.valid x r⟩)

private theorem run_cont : Continuous (fun p : ℝ × unitInterval => A.run p.1 p.2) := by
  have c : Continuous (fun p : ℝ × unitInterval => A.pointAt p.1 p.2) :=
    F.continuous ((continuous_subtype_val.comp continuous_snd).mul (A.cont.comp continuous_fst))
      (Complex.continuous_ofReal.comp continuous_fst)
  exact (cp_cont.comp (Complex.continuous_re.comp c)).prodMk
    ((Complex.continuous_im.comp c).subtype_mk _)

private theorem translate (x : ℝ) (n : ℤ) (r : unitInterval) :
    A.pointAt (x+n) r = A.pointAt x r + n := by
  rw [pointAt, A.periodic, Complex.ofReal_add, Complex.ofReal_intCast, A.deck]
  rfl

private theorem run_eq {x y : ℝ} (h : circlePoint x = circlePoint y) (r : unitInterval) :
    A.run x r = A.run y r := by
  obtain ⟨n,rfl⟩ := (cp_eq x y).mp h
  apply Prod.ext
  · apply (cp_eq _ _).mpr
    exact ⟨n, by simp [A.translate]⟩
  · apply Subtype.ext
    change (A.pointAt _ _).im = (A.pointAt _ _).im
    simp [A.translate]

private def descend (p : Cyl) := A.run (liftAt p.1 p.1) p.2

private theorem desc (x : ℝ) (r : unitInterval) :
    A.descend (circlePoint x,r) = A.run x r :=
  A.run_eq (section_eq _ _) _

private theorem dc : Continuous A.descend := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have c : ContinuousAt (fun q : Cyl => (liftAt p.1 q.1,q.2)) p :=
    ((lift_cont p.1).comp continuous_fst.continuousAt).prodMk_nhds continuous_snd.continuousAt
  exact (A.run_cont.continuousAt.comp c).congr (Eventually.of_forall fun q =>
    A.run_eq ((section_eq _ _).trans (section_eq _ _).symm) _)

include A in
private theorem uniqueStart {x y t u : ℝ} (h : F t x = F u y) : x = y ∧ t = u := by
  have a : F (-t) (F u y) = x := by rw [← h, ← F.map_add, neg_add_cancel, F.map_zero_apply]
  have b : F (-u) (F u y) = y := by rw [← F.map_add, neg_add_cancel, F.map_zero_apply]
  have ha := congrArg Complex.im a
  have hb := congrArg Complex.im b
  rw [Complex.ofReal_im] at ha hb
  have et : t = u := by
    rcases le_total (-t) (-u) with l|l
    · linarith [low A.ends hb.le l]
    · linarith [low A.ends ha.le l]
  subst t
  exact ⟨Complex.ofReal_injective (a.symm.trans b),rfl⟩

private theorem inj : Function.Injective A.descend := by
  rintro ⟨p,r⟩ ⟨q,s⟩ h
  let x := liftAt p p
  let y := liftAt q q
  change A.run x r = A.run y s at h
  obtain ⟨n,hn⟩ := (cp_eq (A.pointAt x r).re (A.pointAt y s).re).mp (congrArg Prod.fst h)
  have hi : (A.pointAt x r).im = (A.pointAt y s).im :=
    congrArg (fun z : Cyl => z.2.val) h
  have eq : A.pointAt x r = A.pointAt (y+n) s := by
    rw [A.translate]
    exact Complex.ext (by simpa using hn) (by simpa using hi)
  obtain ⟨ex,et⟩ := A.uniqueStart (x := x) (y := y+n)
    (t := r.val * A.τ x) (u := s.val * A.τ (y+n)) eq
  have ep := (cp_eq x y).mpr ⟨n,ex⟩
  rw [ex] at et
  exact Prod.ext ((section_eq p p).symm.trans (ep.trans (section_eq q q)))
    (Subtype.ext (mul_right_cancel₀ (A.pos _).ne' et))


private theorem onto : Function.Surjective A.descend := by
  rintro ⟨p,r⟩
  let z : ℂ := ↑(liftAt p p) + ↑r.val * Complex.I
  have hi : z.im = r.val := by simp [z]
  have hr : z.re = liftAt p p := by simp [z]
  have hz : z.im ∈ Icc (0 : ℝ) 1 := hi.symm ▸ r.property
  obtain ⟨a,_,ha⟩ := (A.passes z hz.1 hz.2).2
  let b := -(F a z).im + a
  have hb : (F b z).im = 0 := by
    unfold b
    rw [F.map_add, A.ends _ _ (.inl ⟨by linarith, by linarith⟩)]
    simp
  let x := (F b z).re
  have ex : (x : ℂ) = F b z := Complex.ext rfl (by simp [hb])
  have eq : F (-b) x = z := by rw [ex, ← F.map_add, neg_add_cancel, F.map_zero_apply]
  have ht := (A.strip x (-b)).mp (by rwa [eq])
  let s : unitInterval := ⟨-b / A.τ x, div_nonneg ht.1 (A.pos x).le,
    (div_le_one (A.pos x)).mpr ht.2⟩
  have hs : A.pointAt x s = z := by
    change F (-b / A.τ x * A.τ x) x = z
    rwa [div_mul_cancel₀ _ (A.pos x).ne']
  refine ⟨(circlePoint x,s),?_⟩
  rw [A.desc]
  apply Prod.ext
  · change circlePoint (A.pointAt x s).re = p
    rw [hs,hr,section_eq]
  · exact Subtype.ext ((congrArg Complex.im hs).trans hi)

private def homeo : Cyl ≃ₜ Cyl := by
  haveI : CompactSpace (Sphere 2) := isCompact_iff_compactSpace.mp (by
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective A.descend ⟨A.inj,A.onto⟩) A.dc

variable {d : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean d)} {x : s}

private theorem timePlot (hf : Collared f) (ht : Tube f F)
    {a : s → ℝ} (ha : ambient id s a x) : ambient id s (A.τ ∘ a) x := by
  classical
  obtain ⟨b,h⟩ := A.near (a x)
  let t := fun y : s => if (F b (a y)).im ∈ Ioo (15/16 : ℝ) 1 then b else 0
  have ht' : t =ᶠ[𝓝 x] fun _ => b :=
    ((plotCont ha).eventually h).mono fun y hy => ite_eq_left hy.1
  have pt : ambient id s t x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => b,contDiffOn_const,ht'.symm⟩
  let g := fun y => (a y,t y)
  have pg : ambient id s g x := plotPair ha pt
  let z := fun y => F (t y) (a y)
  have hz (y : s) : (z y).im ∈ Icc (0 : ℝ) 1 := by
    unfold z t
    split
    · rename_i hy
      exact ⟨by linarith [hy.1],hy.2.le⟩
    · simp
  let q := fun y => (circlePoint (z y).re, (⟨_,hz y⟩ : unitInterval))
  have hq : charts T.smooth s (f ∘ q) x := (ht d s g x hz (plotCont pg)).mp pg
  have hx : 7/8 < (q x).2.val := by
    change 7/8 < (F (t x) (a x)).im
    rw [show t x = b from ht'.eq_of_nhds]
    linarith [h.self_of_nhds.1.1]
  have ph : ambient id s (fun y => (z y).im) x :=
    ((hf (q x) (.inr hx) d s q x rfl).mpr hq).2
  obtain ⟨U,o,m,l,c,j⟩ := plotGlobal ph
    (g := fun v => b + 1 - v) (contDiff_const.sub contDiff_id)
  refine ⟨U,o,m,l,c,j.trans ?_⟩
  filter_upwards [(plotCont ha).eventually h, ht'] with y hy ey
  change b + 1 - (F (t y) (a y)).im = A.τ (a y)
  rw [show t y = b from ey]
  exact hy.2.symm


private theorem test (hf : Collared f) (ht : Tube f F) (p : s → Cyl)
    (c : ContinuousAt p x) :
    pair (ambient Subtype.val) (ambient Subtype.val) s p x ↔
      charts T.smooth s ((A.homeo.trans f) ∘ p) x := by
  let a := fun y => liftAt (p x).1 (p y).1
  let r := fun y => (p y).2.val
  let g := fun y => (a y,r y * A.τ (a y))
  have cf : ContinuousAt (fun y => (p y).1) x := continuous_fst.continuousAt.comp c
  have ca : ContinuousAt a x := (lift_cont (p x).1).comp (f := fun y => (p y).1) cf
  have cr : ContinuousAt r x :=
    continuous_subtype_val.continuousAt.comp (continuous_snd.continuousAt.comp c)
  have cg : ContinuousAt g x := ca.prodMk_nhds (cr.mul (A.cont.continuousAt.comp ca))
  have eq : (A.homeo.trans f) ∘ p = fun y => f (A.run (a y) (p y).2) := by
    funext y
    exact congrArg f (A.run_eq ((section_eq _ _).trans (section_eq _ _).symm) _)
  rw [eq]
  have tube : ambient id s g x ↔ charts T.smooth s (fun y => f (A.run (a y) (p y).2)) x :=
    ht d s g x (fun y => A.valid (a y) (p y).2) cg
  rw [← tube]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hv : ambient id s (fun y => (p y).1.val) x := h₁
    have ha : ambient id s a x :=
      plotMap hv (branch_open _) (branch_mem (p x).1) (branch_sm _)
    have hr : ambient id s r x := h₂
    exact plotPair ha (plotGlobal (plotPair hr (A.timePlot hf ht ha))
      (g := fun v : ℝ × ℝ => v.1 * v.2) (contDiff_fst.mul contDiff_snd))
  · intro hg
    have ha : ambient id s a x := plotGlobal hg (g := Prod.fst) contDiff_fst
    have hb : ambient id s (fun y => r y * A.τ (a y)) x :=
      plotGlobal hg (g := Prod.snd) contDiff_snd
    constructor
    · change ambient id s (fun y => (p y).1.val) x
      have e : (fun y => (p y).1.val) = (fun t => (circlePoint t).val) ∘ a := by
        funext y
        exact congrArg Subtype.val (section_eq _ _).symm
      rw [e]
      exact plotGlobal ha cp_sm
    · change ambient id s r x
      have hp := plotPair hb (A.timePlot hf ht ha)
      have div : ContDiffOn ℝ ∞ (fun v : ℝ × ℝ => v.1 / v.2) {v | 0 < v.2} :=
        contDiffOn_fst.div contDiffOn_snd (fun _ h => ne_of_gt h)
      have h := plotMap hp (isOpen_lt continuous_const continuous_snd) (A.pos (a x)) div
      change ambient id s (fun y => r y * A.τ (a y) / A.τ (a y)) x at h
      simpa only [mul_div_cancel_right₀ _ (A.pos _).ne'] using h

private theorem matchesPlot (hf : Collared f) (ht : Tube f F) (z : Cyl) :
    matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts T.smooth) (A.homeo.trans f) z := by
  intro d s p x _
  constructor
  · intro h
    have c₁ : ContinuousAt (Prod.fst ∘ p) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr
        (plotCont (a := fun y => (p y).1.val) h.1)
    have c₂ : ContinuousAt (Prod.snd ∘ p) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr
        (plotCont (a := fun y => (p y).2.val) h.2)
    exact (A.test hf ht p (c₁.prodMk_nhds c₂)).mp h
  · intro h
    have c : ContinuousAt p x := by
      have hc := (A.homeo.trans f).symm.continuous.continuousAt.comp h.1
      simpa only [← Function.comp_assoc, Homeomorph.symm_comp_self, Function.id_comp] using hc
    exact (A.test hf ht p c).mpr h

end Times

theorem coordinates : coordinatesType.{u} := by
  intro T f F hf hd he hp ht
  choose τ h using arrival he hp
  let A : Times F := ⟨he,hd,hp,τ,h⟩
  exact ⟨A.homeo.trans f,A.matchesPlot hf ht⟩

end JointTopology.Bands.Annulus.Planar

