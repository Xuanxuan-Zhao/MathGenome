import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SModelOrbits
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Surgery.ModelOrbits
open HandleData SurgeryData QuadraticData Set Topology SmoothManifolds Quadratic Filter
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
  {b ε : ℝ} {C : Cobordism L M}
private theorem recoverAll (z : QuadraticData.Plane k q) : recover (coords z) = z := by
  have X : radius (-f z) (r z) = ‖z.1‖ := by
    unfold radius
    rw [neg_sq,discriminant,show (‖z.1‖^2 + ‖z.2‖^2 + -f z)/2 = ‖z.1‖^2 by unfold f;ring,
      Real.sqrt_sq (norm_nonneg _)]
  have Y : radius (f z) (r z) = ‖z.2‖ := by
    unfold radius
    rw [discriminant,show (‖z.1‖^2 + ‖z.2‖^2 + f z)/2 = ‖z.2‖^2 by unfold f;ring,
      Real.sqrt_sq (norm_nonneg _)]
  have idn {n : ℕ} (x : V n) : ‖x‖ • ‖x‖⁻¹ • x = x := by
    by_cases h : x = 0
    · simp [h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x
  simp only [recover,coords,X,Y,idn]

lemma slideDir {z : Plane k q} {t : ℝ} (hz : f z < 0) (ht : t < 0) :
    (coords (slide z t)).1 = (coords z).1 := by
  have hp := big_pos (r_nonneg z) (neg_pos.mpr ht)
  have hx := norm_pos_iff.mpr (neg_ne hz)
  have dir {n : ℕ} (x : V n) {s : ℝ} (hs : 0 < s) :
      ‖s • x‖⁻¹ • s • x = ‖x‖⁻¹ • x := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]
  exact Prod.ext (dir z.1 (div_pos hp hx)) (dir z.2 (div_pos hx hp))

def Good (s v t : ℝ) := 0 < s ∨ ∃ u, regular u v ∧ regular u t

lemma moveCoords {u : Bool} {z : Plane k q} {t : ℝ}
    (hv : regular u (f z)) (ht : regular u t) :
    coords (move u z t) = ((coords z).1,t,r z) := by
  refine Prod.ext ?_ (Prod.ext (move_eq hv ht).1 (move_eq hv ht).2)
  cases u
  · exact slideDir hv ht
  · exact congrArg Prod.swap (slideDir (swap_neg (z := z) hv) (neg_neg_of_pos ht))

lemma Rcoords {z : Plane k q} {t : ℝ} (h : Good (r z) (f z) t) :
    coords (R z t) = ((coords z).1,t,r z) := by
  rcases h with hr|⟨u,hv,ht⟩
  · obtain ⟨hx,hy,_⟩ := recover_coords z hr
    exact coords_recover (⟨_,hx⟩,⟨_,hy⟩) t _ hr
  · unfold R
    rw [← moveCoords hv ht,recoverAll]

lemma Rside (u : Rim k q) {s : ℝ} (hs : 0 < s) (v t : ℝ) :
    R (recover (dirs u,v,s)) t = recover (dirs u,t,s) := by
  change recover ((coords _).1,t,(coords _).2.2) = _
  rw [coords_recover u v s hs]

variable (G : Gluing a b C)
def rad (x : C.W.X) : ℝ := by
  classical
  exact if h : x ∈ range G.inside then r h.choose.val else b

lemma rad_in (z) : rad G (G.inside z) = r z.val := by
  unfold rad
  rw [dite_eq_left (mem_range_self z),G.innerEmb.injective
    (mem_range_self (f := G.inside) z).choose_spec]

lemma rad_out (p) : rad G (G.outside p) = b := by
  unfold rad
  split
  next h =>
    obtain ⟨u,e,_⟩ := (G.meet _ _).mp h.choose_spec
    rw [e]
    exact congrArg (fun v => v.2.2) (coords_recover u _ _ (G.small.1.trans G.small.2))
  next => rfl

def liftTo (x : C.W.X) (t : Time) : C.W.X := by
  classical
  exact if h : x ∈ range G.outside then G.outside (h.choose.1,t)
    else if e : ∃ z v, G.inside z = x ∧ (v : block k q b).val = R z.val t.val then
      G.inside e.choose_spec.choose
    else x
theorem outer (p : complement a × Time) (t : Time) :
    liftTo G (G.outside p) t = G.outside (p.1,t) := by
  unfold liftTo
  rw [dite_eq_left (mem_range_self p)]
  rw [G.outerEmb.injective (mem_range_self (f := G.outside) p).choose_spec]

lemma inner (z v : block k q b) (t : Time) (hv : v.val = R z.val t.val) :
    liftTo G (G.inside z) t = G.inside v := by
  unfold liftTo
  split
  next h =>
    obtain ⟨u,e,hu⟩ := (G.meet z h.choose).mp h.choose_spec.symm
    apply ((G.meet _ _).mpr _).symm
    exact ⟨u,by rw [hv,e,Rside _ (G.small.1.trans G.small.2)],hu⟩
  next =>
    split
    next e =>
      apply congrArg G.inside
      apply Subtype.ext
      rw [e.choose_spec.choose_spec.2,G.innerEmb.injective e.choose_spec.choose_spec.1,hv]
    next e => exact (e ⟨z,v,rfl,hv⟩).elim

lemma seam (p : Side k q G.width) (t : Time) :
    liftTo G (G.seam p) t = G.seam (p.1,t,p.2.2) := by
  rcases le_total p.2.2.val 0 with h|h
  · obtain ⟨z,ez,hz⟩ := G.minus p h
    obtain ⟨w,ew,hw⟩ := G.minus (p.1,t,p.2.2) h
    have hp : 0 < b + p.2.2.val := by linarith [G.small.2,p.2.2.property.1]
    rw [← ez,← ew]
    exact inner G z w t (by rw [hz,hw,Rside _ hp])
  · rw [G.plus p h,outer,G.plus (p.1,t,p.2.2) h]

lemma cover (y : C.W.X) : y ∈ range G.inside ∨ y ∈ range G.outside := by
  obtain ⟨z,rfl⟩ := G.quotient.surjective y
  cases z
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

theorem height_time (p : C.W.X) : G.height p ∈ Time := by
  obtain ⟨z|w,h⟩ := G.quotient.surjective p
  · change G.inside z = p at h
    rw [← h,G.onBlock]
    exact z.property.1
  · change G.outside w = p at h
    rw [← h,G.onCylinder]
    exact w.2.property

def time (p : C.W.X) : Time := ⟨_,height_time G p⟩

lemma self (y : C.W.X) (t : Time) (ht : G.height y = t.val) :
    liftTo G y t = y := by
  rcases cover G y with ⟨z,rfl⟩|⟨p,rfl⟩
  · rw [G.onBlock] at ht
    exact inner G z z t (by rw [← ht];exact (recoverAll _).symm)
  · rw [G.onCylinder] at ht
    rw [outer,← Subtype.ext ht]

lemma travel (y : C.W.X) (t : Time)
    (h : Good (rad G y) (G.height y) t.val ∨ G.height y = t.val) :
    G.height (liftTo G y t) = t.val ∧ rad G (liftTo G y t) = rad G y ∧
    ∀ u : Time, (Good (rad G y) (G.height y) u.val ∨ G.height y = u.val) → liftTo G (liftTo G y t) u = liftTo G y u := by
  rcases h with h|h
  · rcases cover G y with ⟨z,rfl⟩|⟨p,rfl⟩
    · rw [rad_in,G.onBlock] at h
      have e := Rcoords h
      have hf : f (R z.val t.val) = t.val := congrArg (fun w => w.2.1) e
      have hr : r (R z.val t.val) = r z.val := congrArg (fun w => w.2.2) e
      let v : block k q b := ⟨R z.val t.val,by
        exact ⟨hf.symm ▸ t.property,hr.symm ▸ z.property.2⟩⟩
      rw [inner G z v t rfl,G.onBlock,rad_in,rad_in]
      refine ⟨hf,hr,fun u hu => ?_⟩
      rw [G.onBlock] at hu
      have hm : R z.val u.val ∈ block k q b := by
        rcases hu with hu|hu
        · have a := Rcoords hu
          have a1 : f (R z.val u.val) = u.val := congrArg (fun w => w.2.1) a
          have a2 : r (R z.val u.val) = r z.val := congrArg (fun w => w.2.2) a
          exact ⟨by rw [a1];exact u.property,by rw [a2];exact z.property.2⟩
        · rw [← hu,show R z.val (f z.val) = z.val from recoverAll _]
          exact z.property
      rw [inner G z ⟨_,hm⟩ u rfl]
      apply inner
      change R z.val u.val = R (R z.val t.val) u.val
      rw [R,R,e,hr]
    · rw [outer,G.onCylinder,rad_out,rad_out]
      exact ⟨rfl,rfl,fun u _ => by rw [outer,outer]⟩
  · rw [self G y t h]
    exact ⟨h,rfl,fun _ _ => rfl⟩
theorem localPiece (x : C.W.X) :
    x ∈ range G.seam ∨ range G.inside ∈ 𝓝 x ∨ range G.outside ∈ 𝓝 x := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp (compactBlock k q b)
  have cover (y : C.W.X) : y ∈ range G.inside ∨ y ∈ range G.outside := by
    obtain ⟨z,rfl⟩ := G.quotient.surjective y
    cases z
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  by_cases hi : x ∈ range G.inside
  · by_cases ho : x ∈ range G.outside
    · obtain ⟨z,rfl⟩ := hi
      obtain ⟨y,ey⟩ := ho
      obtain ⟨u,eu,_⟩ := (G.meet z y).mp ey.symm
      let v : Ioo (-G.width) G.width := ⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩
      obtain ⟨w,ew,hw⟩ := G.minus (u,y.2,v) le_rfl
      have e : w = z := Subtype.ext (hw.trans (by simp [v,eu]))
      exact Or.inl ⟨_,ew.symm.trans (congrArg G.inside e)⟩
    · exact Or.inr (Or.inl (mem_of_superset
        ((isCompact_range G.outerEmb.continuous).isClosed.isOpen_compl.mem_nhds ho)
        (fun y hy => (cover y).resolve_right hy)))
  · exact Or.inr (Or.inr (mem_of_superset
      ((isCompact_range G.innerEmb.continuous).isClosed.isOpen_compl.mem_nhds hi)
      (fun y hy => (cover y).resolve_left hy)))

variable {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}

private theorem localLift {X : Type*} {i : X → C.W.X} {g : s → C.W.X}
    (h : ∀ᶠ y in 𝓝 x, g y ∈ range i) : ∃ p : s → X, i ∘ p =ᶠ[𝓝 x] g := by
  classical
  let p (z : s) := if hz : g z ∈ range i then hz.choose else h.self_of_nhds.choose
  refine ⟨p,?_⟩
  filter_upwards [h] with y hy
  change i (p y) = g y
  unfold p
  rw [dite_eq_left hy]
  exact hy.choose_spec

lemma Rplot {p : s → Plane k q} {t : s → ℝ}
    (hp : Germ p x) (ht : Germ t x) (h : Good (r (p x)) (f (p x)) (t x)) :
    Germ (fun y => R (p y) (t y)) x ∧
      ∀ᶠ y in 𝓝 x, Good (r (p y)) (f (p y)) (t y) := by
  rcases h with h|⟨u,hv,hu⟩
  · have ho : IsOpen {z : Plane k q | 0 < r z} :=
      isOpen_lt continuous_const (by unfold r;fun_prop)
    have hc := hp.comp ho h (smooth_coords _ _)
    have hj := (hc.pair ht).map (G := fun z => (z.1.1,z.2,z.1.2.2)) (by fun_prop)
    exact ⟨hj.comp (isOpen_lt continuous_const continuous_snd.snd) h (smooth_recover k q),
      (hp.cont.eventually (ho.eventually_mem h)).mono fun _ hy => Or.inl hy⟩
  · have hm : (p x,t x) ∈ moveDomain u k q := ⟨hv,hu⟩
    have he := (hp.pair ht).cont.eventually (move_open.eventually_mem hm)
    refine ⟨((hp.pair ht).comp move_open hm move_smooth).congr ?_,
      he.mono fun _ hy => Or.inr ⟨u,hy⟩⟩
    filter_upwards [he] with y hy
    unfold R
    rw [← moveCoords hy.1 hy.2,recoverAll]

theorem plot {g : s → C.W.X} {t : s → Time}
    (hg : charts C.W.smooth s g x) (ht : ambient Subtype.val s t x)
    (hs : Good (rad G (g x)) (G.height (g x)) (t x).val) :
    charts C.W.smooth s (fun y => liftTo G (g y) (t y)) x := by
  have htime : Germ (fun y => (t y).val) x := ht
  rcases localPiece G (g x) with h|h|h
  · obtain ⟨p,e⟩ := localLift (C := C) (i := G.seam)
      (hg.1.eventually (G.smooth.1.isOpen_range.eventually_mem h))
    have h1 : Germ (fun y => (dirs (p y).1,(p y).2.1.val,(p y).2.2.val)) x :=
      (G.smooth.2 _ n s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hg)
    let v : s → Side k q G.width := fun y => ((p y).1,t y,(p y).2.2)
    have hv := (h1.pair htime).map (G := fun z => (z.1.1,z.2,z.1.2.2)) (by fun_prop)
    refine (DGlue.chartsCongr _ ?_).mp ((G.smooth.2 _ n s v x rfl).mp hv)
    filter_upwards [e] with y ey
    exact (seam G (p y) (t y)).symm.trans (congrArg (fun z => liftTo G z (t y)) ey)
  · obtain ⟨p,e⟩ := localLift (C := C) (i := G.inside) (hg.1.eventually h)
    have h1 : Germ (fun y => (p y).val) x :=
      (G.innerSmooth _ n s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hg)
    rw [← e.eq_of_nhds,Function.comp_apply,rad_in,G.onBlock] at hs
    obtain ⟨hm,ha⟩ := Rplot h1 htime hs
    have hmem : ∀ᶠ y in 𝓝 x, R (p y).val (t y).val ∈ block k q b := by
      filter_upwards [ha] with y hy
      have a := Rcoords hy
      have a1 : f (R (p y).val (t y).val) = (t y).val := congrArg (fun w => w.2.1) a
      have a2 : r (R (p y).val (t y).val) = r (p y).val := congrArg (fun w => w.2.2) a
      exact ⟨by rw [a1];exact (t y).property,by rw [a2];exact (p y).property.2⟩
    obtain ⟨v,hv,ev⟩ := germ_subtype hm hmem
    refine (DGlue.chartsCongr _ ?_).mp ((G.innerSmooth _ n s v x rfl).mp hv)
    filter_upwards [e,ev] with y ey vy
    exact (inner G (p y) (v y) (t y) vy).symm.trans
      (congrArg (fun z => liftTo G z (t y)) ey)
  · obtain ⟨p,e⟩ := localLift (C := C) (i := G.outside) (hg.1.eventually h)
    have h1 := (G.outerSmooth _ n s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hg)
    let v : s → complement a × Time := fun y => ((p y).1,t y)
    refine (DGlue.chartsCongr _ ?_).mp ((G.outerSmooth _ n s v x rfl).mp ⟨h1.1,ht⟩)
    exact e.mono fun y ey => (outer G (p y) (t y)).symm.trans
      (congrArg (fun z => liftTo G z (t y)) ey)

lemma scalars {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {c : ℝ} (hc : c < b)
    (he : ∀ t ≥ c, h t = h b) {g : s → C.W.X} (hg : charts C.W.smooth s g x) :
    Germ (G.height ∘ g) x ∧ Germ (fun y => h (rad G (g y))) x := by
  rcases localPiece G (g x) with nh|nh|nh
  · obtain ⟨p,e⟩ := localLift (C := C) (i := G.seam)
      (hg.1.eventually (G.smooth.1.isOpen_range.eventually_mem nh))
    have h1 : Germ (fun y => (dirs (p y).1,(p y).2.1.val,(p y).2.2.val)) x :=
      (G.smooth.2 _ n s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hg)
    have hd := h1.map (G := fun z => b + z.2.2) (by fun_prop)
    have eq (v : Side k q G.width) : G.height (G.seam v) = v.2.1.val ∧
        h (rad G (G.seam v)) = h (b + v.2.2.val) := by
      rcases le_total v.2.2.val 0 with hv|hv
      · obtain ⟨z,ez,hz⟩ := G.minus v hv
        rw [← ez,G.onBlock,rad_in,hz]
        have a := coords_recover v.1 v.2.1.val (b+v.2.2.val)
          (by linarith [G.small.2,v.2.2.property.1])
        exact ⟨congrArg (fun t => t.2.1) a,congrArg h (congrArg (fun t => t.2.2) a)⟩
      · rw [G.plus v hv,G.onCylinder,rad_out,he (b + v.2.2.val) (by linarith)]
        exact ⟨rfl,rfl⟩
    constructor
    · refine (h1.map (G := fun z => z.2.1) (by fun_prop)).congr ?_
      filter_upwards [e] with y ey
      exact (eq (p y)).1.symm.trans (congrArg G.height ey)
    · refine (hd.map hh).congr ?_
      filter_upwards [e] with y ey
      exact (eq (p y)).2.symm.trans (congrArg (h ∘ rad G) ey)
  · obtain ⟨p,e⟩ := localLift (C := C) (i := G.inside) (hg.1.eventually nh)
    have h1 : Germ (fun y => (p y).val) x :=
      (G.innerSmooth _ n s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hg)
    constructor
    · refine (h1.map (G := f) ((contDiff_snd.norm_sq ℝ).sub
        (contDiff_fst.norm_sq ℝ))).congr ?_
      filter_upwards [e] with y ey
      exact (G.onBlock _).symm.trans (congrArg G.height ey)
    · refine ((h1.map (G := r) ((contDiff_fst.norm_sq ℝ).mul
        (contDiff_snd.norm_sq ℝ))).map hh).congr ?_
      filter_upwards [e] with y ey
      exact congrArg h ((rad_in G _).symm.trans (congrArg (rad G) ey))
  · obtain ⟨p,e⟩ := localLift (C := C) (i := G.outside) (hg.1.eventually nh)
    have h1 := (G.outerSmooth _ n s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hg)
    have ht : Germ (fun y => (p y).2.val) x := h1.2
    constructor
    · refine ht.congr ?_
      filter_upwards [e] with y ey
      exact (G.onCylinder _).symm.trans (congrArg G.height ey)
    · refine (germ_const (h b)).congr ?_
      filter_upwards [e] with y ey
      exact congrArg h ((rad_out G _).symm.trans (congrArg (rad G) ey))

lemma heightPlot {g : s → C.W.X} (hg : charts C.W.smooth s g x) :
    Germ (G.height ∘ g) x :=
  (scalars G (h := fun _ => 0) contDiff_const G.small.2 (fun _ _ => rfl) hg).1

lemma fromPlots {m : ℕ} {W : Body.{u} m} {Y : Type*} [TopologicalSpace Y] {j : W.X → Y}
    (h : ∀ n (s : Set (ModelData.Euclidean n)) (g : s → W.X) (x : s),
      charts W.smooth s g x → ContinuousAt (j ∘ g) x) :
    Continuous j := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨c,hc,hp⟩ := W.smooth.smoothStructure.property.1.1 p
  have hz := c.map_source hp
  have hg : charts W.smooth _ c.symm (c p) := by
    refine (DGlue.testChart W.smooth hc _ _ _ (c.map_target hz)).mpr
      ⟨c.symm.continuousAt hz,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem hz] with y hy
    exact congrArg Subtype.val (c.right_inv hy).symm
  have ha := h _ _ _ _ hg
  refine (ha.comp (c.continuousAt hp)).congr ?_
  filter_upwards [c.open_source.eventually_mem hp] with y hy
  exact congrArg j (c.left_inv hy)

open MorseData
private theorem levelBase (G : Gluing a b C) :
    (∀ x, -1 ≤ G.height x) ∧
    ∃ e : L.X ≃ₜ level G.height (-1), (∀ v, (e v).val = C.incoming.map v) ∧
      ∀ v, matchesAt (charts L.smooth)
        (fun s g x => charts C.W.smooth s (Subtype.val ∘ g) x) e v := by
  have ht (v) : G.height (C.incoming.map v) = -1 := by
    rw [← G.ends.left.base,G.incoming]
    simp
  let i : L.X → level G.height (-1) := fun x => ⟨C.incoming.map x,ht x⟩
  let t : Ico (0:ℝ) G.ends.left.width := ⟨0,le_rfl,G.ends.left.pos⟩
  let j : L.X → L.X × Ico (0:ℝ) G.ends.left.width := fun x => (x,t)
  have eq : G.ends.left.j ∘ j = C.incoming.map := funext G.ends.left.base
  have emb : IsEmbedding i := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    change IsEmbedding C.incoming.map
    rw [← eq]
    exact G.ends.left.product.1.isEmbedding.comp (isEmbedding_prodMkLeft t)
  have onto : Function.Surjective i := by
    intro y
    have hy : G.height y.val = -1 := y.property
    obtain ⟨z|⟨v,u⟩,h⟩ := G.quotient.surjective y.val
    · change G.inside z = y.val at h
      rw [← h,G.onBlock] at hy
      have hm : z.val ∈ range (@bottom k q b) := by
        rw [bottom_range (G.small.1.trans G.small.2)]
        exact ⟨z.property,hy⟩
      obtain ⟨p,hp⟩ := hm
      obtain ⟨w,hw,he⟩ := G.low p
      exact ⟨a.a p,Subtype.ext (he.symm.trans
        ((congrArg G.inside (Subtype.ext (hw.trans hp))).trans h))⟩
    · change G.outside (v,u) = y.val at h
      rw [← h,G.onCylinder] at hy
      have hu : u = ⟨-1,le_rfl,by norm_num⟩ := Subtype.ext hy
      subst u
      exact ⟨v.val,Subtype.ext ((G.left v).symm.trans h)⟩
  refine ⟨?_,emb.toHomeomorphOfSurjective onto,fun _ => rfl,?_⟩
  · intro x
    obtain ⟨z|p,h⟩ := G.quotient.surjective x
    · change G.inside z = x at h
      rw [← h,G.onBlock]
      exact z.property.1.1
    · change G.outside p = x at h
      rw [← h,G.onCylinder]
      exact p.2.property.1
  · intro v n s f x _
    have h := G.ends.left.product.2 _ n s (j ∘ f) x rfl
    rw [← Function.comp_assoc,eq] at h
    exact ⟨fun hf => h.mp ⟨hf,germ_const t.val⟩,fun hf => (h.mpr hf).1⟩

private def lowerClock (ε : ℝ) (he : ε < 1) : unitInterval ≃ₜ Icc (-1:ℝ) (-ε) where
  toFun t := ⟨-1 + (1-ε)*t.val,by
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr he.le) t.property.1]
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr he.le) t.property.2]⟩
  invFun t := ⟨(t.val+1)/(1-ε),div_nonneg (by linarith [t.property.1]) (by linarith),
    (div_le_one (by linarith : 0 < 1-ε)).mpr (by linarith [t.property.2])⟩
  left_inv t := Subtype.ext (by
    change (-1+(1-ε)*t.val+1)/(1-ε) = t.val
    rw [div_eq_iff (sub_ne_zero.mpr he.ne')]
    ring)
  right_inv t := Subtype.ext (by
    change -1+(1-ε)*((t.val+1)/(1-ε)) = t.val
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr he.ne')]
    ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem lowerClockPlots (ε : ℝ) (he : ε < 1) {n : ℕ}
    {s : Set (ModelData.Euclidean n)} (f : s → unitInterval) (x : s) :
    ambient Subtype.val s f x ↔ ambient Subtype.val s (lowerClock ε he ∘ f) x := by
  constructor
  · intro h
    exact ambientMap h isOpen_univ (mem_univ _)
      (G := fun u : ℝ => -1 + (1-ε)*u) (by fun_prop) (j := fun u => (lowerClock ε he u).val)
      (fun _ => rfl)
  · intro h
    have h' : Germ (fun y => (lowerClock ε he (f y)).val) x := h
    exact (h'.map (G := fun u : ℝ => (u+1)/(1-ε)) (by fun_prop)).congr
      (h := fun y => (f y).val) (Eventually.of_forall fun y =>
        congrArg Subtype.val ((lowerClock ε he).symm_apply_apply (f y)))

lemma innerExists (z : block k q b) (t : Time) (h : Good (r z.val) (f z.val) t.val) :
    ∃ v, liftTo G (G.inside z) t = G.inside v ∧ v.val = R z.val t.val := by
  have a := Rcoords h
  have a1 : f (R z.val t.val) = t.val := congrArg (fun w => w.2.1) a
  have a2 : r (R z.val t.val) = r z.val := congrArg (fun w => w.2.2) a
  have hm : R z.val t.val ∈ block k q b :=
    ⟨by rw [a1];exact t.property,by rw [a2];exact z.property.2⟩
  exact ⟨⟨_,hm⟩,inner G z _ t rfl,rfl⟩

lemma negGood {r v t : ℝ} (hv : v < 0) (ht : t < 0) : Good r v t :=
  Or.inr ⟨false,hv,ht⟩

theorem lowerProduct : lowerProductType.{u} := by
  intro d k q L M a b C G _ _ ε he hs W i hi hp hr
  obtain ⟨lower,e,base,sm⟩ := levelBase G
  let l := lowerClock ε (by linarith)
  let T (t : unitInterval) : Time := ⟨(l t).val,(l t).property.1,
    by linarith [(l t).property.2]⟩
  have neg (t) : (T t).val < 0 := (l t).property.2.trans_lt (by linarith)
  have low (x) : G.height (C.incoming.map x) = -1 := by
    rw [← base];exact (e x).property
  have bound (w) : G.height (i w) ≤ -ε := by
    have h : i w ∈ range i := mem_range_self w
    rw [hr] at h
    exact h
  have wn (w) : G.height (i w) < 0 := (bound w).trans_lt (by linarith)
  have sn : start.val < 0 := by change (-1:ℝ) < 0;norm_num
  let B (w : W.X) : level G.height (-1) := ⟨liftTo G (i w) start,
    (travel G _ start (Or.inl (negGood (wn w) sn))).1⟩
  let V (w : W.X) : Icc (-1:ℝ) (-ε) := ⟨_,lower (i w),bound w⟩
  let F (w : W.X) := (e.symm (B w),l.symm (V w))
  have bf (w) : C.incoming.map (F w).1 = liftTo G (i w) start := by
    rw [← base];exact congrArg Subtype.val (e.apply_symm_apply (B w))
  have tf (w) : (T (F w).2).val = G.height (i w) :=
    congrArg Subtype.val (l.apply_symm_apply (V w))
  have inv (w) : liftTo G (C.incoming.map (F w).1) (T (F w).2) = i w := by
    rw [bf,(travel G _ start (Or.inl (negGood (wn w) sn))).2.2 _
      (Or.inr (tf w).symm),self G _ _ (tf w).symm]
  have inj : Function.Injective F := by
    intro v w h
    apply hi.injective
    rw [← inv v,← inv w,h]
  have onto : Function.Surjective F := by
    rintro ⟨x,t⟩
    have hx : G.height (C.incoming.map x) < 0 := by rw [low];norm_num
    have tr := travel G _ (T t) (Or.inl (negGood hx (neg t)))
    have hm : liftTo G (C.incoming.map x) (T t) ∈ range i := by
      rw [hr,mem_ofPred_eq,tr.1]
      exact (l t).property.2
    obtain ⟨w,hw⟩ := hm
    refine ⟨w,Prod.ext ?_ ?_⟩
    · apply e.injective
      apply Subtype.ext
      rw [base,base,bf,hw,tr.2.2 start (Or.inr (low x)),self G _ _ (low x)]
    · apply l.injective
      exact Subtype.ext ((tf w).trans ((congrArg G.height hw).trans tr.1))
  have hc : Continuous F := by
    apply fromPlots (W := W)
    intro n s g x hg
    have h := (hp _ n s g x rfl).mp hg
    have hB : ContinuousAt (B ∘ g) x := IsInducing.subtypeVal.continuousAt_iff.mpr
      (plot G (t := fun _ => start) h (germ_const _) (negGood (wn _) sn)).1
    have hV : ContinuousAt (V ∘ g) x := IsInducing.subtypeVal.continuousAt_iff.mpr
      (heightPlot G h).cont
    exact (e.symm.continuous.continuousAt.comp hB).prodMk_nhds
      (l.symm.continuous.continuousAt.comp hV)
  let := C.compact
  let := L.smooth.topologicalManifold.hausdorff
  have ch : Continuous G.height := fromPlots (W := C.W)
    (fun _ _ _ _ h => (heightPlot G h).cont)
  let : CompactSpace W.X := by
    apply isCompact_univ_iff.mp
    apply hi.isCompact_iff.mpr
    rw [image_univ,hr]
    exact (isClosed_le ch continuous_const).isCompact
  let j := ((hc.isClosedEmbedding inj).isEmbedding.toHomeomorphOfSurjective onto).symm
  have jf (p) : F (j p) = p := j.symm_apply_apply p
  have eq (p) : i (j p) = liftTo G (C.incoming.map p.1) (T p.2) := by
    have h := inv (j p)
    rw [jf] at h
    exact h.symm
  have ht (p) : G.height (i (j p)) = (T p.2).val := by
    rw [← tf,jf]
  have endT : (T 1).val = -ε := by change -1+(1-ε)*(1:ℝ) = -ε;ring
  refine ⟨j,⟨⟨j.isOpenEmbedding,?_⟩,j.surjective⟩,?_,fun x t => ht (x,t),?_,?_⟩
  · intro p n s g x _
    refine Iff.trans ?_ (hp _ n s (j ∘ g) x rfl).symm
    have e1 : Subtype.val ∘ (e ∘ (Prod.fst ∘ g)) = fun y => C.incoming.map (g y).1 :=
      funext fun y => base _
    have h1 := sm _ n s (Prod.fst ∘ g) x rfl
    change _ ↔ charts C.W.smooth s (Subtype.val ∘ (e ∘ (Prod.fst ∘ g))) x at h1
    rw [e1] at h1
    have h2 := lowerClockPlots ε (show ε < 1 by linarith) (Prod.snd ∘ g) x
    constructor
    · intro h
      rw [show i ∘ (j ∘ g) = fun y => liftTo G (C.incoming.map (g y).1) (T (g y).2)
        from funext fun y => eq _]
      exact plot G (h1.mp h.1) (h2.mp h.2) (negGood (by rw [low];norm_num) (neg _))
    · intro h
      constructor
      · apply h1.mpr
        have h3 := plot G (t := fun _ => start) h (germ_const _) (negGood (wn _) sn)
        have ee (y) : liftTo G (i (j (g y))) start = C.incoming.map (g y).1 := by
          rw [← bf,jf]
        exact (DGlue.chartsCongr _ (Eventually.of_forall ee)).mp h3
      · apply h2.mpr
        exact (heightPlot G h).congr (h := fun y => (T (g y).2).val)
          (Eventually.of_forall fun y => ht _)
  · intro x
    rw [eq]
    apply self
    rw [low]
    change (-1:ℝ) = -1+(1-ε)*0
    ring
  · intro x z hz
    rw [eq,hz]
    have hn : f z.val < 0 := by rw [← G.onBlock,← hz,low];norm_num
    obtain ⟨v,hv,hv'⟩ := innerExists G z (T 1) (negGood hn (neg 1))
    exact ⟨v,hv,by rw [hv',endT]⟩
  · intro x
    refine ⟨T 1,endT,?_⟩
    rw [eq,← G.left,outer]

open private localSolve shearReg shearSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
section Graph
variable (D : Absorption.Cut (ε/8))

def clock (a v : ℝ) := v + (1-a)*D.r (v-a)

lemma strict {a : ℝ} (ha : a ≤ 1) : StrictMono (clock D a) := fun _ _ h =>
  add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (D.mono (by linarith)) (sub_nonneg.mpr ha))

lemma fixed {a v : ℝ} (h : v ≤ a-ε/16) : clock D a v = v := by
  rw [clock,D.lo _ (by linarith),mul_zero,add_zero]

lemma top (he : 0 < ε) (a : ℝ) : clock D a a = 1 := by
  rw [clock,D.hi _ (by linarith)]
  ring

lemma clockPlot {a v : s → ℝ} (ha : Germ a x) (hv : Germ v x) :
    Germ (fun y => clock D (a y) (v y)) x :=
  (ha.pair hv).map (G := fun p => clock D p.1 p.2)
    (contDiff_snd.add ((contDiff_const.sub contDiff_fst).mul
      (D.sm.comp (contDiff_snd.sub contDiff_fst))))

lemma clockBack {a v : s → ℝ} (ha : Germ a x) (hu : ∀ y, a y ≤ 1)
    (h : Germ (fun y => clock D (a y) (v y)) x) : Germ v x := by
  let p := (1-a x,v x-a x)
  obtain ⟨U,ho,hu',F,hF,hf⟩ := localSolve (shearSmooth D.sm) p
    (shearReg D.sm D.mono p (sub_nonneg.mpr (hu x)))
  let j := fun y => (1-a y,clock D (a y) (v y)-a y)
  have hj : Germ j x := (ha.pair h).map (G := fun t => (1-t.1,t.2-t.1)) (by fun_prop)
  have hm : j x ∈ U := by
    rw [show j x = Absorption.shear D.r p from Prod.ext rfl (by
      simp only [j,Absorption.shear,p,clock];ring)]
    exact hu'
  refine (((hj.comp ho hm hF).pair ha).map (G := fun z => z.1.2 + z.2) (by fun_prop)).congr ?_
  filter_upwards [hj.cont.eventually (ho.eventually_mem hm)] with y hy
  have e := hf (j y) hy
  have e1 : (F (j y)).1 = 1-a y := congrArg Prod.fst e
  have e2 : (F (j y)).2 + (F (j y)).1 * D.r (F (j y)).2 =
      clock D (a y) (v y)-a y := congrArg Prod.snd e
  apply (strict D (hu y)).injective
  rw [e1] at e2
  rw [clock,add_sub_cancel_right]
  linarith

lemma rad_bounds (y : C.W.X) : rad G y ∈ Icc 0 b := by
  rcases cover G y with ⟨z,rfl⟩|⟨p,rfl⟩
  · rw [rad_in];exact ⟨r_nonneg _,z.property.2⟩
  · rw [rad_out];exact ⟨(G.small.1.trans G.small.2).le,le_rfl⟩

lemma Good.symm {s v t : ℝ} (h : Good s v t) : Good s t v := by
  rcases h with h|⟨u,h1,h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,h2,h1⟩

variable {h : ℝ → ℝ} (he : 0 < ε) (hs : ε < 1/2)
  (hb : ∀ s ∈ Icc 0 b, h s ∈ Icc (-ε) 1) (hz : h 0 = ε/4)

include he hb hz in
lemma active (y : C.W.X) {v : ℝ} (hv : h (rad G y) - ε/16 ≤ v) :
    Good (rad G y) v (clock D (h (rad G y)) v) := by
  rcases (rad_bounds G y).1.eq_or_lt with hy|hy
  · have ha := (hb _ (rad_bounds G y)).2
    have hl := (strict D ha).monotone hv
    rw [fixed D (le_refl _)] at hl
    have h0 : h (rad G y) = ε/4 := by rw [← hy,hz]
    exact Or.inr ⟨true,show 0 < v by linarith,show 0 < clock D (h (rad G y)) v by linarith⟩
  · exact Or.inl hy

include he hb hz in
lemma allowed (y : C.W.X) (v : ℝ) :
    Good (rad G y) v (clock D (h (rad G y)) v) ∨ v = clock D (h (rad G y)) v := by
  rcases le_total (h (rad G y) - ε/16) v with hv|hv
  · exact Or.inl (active G D he hb hz y hv)
  · exact Or.inr (fixed D hv).symm

include he hb hz in
lemma graphPlots (hh : ContDiff ℝ ∞ h) {c : ℝ} (hc : c < b) (hout : ∀ t ≥ c, h t = h b)
    {g j : s → C.W.X}
    (height : ∀ y, G.height (j y) = clock D (h (rad G (g y))) (G.height (g y)))
    (same : ∀ y, rad G (j y) = rad G (g y))
    (forward : ∀ y, liftTo G (g y) (time G (j y)) = j y)
    (back : ∀ y, liftTo G (j y) (time G (g y)) = g y) :
    charts C.W.smooth s g x ↔ charts C.W.smooth s j x := by
  let v := G.height ∘ g
  let A := fun y => h (rad G (g y))
  have eq : G.height ∘ j = fun y => clock D (A y) (v y) := funext height
  have low (ha : Germ A x) (hv : Germ v x) (hl : v x < A x - ε/16) :
      g =ᶠ[𝓝 x] j := by
    have hd := ha.map (G := fun t => t-ε/16) (by fun_prop)
    filter_upwards [hv.cont.eventually_lt hd.cont hl] with y hy
    exact (self G (g y) (time G (j y)) (show v y = G.height (j y) by
      exact (fixed D hy.le).symm.trans (height y).symm)).symm.trans (forward y)
  constructor
  · intro hg
    obtain ⟨hv,ha⟩ := scalars G hh hc hout hg
    rcases lt_or_ge (v x) (A x - ε/16) with hl|hl
    · exact (DGlue.chartsCongr _ (low ha hv hl)).mp hg
    have ht : Germ (G.height ∘ j) x := by rw [eq];exact clockPlot D ha hv
    have hg' : Good (rad G (g x)) (G.height (g x)) (G.height (j x)) := by
      rw [height]; exact active G D he hb hz _ hl
    exact (DGlue.chartsCongr _ (Eventually.of_forall forward)).mp
      (plot G (t := time G ∘ j) hg ht hg')
  · intro hj
    obtain ⟨ht,ha'⟩ := scalars G hh hc hout hj
    have ha : Germ A x := ha'.congr (Eventually.of_forall fun y => congrArg h (same y))
    rw [eq] at ht
    have hv : Germ v x := clockBack D ha (fun y => (hb _ (rad_bounds G (g y))).2) ht
    rcases lt_or_ge (v x) (A x - ε/16) with hl|hl
    · exact (DGlue.chartsCongr _ (low ha hv hl)).mpr hj
    have hj' : Good (rad G (j x)) (G.height (j x)) (G.height (g x)) := by
      rw [same,height]; exact (active G D he hb hz _ hl).symm
    exact (DGlue.chartsCongr _ (Eventually.of_forall back)).mp
      (plot G (t := time G ∘ g) hj hv hj')

end Graph

theorem absorbGraph : absorbGraphType.{u} := by
  intro d k q L M a b C G _ _ ε he hs h hh hb hz hc W i hi hp hin hout
  obtain ⟨c,hc,ho⟩ := hc
  have hb' := ho b hc.le
  have const (t) (ht : c ≤ t) := (ho t ht).trans hb'.symm
  let A := fun y => h (rad G y)
  have bounds (y) : A y ∈ Icc (-ε) 1 := hb _ (rad_bounds G y)
  have mem (y) : y ∈ range i ↔ G.height y ≤ A y := by
    unfold A
    rcases cover G y with ⟨z,rfl⟩|⟨⟨x,t⟩,rfl⟩
    · rw [hin,G.onBlock,rad_in]
    · rw [hout,G.onCylinder,rad_out,hb']
  let D := Absorption.cutoff (ε/8) (by linarith)
  have lo (y) : clock D (A y) (-1) = -1 := fixed D (by linarith [(bounds y).1])
  let T (w : W.X) : Time := ⟨clock D (A (i w)) (G.height (i w)),by
    have hm := (strict D (bounds (i w)).2).monotone
    constructor
    · rw [← lo (i w)]
      exact hm (height_time G _).1
    · rw [← top D he (A (i w))]
      exact hm ((mem _).mp (mem_range_self w))⟩
  let E := fun w => liftTo G (i w) (T w)
  have tr (w) := travel G (i w) (T w) (allowed G D he hb hz _ _)
  have height (w) : G.height (E w) = clock D (A (i w)) (G.height (i w)) := (tr w).1
  have same (w) : rad G (E w) = rad G (i w) := (tr w).2.1
  have forward (w) : liftTo G (i w) (time G (E w)) = E w :=
    congrArg (liftTo G (i w)) (show time G (E w) = T w from Subtype.ext (height w))
  have back (w) : liftTo G (E w) (time G (i w)) = i w :=
    ((tr w).2.2 _ (Or.inr rfl)).trans (self G _ _ rfl)
  have sm (w) : matchesAt (charts W.smooth) (charts C.W.smooth) E w := by
    intro n s g x hx
    exact (hp w n s g x hx).trans (graphPlots G D he hb hz hh hc const
      (g := i ∘ g) (j := E ∘ g) (fun y => height _) (fun y => same _)
      (fun y => forward _) (fun y => back _))
  have inj : Function.Injective E := by
    intro w z e
    have ea : A (i w) = A (i z) :=
      congrArg h ((same w).symm.trans ((congrArg (rad G) e).trans (same z)))
    have ev := (height w).symm.trans ((congrArg G.height e).trans (height z))
    rw [ea] at ev
    have et : time G (i w) = time G (i z) :=
      Subtype.ext ((strict D (bounds (i z)).2).injective ev)
    apply hi.injective
    rw [← back w,e,et,back]
  have onto : Function.Surjective E := by
    intro y
    have cl : Continuous (clock D (A y)) :=
      continuous_id.add (continuous_const.mul (D.sm.continuous.comp
        (continuous_id.sub continuous_const)))
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc
      (show -1 ≤ A y by linarith [(bounds y).1]) cl.continuousOn
      (show G.height y ∈ Icc (clock D (A y) (-1)) (clock D (A y) (A y)) by
        rw [lo,top D he];exact height_time G y)
    let t : Time := ⟨v,hv.1,hv.2.trans (bounds y).2⟩
    have ok : Good (rad G y) (G.height y) t.val ∨ G.height y = t.val := by
      rw [← ev]
      exact (allowed G D he hb hz y v).imp Good.symm Eq.symm
    have hy := travel G y t ok
    have ha : A (liftTo G y t) = A y := congrArg h hy.2.1
    have hm : liftTo G y t ∈ range i := (mem _).mpr (by rw [ha,hy.1];exact hv.2)
    obtain ⟨w,hw⟩ := hm
    have et : T w = time G y := Subtype.ext (by
      change clock D (A (i w)) (G.height (i w)) = G.height y
      rw [hw,ha,hy.1];exact ev)
    refine ⟨w,?_⟩
    unfold E
    rw [et,hw,hy.2.2 _ (Or.inr rfl),self G _ _ rfl]
  let := C.compact
  let := C.W.smooth.topologicalManifold.hausdorff
  have ch : Continuous G.height := fromPlots (W := C.W)
    (fun _ _ _ _ hg => (heightPlot G hg).cont)
  have ca : Continuous A := fromPlots (W := C.W)
    (fun _ _ _ _ hg => (scalars G hh hc const hg).2.cont)
  let : CompactSpace W.X := by
    apply isCompact_univ_iff.mp
    apply hi.isCompact_iff.mpr
    rw [image_univ,show range i = {y | G.height y ≤ A y} from Set.ext mem]
    exact (isClosed_le ch ca).isCompact
  have ce : Continuous E := fromPlots (W := W)
    (fun n s g x hg => ((sm _ n s g x rfl).mp hg).1)
  have atTop (w) (hw : G.height (i w) = A (i w)) : E w = liftTo G (i w) finish := by
    apply congrArg (liftTo G (i w))
    apply Subtype.ext
    change clock D (A (i w)) (G.height (i w)) = 1
    rw [hw,top D he]
  refine ⟨(ce.isClosedEmbedding inj).isEmbedding.toHomeomorphOfSurjective onto,sm,?_,?_,?_⟩
  · intro w hw
    apply self G (i w) (T w)
    change G.height (i w) = clock D (A (i w)) (G.height (i w))
    rw [hw,lo]
  · intro w z hw hf
    have eq : G.height (i w) = A (i w) := by unfold A;rw [hw,G.onBlock,rad_in,hf]
    change ∃ v, E w = G.inside v ∧ _
    rw [atTop w eq,hw]
    apply innerExists
    rcases (r_nonneg z.val).eq_or_lt with hr|hr
    · rw [hf,← hr,hz]
      exact Or.inr ⟨true,show 0 < ε/4 by linarith,show (0:ℝ) < 1 by norm_num⟩
    · exact Or.inl hr
  · intro w x t hw ht
    have eq : G.height (i w) = A (i w) := by
      unfold A
      rw [hw,G.onCylinder,rad_out,hb']
      exact ht
    change E w = G.outside (x,finish)
    rw [atTop w eq,hw,outer]

end JointTopology.Surgery.ModelOrbits
