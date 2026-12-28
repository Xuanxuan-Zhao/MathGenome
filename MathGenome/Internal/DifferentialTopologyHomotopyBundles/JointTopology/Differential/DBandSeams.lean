import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandSeams
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1

noncomputable section
namespace JointTopology.Bands.Seams
open HandleData Fitting Topology Set Filter
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X} {A : Attachment W Y a}
  {i : W.X → Y.X} {j : Handle 1 1 → Y.X} {b : Prop} [Decidable b]
  {ρ : ℝ} {d : Disk 2 ≃ₜ W.X} {k : Handle 1 1 ≃ₜ Handle 1 1}

theorem shrink (h : Fitted A b ρ d k) {s : ℝ} (hs : s ≤ ρ) :
    Fitted A b s d k :=
  { h with
    left := fun r p hp => h.left r p ⟨hp.1.trans_le hs,hp.2.trans_le hs⟩
    right := fun r p hp => h.right r p ⟨hp.1.trans_le hs,hp.2.trans_le hs⟩ }

def uv (p : Plane) : Plane := (1-p.1^2-p.2^2,c^2-p.2^2)
def back (η : Sphere 1) (p : Plane) : Plane := (X p.1 p.2, Z (η.val 0) p.2)
def patch (η : Sphere 1) (s : ℝ) : Set Plane :=
  {p | p ∈ window ∧ 0 < η.val 0 * p.2 ∧ uv p ∈ square s}

lemma back_uv {η : Sphere 1} {p : Plane} {s : ℝ} (hp : p ∈ patch η s) :
    back η (uv p) = p := by
  have h := sign_sq η
  have h₀ := hp.2.1
  apply Prod.ext
  · change Real.sqrt (1-c^2+(c^2-p.2^2)-(1-p.1^2-p.2^2)) = p.1
    rw [show 1-c^2+(c^2-p.2^2)-(1-p.1^2-p.2^2) = p.1^2 by ring,
      Real.sqrt_sq hp.1.2.1.le]
  · change η.val 0 * Real.sqrt (c^2-(c^2-p.2^2)) = p.2
    rw [show c^2-(c^2-p.2^2) = (η.val 0*p.2)^2 by rw [mul_pow,h]; ring,
      Real.sqrt_sq h₀.le]
    nlinarith [congrArg (fun t => t * p.2) h]


lemma patch_open (η : Sphere 1) (s : ℝ) : IsOpen (patch η s) := by
  have hc : Continuous uv := by unfold uv; fun_prop
  exact ((isOpen_lt continuous_snd.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const))).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      (((isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)).preimage hc))

lemma sign_open (x : Sphere 1) : IsOpen ({x} : Set (Sphere 1)) := by
  have e : ({x} : Set (Sphere 1)) = {y | 0 < x.val 0 * y.val 0} := by
    ext y
    simp only [mem_singleton_iff,mem_ofPred_eq]
    constructor
    · rintro rfl
      nlinarith [sign_sq y]
    intro h
    apply Subtype.ext
    ext i
    fin_cases i
    change y.val 0 = x.val 0
    have h' : (x.val 0 * y.val 0)^2 = 1 := by rw [mul_pow, sign_sq, sign_sq,one_mul]
    have he : x.val 0 * y.val 0 = 1 := by nlinarith
    nlinarith [sign_sq x,sign_sq y]
  rw [e]
  apply isOpen_lt <;> fun_prop

def regularBox : Set Plane := {p | 0 < 1-c^2+p.2-p.1 ∧ 0 < c^2-p.2}

lemma uv_regular {η : Sphere 1} {p : Plane} {s : ℝ} (hp : p ∈ patch η s) :
    uv p ∈ regularBox := by
  have hn : p.2 ≠ 0 := right_ne_zero_of_mul (ne_of_gt hp.2.1)
  unfold regularBox uv
  exact ⟨by nlinarith [hp.1.2.1],by nlinarith [sq_pos_of_ne_zero hn]⟩

lemma uv_back (η : Sphere 1) {p : Plane} (hp : p ∈ regularBox) : uv (back η p) = p := by
  unfold uv back X Z
  simp only [mul_pow, sign_sq η, Real.sq_sqrt hp.1.le, Real.sq_sqrt hp.2.le]
  ext <;> ring

def place (r : Rim 1 1) {s : ℝ} {D : Set Plane} (h : MapsTo uv (patch r.2 s) D)
    (p : patch r.2 s) : Rim 1 1 × D := (r,⟨uv p.val,h p.property⟩)

lemma place_open (r : Rim 1 1) {s : ℝ} {D : Set Plane} (h : MapsTo uv (patch r.2 s) D) :
    IsOpenEmbedding (place r h) := by
  let g : Rim 1 1 × D → Plane := fun p => back r.2 p.2.val
  have cg : Continuous g := by unfold g back X Z; fun_prop
  have cf : Continuous (place r h) := by unfold place uv; fun_prop
  have inv : g ∘ place r h = Subtype.val := funext fun p => back_uv p.property
  refine ⟨IsEmbedding.of_comp cf cg (inv.symm ▸ ?_), ?_⟩
  · exact IsEmbedding.subtypeVal
  have ho : IsOpen regularBox := by
    exact (isOpen_lt continuous_const ((continuous_const.add continuous_snd).sub continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.sub continuous_snd))
  have hr : IsOpen ({r} : Set (Rim 1 1)) := by
    simpa using (sign_open r.1).prod (sign_open r.2)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p,rfl⟩
  have h₁ := (hr.preimage (continuous_fst : Continuous (Prod.fst : Rim 1 1 × D → _))).mem_nhds
    (show (place r h p).1 ∈ ({r} : Set (Rim 1 1)) from rfl)
  have h₂ := (ho.preimage (continuous_subtype_val.comp
    (continuous_snd : Continuous (Prod.snd : Rim 1 1 × D → _)))).mem_nhds
    (show (place r h p).2.val ∈ regularBox from uv_regular p.property)
  have h₃ := ((patch_open r.2 s).preimage cg).mem_nhds
    (show g (place r h p) ∈ patch r.2 s by rw [show g (place r h p) = p.val from congrFun inv p]; exact p.property)
  filter_upwards [h₁,h₂,h₃] with q hq hq' hq''
  exact ⟨⟨g q,hq''⟩,Prod.ext (Eq.symm hq) (Subtype.ext (uv_back r.2 hq'))⟩


lemma place_product (r : Rim 1 1) {s : ℝ} {D : Set Plane} (h : MapsTo uv (patch r.2 s) D) :
    openProduct (ambient Subtype.val) (seamPlots 1 1 D) (place r h) := by
  refine ⟨place_open r h,?_⟩
  intro p n T f x hx
  let J : Plane → V 1 × V 1 × Plane := fun q => (r.1.val,r.2.val,uv q)
  let B : V 1 × V 1 × Plane → Plane := fun q => back r.2 q.2.2
  let I : Rim 1 1 × D → V 1 × V 1 × Plane := fun q => (q.1.1.val,q.1.2.val,q.2.val)
  constructor
  · intro hf
    exact Surgery.Radial.ambient_comp hf isOpen_univ (mem_univ _)
      (show ContDiffOn ℝ ∞ J univ by unfold J uv; fun_prop)
  intro hf
  have ho : IsOpen regularBox :=
    (isOpen_lt continuous_const ((continuous_const.add continuous_snd).sub continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.sub continuous_snd))
  have hb : ContDiffOn ℝ ∞ (back r.2) regularBox := by
    unfold back X Z
    apply ContDiffOn.prodMk
    · apply ContDiffOn.sqrt (by fun_prop)
      exact fun y hy => ne_of_gt hy.1
    · apply ContDiffOn.mul contDiffOn_const
      apply ContDiffOn.sqrt (by fun_prop)
      exact fun y hy => ne_of_gt hy.2
  have hh : ContDiffOn ℝ ∞ B {q | q.2.2 ∈ regularBox} :=
    hb.comp (f := fun q : V 1 × V 1 × Plane => q.2.2) (by fun_prop) (fun _ hy => hy)
  have he : B ∘ I ∘ place r h = Subtype.val := funext fun y => back_uv y.property
  have hh' := Surgery.Radial.ambient_comp (i := I) (f := place r h ∘ f) hf
    (ho.preimage (continuous_snd.comp continuous_snd)) (uv_regular (f x).property) hh
  change ambient (B ∘ I ∘ place r h) T f x at hh'
  rwa [he] at hh'

lemma win_sq {p : Plane} (hp : p ∈ window) :
    0 < c^2-p.2^2 ∧ 0 < 1-p.2^2 ∧ (L p.2)^2 = 1-p.2^2 := by
  have ht := abs_lt.mp hp.1
  unfold c at ht ⊢
  have hs : 0 < (3/5:ℝ)^2-p.2^2 := by nlinarith
  exact ⟨hs, by linarith,Real.sq_sqrt (by linarith)⟩

lemma patch_maps {s : ℝ} (hs : s ≤ A.rounding.radius)
    (C : CoreMaps A i j) (r : Rim 1 1) : MapsTo uv (patch r.2 s) A.rounding.domain := by
  intro p hp
  have sq : uv p ∈ square A.rounding.radius :=
    ⟨hp.2.2.1.trans_le hs,hp.2.2.2.trans_le hs⟩
  rcases le_total 0 (uv p).1 with hl|hr
  · obtain ⟨q,hq,_⟩ := C.diskCoord (r,⟨uv p,sq,hl⟩)
    exact (show q.val = uv p from hq) ▸ q.property
  obtain ⟨q,hq,_⟩ := C.bandCoord (r,⟨uv p,sq,hr,(win_sq hp.1).1.le⟩)
  exact (show q.val = uv p from hq) ▸ q.property


theorem crossing_patch (hs : ρ ≤ A.rounding.radius) (C : CoreMaps A i j)
    (H : Fitted A b ρ d k) (r : Rim 1 1) {z : ℝ} (hz : (L z,z) ∈ patch r.2 ρ) :
    CrossingAt (W := W) (Y := Y) i j d k b r.1 z := by
  let m := place r (patch_maps hs C r)
  have hm := place_product r (patch_maps hs C r)
  let R := A.rounding
  refine ⟨patch r.2 ρ, patch_open _ _, hz, fun _ h => h.1, R.chart ∘ m,
    ⟨R.product.1.comp hm.1,?_⟩,?_,?_⟩
  · intro p n S f x hx
    exact (hm.2 p n S f x hx).trans (R.product.2 (m p) n S (m ∘ f) x (congrArg m hx))
  · intro p hp
    have hsq : uv p.val ∈ square R.radius :=
      ⟨p.property.2.2.1.trans_le hs,p.property.2.2.2.trans_le hs⟩
    have hl : 0 ≤ (uv p.val).1 := by
      change 0 ≤ 1-p.val.1^2-p.val.2^2
      nlinarith [p.property.1.2.1,(win_sq p.property.1).2.2]
    let t : leftHalf R.radius := ⟨uv p.val,hsq,hl⟩
    refine ⟨d.symm (R.left (r,t)), H.left r t p.property.2.2 |>.trans ?_,?_⟩
    · have e := back_uv p.property
      change !₂[r.1.val 0 * (back r.2 (uv p.val)).1,
        σ b (r.1.val 0) * (back r.2 (uv p.val)).2] = _
      rw [e]
    rw [d.apply_symm_apply]
    obtain ⟨q,hq,e⟩ := C.diskCoord (r,t)
    have he : q = (m p).2 := Subtype.ext hq
    rw [he] at e
    exact e.symm
  · intro p hp
    have hsq : uv p.val ∈ square R.radius :=
      ⟨p.property.2.2.1.trans_le hs,p.property.2.2.2.trans_le hs⟩
    have hr : (uv p.val).1 ≤ 0 := by
      change 1-p.val.1^2-p.val.2^2 ≤ 0
      nlinarith [Real.sqrt_nonneg (1-p.val.2^2),(win_sq p.property.1).2.2,
        show 0 ≤ L p.val.2 from Real.sqrt_nonneg _]
    let t : quadrant R.radius := ⟨uv p.val,hsq,hr,(win_sq p.property.1).1.le⟩
    have hv := H.right r t p.property.2.2
    have e := back_uv p.property
    have eb : bandVec r t.val.1 t.val.2 =
        (!₂[r.1.val 0 * (2-p.val.1)/(2-L p.val.2)],!₂[p.val.2/c]) := by
      change (!₂[r.1.val 0 * (2-(back r.2 (uv p.val)).1)/(2-L (back r.2 (uv p.val)).2)],
        !₂[(back r.2 (uv p.val)).2/c]) = _
      rw [e]
    refine ⟨k.symm (R.right (r,t)),congrArg Prod.fst (hv.trans eb),
      congrArg Prod.snd (hv.trans eb),?_⟩
    rw [k.apply_symm_apply]
    obtain ⟨q,hq,eq⟩ := C.bandCoord (r,t)
    have he : q = (m p).2 := Subtype.ext hq
    rw [he] at eq
    exact eq.symm


lemma center_window {z : ℝ} (hz : |z| < c) : (L z,z) ∈ window := by
  have h := abs_lt.mp hz
  unfold c at h
  have hp : 0 < 1-z^2 := by nlinarith
  exact ⟨hz, Real.sqrt_pos.2 hp, lt_of_le_of_lt
    (Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ) ≤ 1), by nlinarith⟩) (by norm_num)⟩

theorem crossing_end (hs : ρ < min A.rounding.radius (1/100)) (C : CoreMaps A i j)
    (H : Fitted A b ρ d k) (ξ : Sphere 1) {z : ℝ} (hz : |z| < c) (hv : c^2-z^2 < ρ) :
    CrossingAt (W := W) (Y := Y) i j d k b ξ z := by
  have hw := center_window hz
  have h := win_sq hw
  have h₀ : 0 < c^2-z^2 := h.1
  have h₁ : (L z)^2 = 1-z^2 := h.2.2
  have hn : z ≠ 0 := by
    intro e
    rw [e] at hv
    unfold c at hv
    linarith [(lt_min_iff.mp hs).2]
  obtain ⟨η,hη⟩ : ∃ η : Sphere 1, 0 < η.val 0 * z := by
    rcases lt_or_gt_of_ne hn with hn|hn
    · refine ⟨⟨!₂[-1],?_⟩,show 0 < (-1:ℝ)*z by linarith⟩
      simp [EuclideanSpace.norm_eq]
    · refine ⟨⟨!₂[1],?_⟩,show 0 < (1:ℝ)*z by linarith⟩
      simp [EuclideanSpace.norm_eq]
  apply crossing_patch (lt_min_iff.mp hs).1.le C H (ξ,η)
  refine ⟨hw,hη,?_,?_⟩
  · change |1-(L z)^2-z^2| < ρ
    rw [h₁,show 1-(1-z^2)-z^2 = 0 by ring,abs_zero]
    exact h₀.trans hv
  · exact (abs_of_pos h₀).trans_lt hv

def middle (s : ℝ) : Set ℝ := {z | s ≤ c^2-z^2}

lemma middle_inside (hs : 0 < ρ) : middle ρ ⊆ {z | |z| < c} := by
  intro z hz
  change ρ ≤ c^2-z^2 at hz
  change |z| < c
  unfold c at *
  rw [abs_lt]
  constructor <;> nlinarith

lemma middle_compact (hs : 0 < ρ) : IsCompact (middle ρ) := by
  apply (isCompact_Icc (a := -c) (b := c)).of_isClosed_subset
  · exact isClosed_le continuous_const (continuous_const.sub (continuous_id.pow 2))
  intro z hz
  have h := abs_lt.mp (show |z| < c from middle_inside hs hz)
  exact ⟨h.1.le,h.2.le⟩

theorem crossing_of_middle (hs : ρ < min A.rounding.radius (1/100)) (C : CoreMaps A i j)
    (H : Fitted A b ρ d k)
    (hm : ∀ ξ, ∀ z ∈ middle ρ, CrossingAt (W := W) (Y := Y) i j d k b ξ z) :
    Crossing (W := W) (Y := Y) i j d k b := by
  intro ξ z hz
  rcases le_or_gt ρ (c^2-z^2) with hv|hv
  · exact hm ξ z hv
  exact crossing_end hs C H ξ hz hv


/-- A handle reparametrization supported away from the free faces.
The strip is measured in the original model coordinates, before applying k. -/
def Adjusts (s : ℝ) (g : Handle 1 1 ≃ₜ Handle 1 1) : Prop :=
  (∀ p, matchesAt (handlePlots 1 1) (handlePlots 1 1) g p) ∧
    EqOn g id (range wall) ∧
    ∀ p, c^2 - (c * p.2.val 0)^2 < s → g p = p

lemma fixed_image {X : Type*} {f : X → X} {S : Set X} (h : EqOn f id S) :
    f '' S = S := by
  exact (h.image_eq).trans (image_id _)

theorem adjusted_fitted (H : Fitted A b ρ d k) {s : ℝ} (hs : 0 < s) (hsρ : s ≤ ρ)
    {g : Handle 1 1 ≃ₜ Handle 1 1} (hg : Adjusts s g) :
    Fitted A b s d (g.trans k) := by
  have H' := shrink H hsρ
  have hfree : EqOn g id (freeFace 1 1) := by
    intro p hp
    apply hg.2.2
    have he : (p.2.val 0)^2 = 1 := sign_sq ⟨p.2.val,hp⟩
    rw [mul_pow,he,mul_one,sub_self]
    exact hs
  refine ⟨H.disk,?_,?_,?_,?_,H'.left,?_⟩
  · intro p n T f x hx
    exact (hg.1 p n T f x hx).trans (H.band (g p) n T (g ∘ f) x (congrArg g hx))
  · change (k ∘ g) '' range wall = _
    rw [image_comp, fixed_image hg.2.1,H.walls]
  · change (k ∘ g) '' freeFace 1 1 = _
    rw [image_comp, fixed_image hfree,H.free]
  · intro z z'
    have he : g (wall z) = wall z := hg.2.1 (mem_range_self z)
    rw [Homeomorph.trans_apply,he,H.meet]
  intro r p hp
  let q := k.symm (A.rounding.right (r,p))
  have hq : q.2.val 0 = Z (r.2.val 0) p.val.2 / c :=
    congrArg (fun t : V 1 × V 1 => t.2 0) (H'.right r p hp)
  have hgq : g q = q := by
    apply hg.2.2
    rw [hq,mul_div_cancel₀ _ (show c ≠ 0 by unfold c; norm_num)]
    unfold Z
    rw [mul_pow,sign_sq,one_mul,Real.sq_sqrt']
    have hu := (le_abs_self p.val.2).trans_lt hp.2
    linarith [le_max_left (c^2-p.val.2) 0]
  have he : g.symm q = q := g.symm_apply_eq.mpr hgq.symm
  change ((g.symm q).1.val,(g.symm q).2.val) = _
  rw [he]
  exact H'.right r p hp

lemma seam_eq (C : CoreMaps A i j) (H : Fitted A b ρ d k) (z : Wall 1 1) :
    i (d (standard b z)) = j (k (wall z)) := by
  have h : k (wall z) ∈ range wall := H.walls ▸
    (mem_image_of_mem k (mem_range_self z) : k (wall z) ∈ k '' range wall)
  obtain ⟨w,hw⟩ := h
  exact (C.meet _ _).2 ⟨w,((H.meet z w).2 hw.symm).symm,hw⟩


/-- A reduction to relative adjustment along compact subarcs.  Only the band
parameters need change if the signed coordinates extend the disk parameters. -/
theorem of_adjustment (hρ : 0 < ρ) (hs : ρ < min A.rounding.radius (1/100))
    (C : CoreMaps A i j) (H : Fitted A b ρ d k)
    {g : Handle 1 1 ≃ₜ Handle 1 1} (hg : Adjusts (ρ/2) g)
    (hm : ∀ ξ, ∀ z ∈ middle (ρ/2),
      CrossingAt (W := W) (Y := Y) i j d (g.trans k) b ξ z) :
    ∃ d' k', Fitted A b (ρ/2) d' k' ∧ Crossing (W := W) (Y := Y) i j d' k' b := by
  have hf := adjusted_fitted H (half_pos hρ) (half_le_self hρ.le) hg
  exact ⟨d,g.trans k,hf,crossing_of_middle ((half_lt_self hρ).trans hs) C hf hm⟩

def heightPoint (z : ℝ) (hz : |z| < c) : Disk 1 :=
  ⟨!₂[z/c], by
    have hc : 0 < c := by unfold c; norm_num
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs,abs_div,abs_of_pos hc] using
      (div_lt_one hc).mpr hz |>.le⟩

lemma seam_values (C : CoreMaps A i j) (H : Fitted A b ρ d k) (ξ : Sphere 1)
    (z : ℝ) (hz : |z| < c) :
    ∃ (x : Disk 2) (y : Handle 1 1),
      x.val = !₂[ξ.val 0 * L z,σ b (ξ.val 0) * z] ∧
      y.1.val = !₂[ξ.val 0 * (2-L z)/(2-L z)] ∧ y.2.val = !₂[z/c] ∧
      i (d x) = j (k y) := by
  let w : Wall 1 1 := (ξ,heightPoint z hz)
  refine ⟨standard b w,wall w,?_,?_,rfl,seam_eq C H w⟩
  · change !₂[ξ.val 0 * Real.sqrt (1-c^2*(z/c)^2),σ b (ξ.val 0)*c*(z/c)] = _
    have hc : c ≠ 0 := by unfold c; norm_num
    rw [← mul_pow,mul_div_cancel₀ _ hc,mul_assoc,mul_div_cancel₀ _ hc]
    rfl
  · have hl : L z < 3/2 := (center_window hz).2.2
    rw [mul_div_cancel_right₀ _ (show 2-L z ≠ 0 by linarith)]
    change ξ.val = !₂[ξ.val 0]
    ext i
    fin_cases i
    rfl


open SmoothManifolds

/-- Recover the model coordinates as an ambient smooth germ even at a boundary
point. The plot on the chart image tests the reverse implication of matchesAt. -/
theorem read_model {T : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : T → E} [TopologicalSpace T] {f : T → Y.X}
    (hf : IsEmbedding f) (hm : ∀ x, matchesAt (ambient v) (charts Y.smooth) f x)
    {e : ModelData.ModelChart 2 Y.kind Y.X} (he : e ∈ Y.smooth.smoothStructure.val)
    {x : T} (hx : f x ∈ e.source) :
    ∃ (U : Set (Euclidean 2)) (G : Euclidean 2 → E), IsOpen U ∧ (e (f x)).val ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧ ∀ᶠ t in 𝓝 x, G (e (f t)).val = v t := by
  let a := fun t => (e (f t)).val
  let S := a '' (f ⁻¹' e.source)
  let p : S := ⟨a x,x,hx,rfl⟩
  have pre (q : S) : ∃ t, f t ∈ e.source ∧ a t = q.val := q.property
  choose l hl using pre
  have uniq (q : S) {t : T} (ht : f t ∈ e.source) (eq : a t = q.val) : l q = t :=
    hf.injective (e.injOn (hl q).1 ht (Subtype.ext ((hl q).2.trans eq.symm)))
  have hc : ContinuousAt (f ∘ l) p := by
    let w := e ∘ f ∘ l
    have cw : Continuous w := IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_subtype_val.congr (fun q => (hl q).2.symm))
    have ew : f ∘ l = e.symm ∘ w := funext fun q => (e.left_inv (hl q).1).symm
    rw [ew]
    exact (e.symm.continuousAt (e.map_source (hl p).1)).comp (f := w) cw.continuousAt
  have plot : charts Y.smooth S (f ∘ l) p :=
    (DGlue.testChart Y.smooth he S _ _ (hl p).1).2
      ⟨hc,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
        Eventually.of_forall (fun q => (hl q).2.symm)⟩
  obtain ⟨U,hu,hxU,G,hg,eg⟩ := (hm _ 2 S l p rfl).2 plot
  refine ⟨U,G,hu,hxU,hg,?_⟩
  rw [show 𝓝 p = comap Subtype.val (𝓝 (a x)) from nhds_subtype_eq_comap] at eg
  obtain ⟨V,hV,sub⟩ := mem_comap.mp eg
  have ca : ContinuousAt a x := continuousAt_subtype_val.comp
    ((e.continuousAt hx).comp hf.continuous.continuousAt)
  filter_upwards [ca.preimage_mem_nhds hV,
    hf.continuous.continuousAt.eventually (e.open_source.eventually_mem hx)] with t ht ht'
  let q : S := ⟨a t,t,ht',rfl⟩
  exact (show G (a t) = v (l q) from sub (a := q) ht).trans (congrArg v (uniq q ht' rfl))

def flat : V 2 ≃L[ℝ] Euclidean 2 := PiLp.continuousLinearEquiv 2 ℝ _
def ball2 : Set (Euclidean 2) := {x | ‖flat.symm x‖ ≤ 1}

lemma ball2_unique : UniqueDiffOn ℝ ball2 := by
  have he : ball2 = flat.symm ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp [ball2,Metric.mem_closedBall]
  rw [he]
  apply uniqueDiffOn_convex ((convex_closedBall (0 : V 2) 1).linear_preimage
    flat.symm.toLinearMap)
  refine ⟨0,mem_interior_iff_mem_nhds.mpr (flat.symm.continuous.continuousAt.preimage_mem_nhds ?_)⟩
  rw [map_zero]
  exact Metric.closedBall_mem_nhds _ one_pos


/-- The local disk parametrization extends to an ambient local diffeomorphism
in the two Euclidean coordinate spaces. No interior-point assumption on x. -/
theorem disk_extension (C : CoreMaps A i j) (H : Fitted A b ρ d k)
    {e : ModelData.ModelChart 2 Y.kind Y.X} (he : e ∈ Y.smooth.smoothStructure.val)
    {x : Disk 2} (hx : i (d x) ∈ e.source) :
    ∃ J : OpenPartialHomeomorph (Euclidean 2) (Euclidean 2),
      flat x.val ∈ J.source ∧ ContDiffOn ℝ ∞ J J.source ∧ ContDiffOn ℝ ∞ J.symm J.target ∧
      ∀ᶠ t in 𝓝 x, J (flat t.val) = (e (i (d t))).val := by
  let f := i ∘ d
  have hf : IsEmbedding f := C.left.comp d.isEmbedding
  have hm : ∀ y, matchesAt (ambient Subtype.val) (charts Y.smooth) f y := by
    intro y n S l z hy
    exact (H.disk.1 y n S l z hy).trans (C.disk_plots (d y) n S (d ∘ l) z (congrArg d hy))
  obtain ⟨V,G,hV,hxV,hg,eg⟩ := read_model (Y := Y) hf hm he (x := x) hx
  let l : ball2 → Disk 2 := fun q => ⟨flat.symm q.val,q.property⟩
  let m : Disk 2 → ball2 := fun t => ⟨flat t.val,by
    change ‖flat.symm (flat t.val)‖ ≤ 1
    rw [flat.symm_apply_apply]
    exact t.property⟩
  have lm (t) : l (m t) = t := Subtype.ext (flat.symm_apply_apply _)
  have cl : Continuous l := by unfold l; fun_prop
  have cm : Continuous m := by unfold m; fun_prop
  have pl : ambient Subtype.val ball2 l (m x) :=
    ⟨univ,isOpen_univ,mem_univ _,flat.symm,flat.symm.contDiff.contDiffOn,.rfl⟩
  obtain ⟨U,hu,hxu,F,hF,ef⟩ := ((hm x 2 ball2 l (m x) (lm x)).mp pl).2 e he
    (show f (l (m x)) ∈ e.source by rw [lm]; exact hx)
  have ef' : ∀ᶠ t in 𝓝 x, F (flat t.val) = (e (f t)).val := by
    filter_upwards [cm.continuousAt.eventually ef] with t ht
    exact ht.trans (congrArg (fun p => (e (f p)).val) (lm t))
  let B := flat ∘ G
  have eq : B ∘ F =ᶠ[𝓝[ball2] (m x).val] id := by
    apply (eventually_nhds_subtype_iff ball2 (m x) (fun q => B (F q) = q)).mp
    have tl : Tendsto l (𝓝 (m x)) (𝓝 x) := by
      simpa only [lm] using (cl.continuousAt (x := m x)).tendsto
    filter_upwards [ef,tl.eventually eg] with q hq hq'
    change F q.val = (e (f (l q))).val at hq
    unfold B
    rw [hq,Function.comp_apply,hq']
    exact flat.apply_symm_apply _
  have hB : DifferentiableAt ℝ B (F (m x).val) := by
    change DifferentiableAt ℝ B (F (flat x.val))
    rw [ef'.self_of_nhds]
    exact flat.differentiableAt.comp _ ((hg.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp))
  have hD := (hF.contDiffAt (hu.mem_nhds hxu)).differentiableAt (by simp)
  have hd := hB.hasFDerivAt.comp (m x).val hD.hasFDerivAt
  have h0 : (B ∘ F) (m x).val = id (m x).val := eq.eq_of_nhdsWithin (m x).property
  have hi := (ball2_unique _ (m x).property).eq
    (hd.hasFDerivWithinAt.congr_of_eventuallyEq eq.symm h0.symm) (hasFDerivAt_id _).hasFDerivWithinAt
  have hinj : Function.Injective (fderiv ℝ F (m x).val) := by
    intro v w hv
    have t := congrArg (fderiv ℝ B (F (m x).val)) hv
    exact (show v = w by
      have iv := DFunLike.congr_fun hi v
      have iw := DFunLike.congr_fun hi w
      exact iv.symm.trans (t.trans iw))
  obtain ⟨J,hJ,eJ,hJi⟩ := Surgery.Radial.smoothInverse hu hF hxu hinj
  let R := J.restrOpen U hu
  refine ⟨R,⟨hJ,hxu⟩,?_,hJi.mono (fun _ h => h.1),?_⟩
  · change ContDiffOn ℝ ∞ J (J.source ∩ U)
    rw [eJ]
    exact hF.mono inter_subset_right
  change ∀ᶠ t in 𝓝 x, J (flat t.val) = (e (f t)).val
  rwa [eJ]


/-- In disk coordinates continued across the wall, nearby handle points lie
strictly outside the disk unless they belong to the attaching wall. -/
theorem exterior_germ (C : CoreMaps A i j) (H : Fitted A b ρ d k) (z : Wall 1 1)
    {e : ModelData.ModelChart 2 Y.kind Y.X} (he : e ∈ Y.smooth.smoothStructure.val)
    (hx : i (d (standard b z)) ∈ e.source) :
    ∃ (U : Set (Euclidean 2)) (G : Euclidean 2 → V 2),
      IsOpen U ∧ (e (i (d (standard b z)))).val ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
      (∀ᶠ t in 𝓝 (standard b z), G (e (i (d t))).val = t.val) ∧
      ∀ᶠ p in 𝓝 (wall z), p ∉ range wall → 1 < ‖G (e (j (k p))).val‖ := by
  obtain ⟨J,hJ,_,hI,eq⟩ := disk_extension C H he hx
  let G := flat.symm ∘ J.symm
  let x := standard b z
  let y := i (d x)
  have h₀ : J (flat x.val) = (e y).val := eq.self_of_nhds
  have ht : (e y).val ∈ J.target := h₀ ▸ J.map_source hJ
  have hv : G (e y).val = x.val := by
    unfold G
    rw [Function.comp_apply,← h₀,J.left_inv hJ,flat.symm_apply_apply]
  refine ⟨J.target,G,J.open_target,ht,flat.symm.contDiff.comp_contDiffOn hI,?_,?_⟩
  · filter_upwards [eq, (flat.continuous.comp continuous_subtype_val).continuousAt.eventually
      (J.open_source.eventually_mem hJ)] with t heq hmem
    unfold G
    change flat t.val ∈ J.source at hmem
    rw [Function.comp_apply,← heq,J.left_inv hmem,flat.symm_apply_apply]
  have ty : Tendsto (j ∘ k) (𝓝 (wall z)) (𝓝 y) := by
    rw [show y = j (k (wall z)) from seam_eq C H z]
    exact (C.right.continuous.comp k.continuous).continuousAt
  let a' := fun p => (e (j (k p))).val
  have ta : Tendsto a' (𝓝 (wall z)) (𝓝 (e y).val) :=
    continuousAt_subtype_val.tendsto.comp ((e.continuousAt hx).tendsto.comp ty)
  have tg : Tendsto (G ∘ a') (𝓝 (wall z)) (𝓝 x.val) := by
    rw [← hv]
    exact (flat.symm.continuous.continuousAt.tendsto.comp
      (J.symm.continuousAt ht).tendsto).comp ta
  have near : ∀ᶠ t in 𝓝 x, J (flat t.val) = (e (i (d t))).val ∧ i (d t) ∈ e.source :=
    eq.and ((C.left.continuous.comp d.continuous).continuousAt.eventually
      (e.open_source.eventually_mem hx))
  rw [show 𝓝 x = comap Subtype.val (𝓝 x.val) from IsInducing.subtypeVal.nhds_eq_comap x] at near
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp near
  filter_upwards [ty.eventually (e.open_source.eventually_mem hx),
    ta.eventually (J.open_target.eventually_mem ht),tg hV] with p hp hpt hpg
  intro off
  by_contra! hle
  let t : Disk 2 := ⟨G (a' p),hle⟩
  obtain ⟨heq,hts⟩ := hsub (a := t) hpg
  have hmeet : i (d t) = j (k p) := by
    apply e.injOn hts hp
    apply Subtype.ext
    rw [← heq]
    change J (flat (flat.symm (J.symm (a' p)))) = a' p
    rw [flat.apply_symm_apply,J.right_inv hpt]
  obtain ⟨w,_,hw⟩ := (C.meet _ _).mp hmeet
  have hk : k p ∈ range wall := ⟨w,hw⟩
  rw [← H.walls] at hk
  obtain ⟨q,hq,hkq⟩ := hk
  exact off (k.injective hkq ▸ hq)


/-- Smoothness tested on arbitrary plots into the rounded surface. -/
def Reads (Y : Body.{u} 2) (f : Y.X → V 2) (y : Y.X) : Prop :=
  ∀ {n} {S : Set (Euclidean n)} {p : S → Y.X} {x : S}, p x = y →
    charts Y.smooth S p x → ambient f S p x

lemma scalar_plot {χ : Y.X → ℝ}
    (hs : PartitionData.ScalarSmooth Y.smooth.smoothStructure.val χ)
    {n} {S : Set (Euclidean n)} {p : S → Y.X} {x : S}
    (hp : charts Y.smooth S p x) : ambient χ S p x := by
  obtain ⟨e,he,hx⟩ := Y.smooth.smoothStructure.property.1.1 (p x)
  obtain ⟨U,ho,hu,C,hc,ec⟩ := (hs (p x)).2 e he hx
  obtain ⟨D,hD,hd,F,hF,ef⟩ := Surgery.Radial.ambient_comp
    (hp.2 e he hx) ho hu ((contDiff_apply ℝ _ 0).comp_contDiffOn hc)
  exact ⟨D,hD,hd,F,hF,ef.trans ((hp.1.eventually ec).mono fun _ h => congrFun h 0)⟩

lemma insert_patch {f g : Y.X → V 2} {K U : Set Y.X} (hk : IsCompact K)
    (ho : IsOpen U) (hku : K ⊆ U) (hf : ∀ y, Reads Y f y) (hg : ∀ y ∈ U, Reads Y g y) :
    ∃ h : Y.X → V 2, (∀ y, Reads Y h y) ∧
      (∀ y ∈ K, h =ᶠ[𝓝 y] g) ∧ ∀ y, (y ∈ U → f y = g y) → h y = f y := by
  obtain ⟨η,hη,_,hu,D,hD,hkd,hd⟩ := Differential.fixedCutoff Y.smooth K U hk ho hku
  let χ := fun y => (η y).val
  let h := fun y => f y + χ y • (g y - f y)
  have off : ∀ y ∉ tsupport χ, h y = f y := by
    intro y hy
    have hz : χ y = 0 := by_contra fun e => hy (subset_tsupport χ e)
    simp [h,hz]
  refine ⟨h,?_,?_,?_⟩
  · intro y n S p x ex hp
    obtain ⟨B,hB,hb,F,hF,eF⟩ := hf y ex hp
    by_cases ht : y ∈ tsupport χ
    · obtain ⟨A,hA,ha,G,hG,eG⟩ := hg y (hu ht) ex hp
      obtain ⟨V,hV,hv,C,hC,eC⟩ := scalar_plot (Y := Y) hη hp
      let W := B ∩ A ∩ V
      have hw : ContDiffOn ℝ ∞ F W := hF.mono (inter_subset_left.trans inter_subset_left)
      refine ⟨W,(hB.inter hA).inter hV,⟨⟨hb,ha⟩,hv⟩,fun t => F t + C t • (G t - F t),
        hw.add ((hC.mono inter_subset_right).smul
        ((hG.mono (inter_subset_left.trans inter_subset_right)).sub hw)),?_⟩
      filter_upwards [eF,eG,eC] with t h₁ h₂ h₃
      exact congrArg₂ (· + ·) h₁ (congrArg₂ (· • ·) h₃ (congrArg₂ (· - ·) h₂ h₁))
    · refine ⟨B,hB,hb,F,hF,eF.trans ?_⟩
      have hx : p x ∈ (tsupport χ)ᶜ := ex.symm ▸ ht
      exact (hp.1.eventually ((isClosed_tsupport χ).isOpen_compl.eventually_mem hx)).mono
        fun t ht => (off (p t) ht).symm
  · intro y hy
    filter_upwards [hD.mem_nhds (hkd hy)] with t ht
    simp [h,χ,hd t ht]
  · intro y e
    by_cases ht : y ∈ tsupport χ
    · simp [h,e (hu ht)]
    exact off y ht


lemma local_reader (C : CoreMaps A i j) (H : Fitted A b ρ d k) (x : Disk 2) :
    ∃ U : Set Y.X, IsOpen U ∧ i (d x) ∈ U ∧ ∃ g : Y.X → V 2,
      (∀ y ∈ U, Reads Y g y) ∧ ∀ t, i (d t) ∈ U → g (i (d t)) = t.val := by
  let f := i ∘ d
  have hf : IsEmbedding f := C.left.comp d.isEmbedding
  have hm : ∀ y, matchesAt (ambient Subtype.val) (charts Y.smooth) f y := by
    intro y n S l z hy
    exact (H.disk.1 y n S l z hy).trans (C.disk_plots (d y) n S (d ∘ l) z (congrArg d hy))
  obtain ⟨e,he,hx⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  obtain ⟨V,G,hV,hxV,hg,eg⟩ := read_model (Y := Y) hf hm he hx
  rw [hf.isInducing.nhds_eq_comap x] at eg
  obtain ⟨T,hT,ht⟩ := mem_comap.mp eg
  have hv : ContinuousAt (fun y => (e y).val) (f x) :=
    continuousAt_subtype_val.comp (e.continuousAt hx)
  obtain ⟨U,hu,ho,hxu⟩ := mem_nhds_iff.mp (inter_mem hT
    (inter_mem (e.open_source.mem_nhds hx) (hv.preimage_mem_nhds (hV.mem_nhds hxV))))
  refine ⟨U,ho,hxu,fun y => G (e y).val,?_,fun t h => ht (a := t) (hu h).1⟩
  intro y hy n S p z hz hp
  subst y
  exact Surgery.Radial.ambient_comp (hp.2 e he (hu hy).2.1) hV (hu hy).2.2 hg

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

theorem disk_reader (C : CoreMaps A i j) (H : Fitted A b ρ d k) :
    ∃ f : Y.X → V 2, (∀ y, Reads Y f y) ∧ ∀ t, f (i (d t)) = t.val := by
  let P := fun D : Set (Disk 2) => ∀ f : Y.X → V 2, (∀ y, Reads Y f y) →
    ∃ h : Y.X → V 2, (∀ y, Reads Y h y) ∧ (∀ t ∈ D, h (i (d t)) = t.val) ∧
      ∀ t, f (i (d t)) = t.val → h (i (d t)) = t.val
  suffices h : P univ by
    obtain ⟨f,hf,he,_⟩ := h (fun _ => 0) (by intro y n S p z hz hp; exact
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,.rfl⟩)
    exact ⟨f,hf,fun t => he t (mem_univ t)⟩
  apply IsCompact.induction_on (isCompact_univ (X := Disk 2)) (p := P)
  · exact fun f hf => ⟨f,hf,fun _ h => h.elim,fun _ e => e⟩
  · intro S T st ht f hf
    obtain ⟨g,hg,h1,h2⟩ := ht f hf
    exact ⟨g,hg,fun t h => h1 t (st h),h2⟩
  · intro S T hs ht f hf
    obtain ⟨g,hg,h1,h2⟩ := hs f hf
    obtain ⟨h,hh,h3,h4⟩ := ht g hg
    exact ⟨h,hh,fun t h => h.elim (fun e => h4 t (h1 t e)) (h3 t),fun t e => h4 t (h2 t e)⟩
  intro x _
  obtain ⟨U,ho,hx,g,hg,eg⟩ := local_reader C H x
  obtain ⟨B,hB,hb,hbu⟩ := exists_compact_between
    (isCompact_singleton (x := x)) (ho.preimage (C.left.continuous.comp d.continuous))
    (singleton_subset_iff.mpr hx)
  refine ⟨B,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hb (mem_singleton x))),?_⟩
  intro f hf
  obtain ⟨h,hh,h1,h2⟩ := insert_patch (Y := Y)
    (hB.image (C.left.continuous.comp d.continuous)) ho (image_subset_iff.mpr hbu) hf hg
  exact ⟨h,hh,fun t ht => (h1 _ (mem_image_of_mem _ ht)).eq_of_nhds.trans (eg t (hbu ht)),
    fun t e => (h2 _ (fun hu => e.trans (eg t hu).symm)).trans e⟩


def cornerRegion (A : Attachment W Y a) (s : ℝ) : Set Y.X :=
  A.rounding.chart '' {p | p.2.val ∈ square s}

lemma corner_open (A : Attachment W Y a) (s : ℝ) : IsOpen (cornerRegion A s) := by
  have ho : IsOpen (square s) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  exact A.rounding.product.1.isOpenMap _ (ho.preimage (continuous_subtype_val.comp continuous_snd))

def cornerValue (b : Prop) [Decidable b] (t : V 1 × V 1 × Plane) : V 2 :=
  !₂[t.1 0 * X t.2.2.1 t.2.2.2, σ b (t.1 0) * Z (t.2.1 0) t.2.2.2]

lemma corner_smooth (b : Prop) [Decidable b] :
    ContDiffOn ℝ ∞ (cornerValue b) {t | t.2.2 ∈ regularBox} := by
  let U : Set (V 1 × V 1 × Plane) := {t | t.2.2 ∈ regularBox}
  have hx : ContDiffOn ℝ ∞ (fun t => X t.2.2.1 t.2.2.2) U := by
    unfold X
    apply ContDiffOn.sqrt (by fun_prop)
    exact fun t ht => ne_of_gt ht.1
  have hz : ContDiffOn ℝ ∞ (fun t => Z (t.2.1 0) t.2.2.2) U := by
    unfold Z
    apply ContDiffOn.mul (by fun_prop)
    apply ContDiffOn.sqrt (by fun_prop)
    exact fun t ht => ne_of_gt ht.2
  have hσ : ContDiffOn ℝ ∞ (fun t => σ b (t.1 0)) U := by
    unfold σ
    split <;> fun_prop
  have hf : ContDiffOn ℝ ∞ (fun t => flat (cornerValue b t)) U := by
    apply contDiffOn_pi.mpr
    intro l
    fin_cases l
    · exact ContDiffOn.mul (f := fun t => t.1 0) (by fun_prop) hx
    · exact hσ.mul hz
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    flat.symm.contDiff.comp_contDiffOn hf

def cornerRead (A : Attachment W Y a) (b : Prop) [Decidable b] : Y.X → V 2 :=
  Function.extend A.rounding.chart
    (fun p => diskVec b p.1 p.2.val.1 p.2.val.2) (fun _ => 0)

lemma cornerRead_eq (A : Attachment W Y a) (b : Prop) [Decidable b]
    (p : Rim 1 1 × A.rounding.domain) :
    cornerRead A b (A.rounding.chart p) = diskVec b p.1 p.2.val.1 p.2.val.2 :=
  A.rounding.product.1.injective.extend_apply _ _ _


lemma small_regular (hρ : ρ < 1/100) {p : Plane} (hp : p ∈ square ρ) :
    p ∈ regularBox := by
  have h1 := abs_lt.mp hp.1
  have h2 := abs_lt.mp hp.2
  unfold regularBox c
  exact ⟨by linarith,by linarith⟩

lemma reads_corner (A : Attachment W Y a) (b : Prop) [Decidable b] (hρ : ρ < 1/100) :
    ∀ y ∈ cornerRegion A ρ, Reads Y (cornerRead A b) y := by
  rintro _ ⟨q,hq,rfl⟩ n S p x hx hp
  let R := A.rounding
  have : Nonempty (Rim 1 1 × R.domain) := ⟨q⟩
  let l := Function.invFun R.chart ∘ p
  have he : R.chart ∘ l =ᶠ[𝓝 x] p := by
    have hr : p x ∈ range R.chart := ⟨q,hx.symm⟩
    exact (hp.1.eventually (R.product.1.isOpen_range.eventually_mem hr)).mono
      (fun _ h => Function.invFun_eq h)
  have hl : l x = q := R.product.1.injective (he.eq_of_nhds.trans hx)
  have ht := (R.product.2 q n S l x hl).mpr ((DGlue.chartsCongr Y.smooth he).mpr hp)
  have ho : IsOpen regularBox :=
    (isOpen_lt continuous_const ((continuous_const.add continuous_snd).sub continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.sub continuous_snd))
  have hx' : (l x).2.val ∈ regularBox := hl.symm ▸ small_regular hρ (p := q.2.val) hq
  let I : Rim 1 1 × R.domain → V 1 × V 1 × Plane := fun t => (t.1.1.val,t.1.2.val,t.2.val)
  obtain ⟨U,hu,hm,F,hF,eF⟩ := Surgery.Radial.ambient_comp (i := I) (f := l) ht
    (ho.preimage (continuous_snd.comp continuous_snd)) hx' (corner_smooth b)
  refine ⟨U,hu,hm,F,hF,eF.trans ?_⟩
  filter_upwards [he] with y hy
  exact (cornerRead_eq A b (l y)).symm.trans (congrArg (cornerRead A b) hy)

lemma corner_agrees (C : CoreMaps A i j) (H : Fitted A b ρ d k) (t : Disk 2)
    (ht : i (d t) ∈ cornerRegion A ρ) : cornerRead A b (i (d t)) = t.val := by
  obtain ⟨⟨r,q⟩,hq,he⟩ := ht
  let R := A.rounding
  have sq : q.val ∈ square R.radius := by
    have hd : q.val ∈ R.domain := q.property
    have hshape (p : Plane) (h : p ∈ R.domain) : p ∈ square R.radius := by rw [R.shape] at h; exact h.1
    exact hshape _ hd
  have hpos : 0 ≤ q.val.1 := by
    by_contra! hn
    have hv : 0 ≤ q.val.2 := by
      by_contra! hv
      have hy : i (d t) ∈ range i ∪ range j := Or.inl (mem_range_self _)
      rw [C.cover] at hy
      exact hy ⟨(r,q),⟨hn,hv⟩,he⟩
    let p : quadrant R.radius := ⟨q.val,sq,hn.le,hv⟩
    obtain ⟨w,hw,ew⟩ := C.bandCoord (r,p)
    have ew' : j (R.right (r,p)) = i (d t) := by
      rw [show w = q from Subtype.ext hw] at ew
      exact ew.trans he
    obtain ⟨z,_,hz⟩ := (C.meet _ _).mp ew'.symm
    exact hn.ne ((R.rightWall (r,p)).mp ⟨z,hz⟩)
  let p : leftHalf R.radius := ⟨q.val,sq,hpos⟩
  obtain ⟨w,hw,ew⟩ := C.diskCoord (r,p)
  rw [show w = q from Subtype.ext hw] at ew
  have hd : d.symm (R.left (r,p)) = t := d.symm_apply_eq.mpr (C.left.injective (ew.trans he))
  rw [← he,cornerRead_eq]
  exact (H.left r p hq).symm.trans (congrArg Subtype.val hd)

def closedBox (s : ℝ) : Set Plane := Icc (-s) s ×ˢ Icc (-s) s

lemma closedBox_sub {s : ℝ} (hs : s < ρ) : closedBox s ⊆ square ρ := by
  intro p hp
  exact ⟨abs_lt.mpr ⟨(neg_lt_neg hs).trans_le hp.1.1,hp.1.2.trans_lt hs⟩,
    abs_lt.mpr ⟨(neg_lt_neg hs).trans_le hp.2.1,hp.2.2.trans_lt hs⟩⟩

lemma compact_corner (A : Attachment W Y a) {s : ℝ} (hs : s < A.rounding.radius) :
    IsCompact (A.rounding.chart '' {p | p.2.val ∈ closedBox s}) := by
  let R := A.rounding
  have hc : IsCompact (closedBox s ∩ R.domain) := by
    have he : closedBox s ∩ R.domain =
        closedBox s ∩ {p | R.graph (p.1-p.2) ≤ p.1+p.2} := by
      rw [R.shape]
      ext p
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,closedBox_sub hs h.1,h.2⟩⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (R.smooth.continuous.comp (continuous_fst.sub continuous_snd))
        (continuous_fst.add continuous_snd))
  have hd : IsCompact {q : R.domain | q.val ∈ closedBox s} := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert hc using 1
    ext p
    exact ⟨by rintro ⟨q,hq,rfl⟩; exact ⟨hq,q.property⟩,fun h => ⟨⟨p,h.2⟩,h.1,rfl⟩⟩
  have ht := (isCompact_univ (X := Rim 1 1)).prod hd
  apply IsCompact.image _ R.product.1.continuous
  simpa [Set.prod_eq] using ht


structure Reader (A : Attachment W Y a) (i : W.X → Y.X) (j : Handle 1 1 → Y.X)
    (b : Prop) [Decidable b] (ρ : ℝ) (d : Disk 2 ≃ₜ W.X) (f : Y.X → V 2) : Prop where
  smooth : ∀ y, Reads Y f y
  disk : ∀ x, f (i (d x)) = x.val
  band : ∀ (r : Rim 1 1) (p : quadrant A.rounding.radius), p.val ∈ closedBox (3*ρ/4) →
    f (j (A.rounding.right (r,p))) = diskVec b r p.val.1 p.val.2

theorem relative_reader (hρ : 0 < ρ) (hs : ρ < min A.rounding.radius (1/100))
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) :
    ∃ f, Reader A i j b ρ d f := by
  obtain ⟨g,hg,eg⟩ := disk_reader C H
  have ht : 3*ρ/4 < ρ := by linarith
  have sub : A.rounding.chart '' {p | p.2.val ∈ closedBox (3*ρ/4)} ⊆ cornerRegion A ρ :=
    image_mono fun _ hp => closedBox_sub ht hp
  obtain ⟨f,hf,hc,ef⟩ := insert_patch (Y := Y) (compact_corner A (ht.trans (lt_min_iff.mp hs).1))
    (corner_open A ρ) sub hg (reads_corner A b (lt_min_iff.mp hs).2)
  refine ⟨f,hf,fun x => (ef _ (fun h => (eg x).trans (corner_agrees C H x h).symm)).trans (eg x),?_⟩
  intro r p hp
  obtain ⟨q,hq,eq⟩ := C.bandCoord (r,p)
  change q.val = p.val at hq
  have hmem : (r,q) ∈ {p : Rim 1 1 × A.rounding.domain | p.2.val ∈ closedBox (3*ρ/4)} := by
    change q.val ∈ closedBox (3*ρ/4)
    rwa [hq]
  rw [eq,(hc _ (mem_image_of_mem _ hmem)).eq_of_nhds,cornerRead_eq]
  change diskVec b r q.val.1 q.val.2 = _
  rw [hq]

def modelRead (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) (t : V 2) : Plane :=
  let z := σ b (ξ.val 0) * t 1
  (ξ.val 0 * (2 - ξ.val 0 * t 0) / (2 - L z), z/c)

def rect (x : Handle 1 1) : Plane := (x.1.val 0,x.2.val 0)

lemma modelRead_diskVec (b : Prop) [Decidable b] (r : Rim 1 1) (u v : ℝ) :
    modelRead b r.1 (diskVec b r u v) =
      ((bandVec r u v).1 0,(bandVec r u v).2 0) := by
  let z := Z (r.2.val 0) v
  let s := σ b (r.1.val 0)
  change (r.1.val 0 * (2-r.1.val 0 * (r.1.val 0 * X u v)) / (2-L (s*(s*z))),s*(s*z)/c) =
    (r.1.val 0 * (2-X u v)/(2-L z),z/c)
  rw [← mul_assoc s,← sq,show s^2 = 1 from σ_sq b r.1,one_mul,
    ← mul_assoc (r.1.val 0) (r.1.val 0),← sq, sign_sq,one_mul]

lemma near_right {f : Y.X → V 2} (h : Reader A i j b ρ d f) (H : Fitted A b ρ d k)
    (hρ : 0 < ρ) (r : Rim 1 1) (p : quadrant A.rounding.radius)
    (hp : p.val ∈ square (3*ρ/4)) :
    ∀ᶠ x in 𝓝 (k.symm (A.rounding.right (r,p))), modelRead b r.1 (f (j (k x))) = rect x := by
  let R := A.rounding
  have ho : IsOpen (square (3*ρ/4)) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  have hr : IsOpen ({r} : Set (Rim 1 1)) := by
    simpa using (sign_open r.1).prod (sign_open r.2)
  let U := ({r} : Set (Rim 1 1)) ×ˢ {q : quadrant R.radius | q.val ∈ square (3*ρ/4)}
  have hu : IsOpen U := hr.prod (ho.preimage continuous_subtype_val)
  have he := k.symm.isOpenEmbedding.comp R.rightProduct.1
  filter_upwards [(he.isOpenMap _ hu).mem_nhds (mem_image_of_mem _ (show (r,p) ∈ U from ⟨rfl,hp⟩))]
  rintro _ ⟨⟨s,q⟩,⟨hs,hq⟩,rfl⟩
  change s = r at hs
  subst s
  change q.val ∈ square (3*ρ/4) at hq
  have ht : 3*ρ/4 < ρ := by linarith
  have heq := H.right r q ⟨hq.1.trans ht,hq.2.trans ht⟩
  have hcl : q.val ∈ closedBox (3*ρ/4) :=
    ⟨Ioo_subset_Icc_self (abs_lt.mp hq.1),Ioo_subset_Icc_self (abs_lt.mp hq.2)⟩
  simp only [Function.comp_apply,Homeomorph.apply_symm_apply]
  rw [h.band r q hcl,modelRead_diskVec]
  exact congrArg (fun t : V 1 × V 1 => (t.1 0,t.2 0)) heq.symm


def gap (t : ℝ) := c^2 - (c*t)^2

lemma disk1_bounds (t : Disk 1) : (t.val 0)^2 ≤ 1 := by
  have h : ‖t.val‖^2 ≤ 1 := by nlinarith [t.property, norm_nonneg t.val]
  simpa [EuclideanSpace.real_norm_sq_eq] using h

lemma gap_nonneg (t : Disk 1) : 0 ≤ gap (t.val 0) := by
  unfold gap c
  nlinarith [disk1_bounds t]

lemma L_bounds (t : Disk 1) : 0 < L (c*t.val 0) ∧ L (c*t.val 0) ≤ 1 := by
  unfold L c
  exact ⟨Real.sqrt_pos.mpr (by nlinarith [disk1_bounds t]),
    Real.sqrt_le_iff.mpr ⟨one_pos.le,by nlinarith⟩⟩

lemma Reader.wall_value {f : Y.X → V 2} (h : Reader A i j b ρ d f) (C : CoreMaps A i j)
    (H : Fitted A b ρ d k) (z : Wall 1 1) :
    modelRead b z.1 (f (j (k (wall z)))) = rect (wall z) := by
  rw [← seam_eq C H z,h.disk]
  let s := σ b (z.1.val 0)
  let t := z.2.val 0
  have ht : s * (s*c*t) = c*t := by
    rw [← mul_assoc,← mul_assoc,← sq,show s^2 = 1 from σ_sq b z.1,one_mul]
  change (z.1.val 0 * (2-z.1.val 0*(z.1.val 0*Real.sqrt (1-c^2*t^2))) / (2-L (s*(s*c*t))),
    s*(s*c*t)/c) = (z.1.val 0,t)
  rw [ht,← mul_pow,← mul_assoc (z.1.val 0) (z.1.val 0),← sq,sign_sq,one_mul,
    mul_div_cancel_left₀ _ (show c ≠ 0 by unfold c; norm_num)]
  have he : 2-L (c*t) ≠ 0 := by
    have hl : L (c*t) ≤ 1 := (L_bounds z.2).2
    linarith
  exact Prod.ext (mul_div_cancel_right₀ _ he) rfl

lemma Reader.fixed_end {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (H : Fitted A b ρ d k) (hρ : 0 < ρ) (hs : ρ < min A.rounding.radius (1/100))
    (z : Wall 1 1) (hz : gap (z.2.val 0) < 3*ρ/4) :
    ∀ᶠ x in 𝓝 (wall z), modelRead b z.1 (f (j (k x))) = rect x := by
  let t := z.2.val 0
  let v := gap t
  have hv : 0 ≤ v := gap_nonneg z.2
  have ht : t ≠ 0 := by
    intro he
    change gap t < _ at hz
    rw [he] at hz
    unfold gap c at hz
    linarith [(lt_min_iff.mp hs).2]
  have hc : 0 < c := by unfold c; norm_num
  obtain ⟨η,hη⟩ : ∃ η : HandleData.Sphere 1, 0 < η.val 0 * (c*t) := by
    rcases lt_or_gt_of_ne ht with hn|hn
    · refine ⟨⟨!₂[-1],?_⟩,show 0 < (-1:ℝ)*(c*t) by nlinarith⟩
      simp [EuclideanSpace.norm_eq]
    · refine ⟨⟨!₂[1],?_⟩,show 0 < (1:ℝ)*(c*t) by nlinarith⟩
      simp [EuclideanSpace.norm_eq]
  have hZ : Z (η.val 0) v = c*t := by
    unfold Z
    have he : c^2-v = (η.val 0*(c*t))^2 := by
      rw [mul_pow,sign_sq]
      unfold v gap
      ring
    rw [he,Real.sqrt_sq hη.le,← mul_assoc,← sq,sign_sq,one_mul]
  have hX : X 0 v = L (c*t) := by
    unfold X L v gap
    congr 1
    ring
  have hr : 3*ρ/4 < ρ := by linarith
  have hR := hr.trans (lt_min_iff.mp hs).1
  have hv' : |v| < 3*ρ/4 := (abs_of_nonneg hv).trans_lt hz
  have hp : ((0,v) : Plane) ∈ square (3*ρ/4) := ⟨by simpa using (show 0 < 3*ρ/4 by positivity),hv'⟩
  let p : quadrant A.rounding.radius :=
    ⟨(0,v),⟨hp.1.trans hR,hp.2.trans hR⟩,le_rfl,hv⟩
  let r : Rim 1 1 := (z.1,η)
  have e := H.right r p ⟨hp.1.trans hr,hp.2.trans hr⟩
  have he : bandVec r 0 v = ((wall z).1.val,(wall z).2.val) := by
    have hl : L (c*t) ≤ 1 := (L_bounds z.2).2
    change (!₂[z.1.val 0 * (2-X 0 v)/(2-L (Z (η.val 0) v))],!₂[Z (η.val 0) v/c]) =
      (z.1.val,z.2.val)
    rw [hX,hZ,mul_div_cancel_right₀ _ (show 2-L (c*t) ≠ 0 by linarith),mul_div_cancel_left₀ _ hc.ne']
    apply Prod.ext <;> ext l <;> fin_cases l <;> rfl
  have eq : k.symm (A.rounding.right (r,p)) = wall z :=
    Prod.ext (Subtype.ext (congrArg Prod.fst (e.trans he))) (Subtype.ext (congrArg Prod.snd (e.trans he)))
  have hh := near_right h H hρ r p hp
  rwa [eq] at hh


lemma Reads.chart_germ {f : Y.X → V 2} {y : Y.X} (hf : Reads Y f y)
    {e : ModelData.ModelChart 2 Y.kind Y.X} (he : e ∈ Y.smooth.smoothStructure.val)
    (hy : y ∈ e.source) :
    ∃ (U : Set (Euclidean 2)) (G : Euclidean 2 → Euclidean 2), IsOpen U ∧
      (e y).val ∈ U ∧ ContDiffOn ℝ ∞ G U ∧ ∀ᶠ t in 𝓝 y, G (e t).val = flat (f t) := by
  have hp : charts Y.smooth (ModelData.modelSet 2 Y.kind) e.symm (e y) :=
    (DGlue.testChart Y.smooth he _ e.symm (e y) (e.map_target (e.map_source hy))).mpr
      ⟨e.symm.continuousAt (e.map_source hy),univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
        (e.open_target.eventually_mem (e.map_source hy)).mono
          fun _ ht => congrArg Subtype.val (e.right_inv ht).symm⟩
  obtain ⟨U,ho,hu,G,hG,eG⟩ := hf (e.left_inv hy) hp
  refine ⟨U,flat ∘ G,ho,hu,flat.contDiff.comp_contDiffOn hG,?_⟩
  filter_upwards [(e.continuousAt hy).eventually eG,e.open_source.eventually_mem hy] with t ht ht'
  exact congrArg flat (ht.trans (congrArg f (e.left_inv ht')))

lemma ball_derivative {T : Euclidean 2 → Euclidean 2} {x : Disk 2}
    (hT : DifferentiableAt ℝ T (flat x.val))
    (ht : ∀ᶠ t in 𝓝 x, T (flat t.val) = flat t.val) :
    fderiv ℝ T (flat x.val) = ContinuousLinearMap.id ℝ _ := by
  let l : ball2 → Disk 2 := fun q => ⟨flat.symm q.val,q.property⟩
  let z : ball2 := ⟨flat x.val,by
    change ‖flat.symm (flat x.val)‖ ≤ 1
    rw [flat.symm_apply_apply]
    exact x.property⟩
  have hl : l z = x := Subtype.ext (flat.symm_apply_apply _)
  have cl : Continuous l := by unfold l; fun_prop
  have tl : Tendsto l (𝓝 z) (𝓝 x) := by simpa only [hl] using (cl.continuousAt (x := z)).tendsto
  have eq : T =ᶠ[𝓝[ball2] z.val] id := by
    apply (eventually_nhds_subtype_iff ball2 z (fun q => T q = q)).mp
    filter_upwards [tl.eventually ht] with q hq
    change T (flat (flat.symm q.val)) = flat (flat.symm q.val) at hq
    rwa [flat.apply_symm_apply] at hq
  exact (ball2_unique _ z.property).eq (hT.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    eq.symm (eq.eq_of_nhdsWithin z.property).symm) (hasFDerivAt_id _).hasFDerivWithinAt

theorem Reader.inverse_chart {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k)
    {e : ModelData.ModelChart 2 Y.kind Y.X} (he : e ∈ Y.smooth.smoothStructure.val)
    {x : Disk 2} (hx : i (d x) ∈ e.source) :
    ∃ (U : Set Y.X) (K : OpenPartialHomeomorph (Euclidean 2) (Euclidean 2)),
      IsOpen U ∧ i (d x) ∈ U ∧ ContDiffOn ℝ ∞ K K.source ∧ ContDiffOn ℝ ∞ K.symm K.target ∧
      ∀ y ∈ U, y ∈ e.source ∧ (e y).val ∈ K.source ∧ K (e y).val = flat (f y) := by
  let y := i (d x)
  obtain ⟨B,F,hB,hy,hF,eF⟩ := Reads.chart_germ (Y := Y) (h.smooth y) he hx
  obtain ⟨J,hJ,hj,_,ej⟩ := disk_extension C H he hx
  have h0 : J (flat x.val) = (e y).val := ej.self_of_nhds
  have dJ := (hj.contDiffAt (J.open_source.mem_nhds hJ)).differentiableAt (by simp)
  have dF : DifferentiableAt ℝ F (J (flat x.val)) := by
    rw [h0]
    exact (hF.contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp)
  have hd := dF.hasFDerivAt.comp (flat x.val) dJ.hasFDerivAt
  have hid : fderiv ℝ (F ∘ J) (flat x.val) = ContinuousLinearMap.id ℝ _ := by
    apply ball_derivative hd.differentiableAt
    have ht : Tendsto (i ∘ d) (𝓝 x) (𝓝 y) := (C.left.continuous.comp d.continuous).continuousAt
    filter_upwards [ej,ht.eventually eF] with t et et'
    exact (congrArg F et).trans (et'.trans (congrArg flat (h.disk t)))
  have inv := hd.fderiv.symm.trans hid
  rw [h0] at inv
  have surj : Function.Surjective (fderiv ℝ F (e y).val) :=
    fun v => ⟨fderiv ℝ J (flat x.val) v,DFunLike.congr_fun inv v⟩
  have inj : Function.Injective (fderiv ℝ F (e y).val) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ F (e y).val).toLinearMap)).mpr surj
  obtain ⟨K,hK,eK,hKi⟩ := Surgery.Radial.smoothInverse hB hF hy inj
  let L' := K.restrOpen B hB
  have hw : (e y).val ∈ L'.source := ⟨hK,hy⟩
  have ct := continuousAt_subtype_val.comp (e.continuousAt hx)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) (inter_mem
      (ct.preimage_mem_nhds (L'.open_source.mem_nhds hw)) eF))
  refine ⟨U,L',ho,hu,?_,hKi.mono (fun _ ht => ht.1),?_⟩
  · change ContDiffOn ℝ ∞ K (K.source ∩ B)
    rw [eK]
    exact hF.mono inter_subset_right
  intro t ht
  exact ⟨(hU ht).1,(hU ht).2.1,(congrFun eK _).trans (hU ht).2.2⟩


structure LocalReader (Y : Body.{u} 2) (f : Y.X → V 2) (U : Set Y.X) : Prop where
  op : IsOpen U
  inj : InjOn f U
  cont : ∀ y ∈ U, ContinuousAt f y
  lift : ∀ {T : Type} [TopologicalSpace T] {p : T → Y.X} {x : T},
    (∀ᶠ t in 𝓝 x, p t ∈ U) → ContinuousAt (f ∘ p) x → ContinuousAt p x
  recover : ∀ {n} {S : Set (Euclidean n)} {p : S → Y.X} {x : S},
    (∀ᶠ t in 𝓝 x, p t ∈ U) → ambient f S p x → charts Y.smooth S p x

lemma Reader.local_coordinates {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) (x : Disk 2) :
    ∃ U, i (d x) ∈ U ∧ LocalReader Y f U := by
  obtain ⟨e,he,hx⟩ := Y.smooth.smoothStructure.property.1.1 (i (d x))
  obtain ⟨U,K,ho,hu,hK,hI,eq⟩ := h.inverse_chart C H he hx
  have inv (y) (hy : y ∈ U) : flat (f y) ∈ K.target ∧ K.symm (flat (f y)) = (e y).val := by
    rw [← (eq y hy).2.2]
    exact ⟨K.map_source (eq y hy).2.1,K.left_inv (eq y hy).2.1⟩
  refine ⟨U,hu,ho,?_,?_,?_,?_⟩
  · intro y hy z hz ey
    apply e.injOn (eq y hy).1 (eq z hz).1
    apply Subtype.ext
    rw [← (inv y hy).2,← (inv z hz).2,ey]
  · intro y hy
    have ct := continuousAt_subtype_val.comp (e.continuousAt (eq y hy).1)
    have cc := (K.continuousAt (eq y hy).2.1).comp (f := Subtype.val ∘ e) ct
    apply (flat.symm.continuous.continuousAt.comp (f := K ∘ Subtype.val ∘ e) cc).congr
    filter_upwards [ho.mem_nhds hy] with z hz
    exact (congrArg flat.symm (eq z hz).2.2).trans (flat.symm_apply_apply _)
  · intro T _ p z hp hg
    have hz := hp.self_of_nhds
    have ct : ContinuousAt (flat ∘ f ∘ p) z := flat.continuous.continuousAt.comp hg
    have ce : ContinuousAt (e ∘ p) z := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      apply ((K.symm.continuousAt (inv _ hz).1).comp (f := flat ∘ f ∘ p) ct).congr
      exact hp.mono fun _ ht => (inv _ ht).2
    exact ((e.symm.continuousAt (e.map_source (eq _ hz).1)).comp (f := e ∘ p) ce).congr
      (hp.mono fun _ ht => e.left_inv (eq _ ht).1)
  intro n S p z hp hg
  have hz := hp.self_of_nhds
  have hk : ContDiffOn ℝ ∞ (K.symm ∘ flat) (flat ⁻¹' K.target) :=
    hI.comp flat.contDiff.contDiffOn (fun _ ht => ht)
  obtain ⟨B,hB,hb,F,hF,eF⟩ := Surgery.Radial.ambient_comp hg
    (K.open_target.preimage flat.continuous) (inv _ hz).1 hk
  have plot : ambient (fun t => (e t).val) S p z :=
    ⟨B,hB,hb,F,hF,eF.trans (hp.mono fun _ ht => (inv _ ht).2)⟩
  refine (DGlue.testChart Y.smooth he S p z (eq _ hz).1).mpr ⟨?_,plot⟩
  have ce : ContinuousAt (e ∘ p) z := by
    obtain ⟨D,hD,hd,G,hG,eG⟩ := plot
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact ((hG.continuousOn.continuousAt (hD.mem_nhds hd)).comp
      continuousAt_subtype_val).congr eG
  exact ((e.symm.continuousAt (e.map_source (eq _ hz).1)).comp (f := e ∘ p) ce).congr
    (hp.mono fun _ ht => e.left_inv (eq _ ht).1)


def frame (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) : Plane ≃L[ℝ] V 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[ξ.val 0 * p.1, σ b (ξ.val 0) * p.2]
      invFun := fun q => (ξ.val 0 * q 0, σ b (ξ.val 0) * q 1)
      map_add' := by
        intro p q
        ext l
        fin_cases l <;> simp [mul_add]
      map_smul' := by
        intro t p
        ext l
        fin_cases l <;> simp <;> ring
      left_inv := by
        intro p
        change (ξ.val 0 * (ξ.val 0 * p.1),σ b (ξ.val 0) * (σ b (ξ.val 0) * p.2)) = p
        rw [← mul_assoc,← sq,sign_sq,one_mul,← mul_assoc,← sq,σ_sq,one_mul]
      right_inv := by
        intro p
        change !₂[ξ.val 0 * (ξ.val 0 * p 0),σ b (ξ.val 0) * (σ b (ξ.val 0) * p 1)] = p
        rw [← mul_assoc,← sq,sign_sq,one_mul,← mul_assoc,← sq,σ_sq,one_mul]
        ext l
        fin_cases l <;> rfl }

lemma LocalReader.section_product {f : Y.X → V 2} {U : Set Y.X} (h : LocalReader Y f U)
    (hs : ∀ y, Reads Y f y) (E : Plane ≃L[ℝ] V 2)
    {D : Set Plane} (ho : IsOpen D) (s : D → Y.X) (hu : ∀ p, s p ∈ U)
    (he : ∀ p, f (s p) = E p.val) :
    openProduct (ambient Subtype.val) (charts Y.smooth) s := by
  have eq : f ∘ s = E ∘ Subtype.val := funext he
  have cs : Continuous s := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply h.lift (Eventually.of_forall hu)
    rw [eq]
    exact (E.continuous.comp continuous_subtype_val).continuousAt
  have inj : Function.Injective s :=
    fun p q e => Subtype.ext (E.injective ((he p).symm.trans ((congrArg f e).trans (he q))))
  have op : IsOpenMap s := by
    intro S hS
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p,hp,rfl⟩
    have ha := E.toHomeomorph.isOpenMap _ (ho.isOpenEmbedding_subtypeVal.isOpenMap _ hS)
    have ht : f (s p) ∈ E '' (Subtype.val '' S) := ⟨_,⟨p,hp,rfl⟩,(he p).symm⟩
    filter_upwards [h.op.mem_nhds (hu p),(h.cont _ (hu p)).preimage_mem_nhds (ha.mem_nhds ht)]
    rintro y hy ⟨_,⟨q,hq,rfl⟩,eq'⟩
    exact ⟨q,hq,h.inj (hu q) hy ((he q).trans eq')⟩
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap cs inj op,?_⟩
  intro p n S v x _
  constructor
  · intro hv
    apply h.recover (Eventually.of_forall (fun t => hu (v t)))
    obtain ⟨B,hB,hb,F,hF,eF⟩ := Surgery.Radial.ambient_comp hv isOpen_univ (mem_univ _)
      E.contDiff.contDiffOn
    exact ⟨B,hB,hb,F,hF,eF.trans (Eventually.of_forall (fun t => (he (v t)).symm))⟩
  intro hv
  obtain ⟨B,hB,hb,F,hF,eF⟩ := Surgery.Radial.ambient_comp
    (hs _ (p := s ∘ v) (x := x) rfl hv) isOpen_univ (mem_univ _) E.symm.contDiff.contDiffOn
  exact ⟨B,hB,hb,F,hF,eF.trans (Eventually.of_forall fun t =>
    (congrArg E.symm (he (v t))).trans (E.symm_apply_apply _))⟩

def outRect (ξ : HandleData.Sphere 1) (p : Plane) : Plane :=
  (ξ.val 0 * (2-p.1)/(2-L p.2),p.2/c)

lemma modelRead_frame (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) (p : Plane) :
    modelRead b ξ (frame b ξ p) = outRect ξ p := by
  change (ξ.val 0 * (2-ξ.val 0*(ξ.val 0*p.1)) /
    (2-L (σ b (ξ.val 0)*(σ b (ξ.val 0)*p.2))),σ b (ξ.val 0)*(σ b (ξ.val 0)*p.2)/c) = _
  rw [← mul_assoc (ξ.val 0) (ξ.val 0),← sq,sign_sq,one_mul,
    ← mul_assoc (σ b (ξ.val 0)),← sq,σ_sq,one_mul]
  rfl

lemma modelRead_unique (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) {p : Plane}
    (_hp : p ∈ window) {v : V 2} (h : modelRead b ξ v = outRect ξ p) : v = frame b ξ p := by
  obtain ⟨q,rfl⟩ := (frame b ξ).surjective v
  rw [modelRead_frame] at h
  have hc : c ≠ 0 := by unfold c; norm_num
  have h2 : q.2 = p.2 := (div_left_inj' hc).mp (congrArg Prod.snd h)
  have hh : ξ.val 0 * (2-q.1)/(2-L q.2) = ξ.val 0 * (2-p.1)/(2-L p.2) := congrArg Prod.fst h
  rw [h2] at hh
  have hl : L p.2 ≤ 1 := Real.sqrt_le_iff.mpr ⟨one_pos.le,by nlinarith⟩
  have hn : ξ.val 0 ≠ 0 := by nlinarith [sign_sq ξ]
  have h1 := mul_left_cancel₀ hn ((div_left_inj' (show 2-L p.2 ≠ 0 by linarith)).mp hh)
  exact congrArg (frame b ξ) (Prod.ext (by linarith) h2)


lemma rect_embedding : IsEmbedding rect := by
  let l : Plane → V 1 × V 1 := fun p => (!₂[p.1],!₂[p.2])
  have c1 : Continuous (fun t : ℝ => (!₂[t] : V 1)) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    fin_cases i
    exact continuous_id
  have cl : Continuous l := (c1.comp continuous_fst).prodMk (c1.comp continuous_snd)
  have he : l ∘ rect = Prod.map (Subtype.val : Disk 1 → V 1) (Subtype.val : Disk 1 → V 1) := by
    funext p
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  apply IsEmbedding.of_comp (g := l) (by unfold rect; fun_prop) cl
  rw [he]
  exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

lemma vector1 (t : ℝ) (h : |t| ≤ 1) : ‖(!₂[t] : V 1)‖ ≤ 1 := by
  simpa [EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs] using h

lemma window_open : IsOpen window :=
  (isOpen_lt continuous_snd.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

lemma outRect_cont (ξ : HandleData.Sphere 1) : Continuous (outRect ξ) := by
  have hd (z : ℝ) : 2-L z ≠ 0 := by
    have hl : L z ≤ 1 := Real.sqrt_le_iff.mpr ⟨one_pos.le,by nlinarith⟩
    linarith
  exact ((continuous_const.mul (continuous_const.sub continuous_fst)).div
    (continuous_const.sub (show Continuous (fun t : Plane => L t.2) by unfold L; fun_prop))
    (fun p => hd _)).prodMk (continuous_snd.div_const _)

lemma left_mem (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) {p : Plane}
    (hp : p ∈ window) (hl : p.1 ≤ L p.2) : ‖frame b ξ p‖ ≤ 1 := by
  have he : ‖frame b ξ p‖^2 = (frame b ξ p 0)^2 + (frame b ξ p 1)^2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change ‖frame b ξ p‖^2 = (ξ.val 0*p.1)^2 + (σ b (ξ.val 0)*p.2)^2 at he
  rw [mul_pow,mul_pow,sign_sq,σ_sq] at he
  nlinarith [hp.2.1,(win_sq hp).2.2]

lemma right_mem (ξ : HandleData.Sphere 1) {p : Plane}
    (hp : p ∈ window) (hr : L p.2 ≤ p.1) : ∃ q, rect q = outRect ξ p := by
  have hc : 0 < c := by unfold c; norm_num
  have h1 : |(outRect ξ p).1| ≤ 1 := by
    have he : |ξ.val 0| = 1 := by nlinarith [sq_abs (ξ.val 0),sign_sq ξ,abs_nonneg (ξ.val 0)]
    have h2 : 0 < 2-p.1 := by linarith [hp.2.2]
    have h3 : 0 < 2-L p.2 := by linarith
    change |ξ.val 0 * (2-p.1)/(2-L p.2)| ≤ 1
    rw [abs_div,abs_mul,he,one_mul,abs_of_pos h2,abs_of_pos h3,div_le_one h3]
    linarith
  have h2 : |(outRect ξ p).2| ≤ 1 := by
    change |p.2/c| ≤ 1
    rw [abs_div,abs_of_pos hc,div_le_one hc]
    exact hp.1.le
  exact ⟨(⟨_,vector1 _ h1⟩,⟨_,vector1 _ h2⟩),rfl⟩

lemma frame_at_wall (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1)
    {z : ℝ} (hz : |z| < c) :
    frame b ξ (L z,z) = (standard b (ξ,heightPoint z hz)).val ∧
    outRect ξ (L z,z) = rect (wall (ξ,heightPoint z hz)) := by
  have hc : c ≠ 0 := by unfold c; norm_num
  constructor
  · change !₂[ξ.val 0*L z,σ b (ξ.val 0)*z] =
      !₂[ξ.val 0*Real.sqrt (1-c^2*(z/c)^2),σ b (ξ.val 0)*c*(z/c)]
    rw [← mul_pow,mul_div_cancel₀ _ hc,mul_assoc,mul_div_cancel₀ _ hc]
    rfl
  · have hl : L z < 3/2 := (center_window hz).2.2
    exact Prod.ext (mul_div_cancel_right₀ _ (show 2-L z ≠ 0 by linarith)) rfl

lemma near_preimage {T E : Type} [TopologicalSpace T] [TopologicalSpace E]
    {a : T → E} (ha : IsEmbedding a) {g : Plane → E} {p : Plane} {q : T}
    (hg : Continuous g) (he : g p = a q) {P : T → Prop} (hp : ∀ᶠ t in 𝓝 q, P t) :
    ∀ᶠ r in 𝓝 p, ∀ t, a t = g r → P t := by
  rw [ha.isInducing.nhds_eq_comap q] at hp
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp hp
  rw [← he] at hV
  filter_upwards [hg.continuousAt.preimage_mem_nhds hV] with r hr
  intro t ht
  apply hsub
  change a t ∈ V
  rw [ht]
  exact hr


theorem Reader.crossing {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k)
    (g : Handle 1 1 ≃ₜ Handle 1 1) (hg : EqOn g id (range wall))
    (ξ : HandleData.Sphere 1) {z : ℝ} (hz : |z| < c)
    (he : ∀ᶠ x in 𝓝 (wall (ξ,heightPoint z hz)),
      modelRead b ξ (f (j (k x))) = rect (g x)) :
    CrossingAt (W := W) (Y := Y) i j d (g.symm.trans k) b ξ z := by
  let w : Wall 1 1 := (ξ,heightPoint z hz)
  obtain ⟨U,hu,hr⟩ := h.local_coordinates C H (standard b w)
  have hu' : j (k (wall w)) ∈ U := (seam_eq C H w) ▸ hu
  have h₁ := near_preimage (T := Disk 2) IsEmbedding.subtypeVal
    (frame b ξ).continuous (frame_at_wall b ξ hz).1
    ((C.left.continuous.comp d.continuous).continuousAt.eventually (hr.op.eventually_mem hu))
  have h₂ : outRect ξ (L z,z) = (rect ∘ g) (wall w) := by
    rw [Function.comp_apply,show g (wall w) = wall w from hg (mem_range_self _)]
    exact (frame_at_wall b ξ hz).2
  have h₃ := near_preimage (rect_embedding.comp g.isEmbedding) (outRect_cont ξ) h₂
    (((C.right.continuous.comp k.continuous).continuousAt.eventually
      (hr.op.eventually_mem hu')).and he)
  obtain ⟨D,hD,ho,hzD⟩ := mem_nhds_iff.mp
    (inter_mem (window_open.mem_nhds (center_window hz)) (h₁.and h₃))
  have hl (p : D) (hp : p.val.1 ≤ L p.val.2) :
      ∃ x : Disk 2, x.val = frame b ξ p.val ∧ i (d x) ∈ U ∧ f (i (d x)) = frame b ξ p.val := by
    let x : Disk 2 := ⟨_,left_mem b ξ (hD p.property).1 hp⟩
    exact ⟨x,rfl,(hD p.property).2.1 x rfl,h.disk x⟩
  have ht (p : D) (hp : L p.val.2 ≤ p.val.1) :
      ∃ x, rect (g x) = outRect ξ p.val ∧ j (k x) ∈ U ∧ f (j (k x)) = frame b ξ p.val := by
    obtain ⟨q,hq⟩ := right_mem ξ (hD p.property).1 hp
    let x := g.symm q
    have hx : rect (g x) = outRect ξ p.val := by unfold x; rwa [g.apply_symm_apply]
    have hv := (hD p.property).2.2 x hx
    exact ⟨x,hx,hv.1,modelRead_unique b ξ (hD p.property).1 (hv.2.trans hx)⟩
  have ex (p : D) : ∃ y ∈ U, f y = frame b ξ p.val := by
    rcases le_total p.val.1 (L p.val.2) with hp|hp
    · obtain ⟨x,_,hx⟩ := hl p hp
      exact ⟨_,hx⟩
    · obtain ⟨x,_,hx⟩ := ht p hp
      exact ⟨_,hx⟩
  choose s hs es using ex
  refine ⟨D,ho,hzD,fun _ ht => (hD ht).1,s,hr.section_product h.smooth (frame b ξ) ho s hs es,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,hu,eq⟩ := hl p hp
    exact ⟨x,hx,hr.inj (hs p) hu ((es p).trans eq.symm)⟩
  · intro p hp
    obtain ⟨x,hx,hu,eq⟩ := ht p hp
    refine ⟨g x,?_,?_,?_⟩
    · ext l
      fin_cases l
      exact congrArg Prod.fst hx
    · ext l
      fin_cases l
      exact congrArg Prod.snd hx
    · rw [Homeomorph.trans_apply,g.symm_apply_apply]
      exact hr.inj (hs p) hu ((es p).trans eq.symm)

lemma Adjusts.inverse {g : Handle 1 1 ≃ₜ Handle 1 1} (hg : Adjusts ρ g) : Adjusts ρ g.symm := by
  refine ⟨?_,fun p hp => g.symm_apply_eq.mpr (hg.2.1 hp).symm,
    fun p hp => g.symm_apply_eq.mpr (hg.2.2 p hp).symm⟩
  intro p n S v x hx
  have ht := hg.1 (g.symm p) n S (g.symm ∘ v) x (congrArg g.symm hx)
  rw [show g ∘ g.symm ∘ v = v by funext t; exact g.apply_symm_apply _] at ht
  exact ht.symm

/-- Realize the prescribed germs by a single smooth self-homeomorphism of the square. -/
def Realizes (Y : Body.{u} 2) (f : Y.X → V 2) (j : Handle 1 1 → Y.X)
    (k : Handle 1 1 ≃ₜ Handle 1 1) (b : Prop) [Decidable b]
    (g : Handle 1 1 ≃ₜ Handle 1 1) : Prop :=
  ∀ z : Wall 1 1, ∀ᶠ x in 𝓝 (wall z), modelRead b z.1 (f (j (k x))) = rect (g x)

theorem Reader.conclusion {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) (hρ : 0 < ρ)
    {g : Handle 1 1 ≃ₜ Handle 1 1} (hg : Adjusts (ρ/2) g) (he : Realizes Y f j k b g) :
    ∃ d' k', Fitted A b (ρ/2) d' k' ∧ Crossing (W := W) (Y := Y) i j d' k' b :=
  ⟨d,g.symm.trans k,adjusted_fitted H (half_pos hρ) (half_le_self hρ.le) hg.inverse,
    fun ξ z hz => h.crossing C H g hg.2.1 ξ hz (he (ξ,heightPoint z hz))⟩


section AmbientMotion
open scoped NNReal

lemma small_add {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) {c₀ : ℝ≥0}
    (hl : LipschitzWith c₀ v) (hc : c₀ < 1) :
    ∃ e : Plane ≃ₜ Plane, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ ∀ x, e x = x + v x := by
  let I := ContinuousLinearEquiv.refl ℝ Plane
  let f := fun x => x + v x
  have hA : ApproximatesLinearOn f (I : Plane →L[ℝ] Plane) univ c₀ := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith,
      show f - ⇑(I : Plane →L[ℝ] Plane) = v from funext fun x => add_sub_cancel_left x _]
    exact hl.lipschitzOnWith
  have hN : c₀ < ‖(I.symm : Plane →L[ℝ] Plane)‖₊⁻¹ := by
    change c₀ < ‖ContinuousLinearMap.id ℝ Plane‖₊⁻¹
    rwa [ContinuousLinearMap.nnnorm_id,inv_one]
  let E := hA.toHomeomorph f (.inr hN)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hv
  refine ⟨E,hf,?_,fun _ => rfl⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let x := E.symm y
  have hd : fderiv ℝ f x = ContinuousLinearMap.id ℝ Plane + fderiv ℝ v x :=
    ((hasFDerivAt_id x).add ((hv.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hi : Function.Injective (fderiv ℝ f x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    rw [hd,add_apply,ContinuousLinearMap.id_apply] at hz
    by_contra hn
    have hlt : ‖fderiv ℝ v x z‖ < ‖z‖ := by
      apply ((fderiv ℝ v x).le_opNorm z).trans_lt
      have hle : ‖fderiv ℝ v x‖ ≤ (c₀ : ℝ) := norm_fderiv_le_of_lipschitz ℝ hl
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (hle.trans_lt (by exact_mod_cast hc))
    have ht : fderiv ℝ v x z = -z := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
    exact (ne_of_lt hlt) (by rw [ht,norm_neg])
  obtain ⟨J,hx,he,hJ⟩ := Surgery.Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) hi
  have hy : y ∈ J.target := by
    have ey : J x = y := (congrFun he x).trans (E.apply_symm_apply y)
    exact ey ▸ J.map_source hx
  apply (hJ.contDiffAt (J.open_target.mem_nhds hy)).congr_of_eventuallyEq
  filter_upwards [J.open_target.mem_nhds hy] with z hz
  exact E.symm_apply_eq.mpr ((J.right_inv hz).symm.trans (congrFun he _))

lemma small_motion {v : Plane → Plane} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : Plane ≃ₜ Plane, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + t • v x := by
  obtain ⟨B,hB⟩ := hv.lipschitzWith_of_hasCompactSupport hk (by simp)
  have h0 : ‖(0:ℝ)‖₊ * B < 1 := by simp
  filter_upwards [(continuous_nnnorm.mul continuous_const).continuousAt.eventually
    (gt_mem_nhds h0)] with t ht
  refine small_add (c₀ := ‖t‖₊ * B) (v := fun x => t • v x) (by fun_prop) ?_ ht
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← smul_sub,norm_smul,NNReal.coe_mul,coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hB x y) (norm_nonneg _)


def slide (v : Plane → Plane) (t : ℝ) (x : Plane) := x + t • v x

/-- A motion defined in a neighborhood of a compact fixed set.  Only its
restriction to Q is prescribed. Away from L those germs must be stationary. -/
structure Motion (K L Q U : Set Plane) (v : Plane → Plane) : Prop where
  compact : IsCompact K
  core : IsCompact L
  sub : L ⊆ K
  op : IsOpen U
  inside : L ⊆ U
  fixed : ∀ x ∈ K, v x = 0
  stationary : ∀ x ∈ K, x ∉ L → ∀ᶠ y in 𝓝[Q] x, v y = 0
  nice : ∀ x ∈ K, ∃ B, IsOpen B ∧ x ∈ B ∧ ContDiffOn ℝ ∞ v B
  reg : ∀ a : unitInterval, ∀ x ∈ K, Function.Injective (fderiv ℝ (slide v a) x)

variable {K L₀ Q U : Set Plane} {v : Plane → Plane}

lemma Motion.field (h : Motion K L₀ Q U v) (a : unitInterval) :
    ∃ w : Plane → Plane, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ (∀ y ∉ U, w y = 0) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝[Q] x, w (slide v a y) = v y := by
  let H := slide v a
  have e x (hx : x ∈ K) : H x = x := by simp [H,slide,h.fixed x hx]
  have loc (x) (hx : x ∈ K) :
      ∃ J : OpenPartialHomeomorph Plane Plane, x ∈ J.source ∧ (J : Plane → Plane) = H ∧
        ContDiffOn ℝ ∞ J.symm J.target := by
    obtain ⟨B,bo,bx,bv⟩ := h.nice x hx
    have hc : ContDiffOn ℝ ∞ H B := by
      unfold H slide
      exact contDiffOn_id.add ((contDiffOn_const (c := a.val)).smul bv)
    exact Surgery.Radial.smoothInverse bo hc bx (h.reg a x hx)
  have cont : ∀ x ∈ K, ContinuousAt H x := by
    intro x hx
    obtain ⟨J,hx,he,_⟩ := loc x hx
    rw [← he]
    exact J.continuousAt hx
  have inj : InjOn H K := fun x hx y hy eq => (e x hx).symm.trans (eq.trans (e y hy))
  obtain ⟨B,bo,bk,bi⟩ := inj.exists_isOpen_superset h.compact cont (by
    intro x hx
    obtain ⟨J,hx,he,_⟩ := loc x hx
    rw [← he]
    exact ⟨J.source,J.open_source.mem_nhds hx,J.injOn⟩)
  let w := v ∘ Function.invFunOn H B
  have hw : ∀ x ∈ K, ∃ D ∈ 𝓝 x, ContDiffOn ℝ ∞ w D := by
    intro x hx
    obtain ⟨J,hj,he,hi⟩ := loc x hx
    have hjx : J x = x := (congrFun he _).trans (e x hx)
    have ht : x ∈ J.target := hjx ▸ J.map_source hj
    have htx : J.symm x = x := (congrArg J.symm hjx.symm).trans (J.left_inv hj)
    obtain ⟨A,ao,ax,av⟩ := h.nice x hx
    have hba : J.symm x ∈ B ∩ A := htx.symm ▸ (show x ∈ B ∩ A from ⟨bk hx,ax⟩)
    let D := J.target ∩ J.symm ⁻¹' (B ∩ A)
    refine ⟨D,inter_mem (J.open_target.mem_nhds ht)
      ((J.symm.continuousAt ht).preimage_mem_nhds ((bo.inter ao).mem_nhds hba)),?_⟩
    have hh : ContDiffOn ℝ ∞ (v ∘ J.symm) D :=
      av.comp (hi.mono inter_subset_left) (fun _ h => h.2.2)
    apply hh.congr
    intro y hy
    have ey : H (J.symm y) = y := (congrFun he _).symm.trans (J.right_inv hy.1)
    exact congrArg v ((congrArg (Function.invFunOn H B) ey.symm).trans
      (bi.leftInvOn_invFunOn hy.2.1))
  let V := {x | ∃ D ∈ 𝓝 x, ContDiffOn ℝ ∞ w D}
  have vo : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨D,hd,hw⟩
    exact (eventually_eventually_nhds.mpr hd).mono fun _ h => ⟨D,h,hw⟩
  obtain ⟨A,ha,hl,hu⟩ := exists_compact_between h.core (h.op.inter vo)
    (subset_inter h.inside (h.sub.trans hw))
  obtain ⟨T,ht,hlt,hta⟩ := exists_compact_between h.core isOpen_interior hl
  obtain ⟨χ,hχ,_,hs,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior ht.isClosed hta
  let W := fun y => χ y • w y
  have off : ∀ x ∉ A, W x = 0 := by
    intro x hx
    have hz : χ x = 0 := by
      by_contra hn
      exact hx (interior_subset (hs ▸ (show x ∈ Function.support χ from hn)))
    simp [W,hz]
  refine ⟨W,?_,HasCompactSupport.of_support_subset_isCompact ha
    (fun x hx => by_contra fun hn => hx (off x hn)),fun y hy => off y (fun h => hy (hu h).1),?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨D,hd,hw⟩ := (hu hx).2
      exact hχ.contDiffAt.smul (hw.contDiffAt hd)
    exact (contDiffAt_const (c := (0:Plane))).congr_of_eventuallyEq
      ((ha.isClosed.isOpen_compl.eventually_mem hx).mono (fun y hy => off y hy))
  intro x hx
  have h1 : ∀ᶠ y in 𝓝[Q] x, χ (H y) = 1 ∨ v y = 0 := by
    by_cases hx' : x ∈ L₀
    · have nh : T ∈ 𝓝 (H x) := by rw [e x hx]; exact mem_interior_iff_mem_nhds.mp (hlt hx')
      exact ((cont x hx).continuousWithinAt.eventually nh).mono fun _ ht => Or.inl ((hone _).mp ht)
    exact (h.stationary x hx hx').mono fun _ ht => Or.inr ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (bo.mem_nhds (bk hx)),h1] with y hy he
  change χ (H y) • v (Function.invFunOn H B (H y)) = v y
  rw [bi.leftInvOn_invFunOn hy]
  rcases he with h|h <;> simp [h]


def Transport (K Q U : Set Plane) (F G : Plane → Plane) : Prop :=
  ∃ e : Plane ≃ₜ Plane, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    (∀ y ∉ U, e y = y) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝[Q] x, e (F y) = G y

lemma Transport.reverse {F G : Plane → Plane} (h : Transport K Q U F G) : Transport K Q U G F := by
  obtain ⟨e,h1,h2,h3,h4⟩ := h
  exact ⟨e.symm,h2,h1,fun y hy => e.symm_apply_eq.mpr (h3 y hy).symm,
    fun x hx => (h4 x hx).mono fun _ he => e.symm_apply_eq.mpr he.symm⟩

lemma Transport.join {F G J : Plane → Plane} (h : Transport K Q U F G)
    (h' : Transport K Q U G J) : Transport K Q U F J := by
  obtain ⟨e,he,hei,heU,fe⟩ := h
  obtain ⟨d,hd,hdi,hdU,fd⟩ := h'
  refine ⟨e.trans d,hd.comp he,hei.comp hdi,?_,?_⟩
  · intro y hy
    rw [Homeomorph.trans_apply,heU y hy,hdU y hy]
  intro x hx
  filter_upwards [fe x hx,fd x hx] with t et dt
  exact (congrArg d et).trans dt

lemma Motion.extend (h : Motion K L₀ Q U v) :
    Transport K Q U id (fun x => x + v x) := by
  have step (a : unitInterval) : ∀ᶠ t in 𝓝 a, Transport K Q U (slide v a) (slide v t.val) := by
    obtain ⟨w,hw,hk,hoff,he⟩ := h.field a
    have ht : Tendsto (fun t : unitInterval => t.val - a.val) (𝓝 a) (𝓝 0) := by
      simpa using! ((continuous_subtype_val.sub (continuous_const (y := a.val))).continuousAt
        (x := a)).tendsto
    filter_upwards [ht.eventually (small_motion hw hk)] with t ht'
    obtain ⟨e,h1,h2,h3⟩ := ht'
    refine ⟨e,h1,h2,fun y hy => by simp [h3,hoff y hy],?_⟩
    intro x hx
    filter_upwards [he x hx] with y hy
    rw [h3,hy]
    unfold slide
    rw [add_assoc,← add_smul,show a.val + (t.val-a.val) = t.val by ring]
  let S := {t : unitInterval | Transport K Q U id (slide v t)}
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha =>
    (step a).mono fun _ ht => Transport.join ha ht
  have cl : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha =>
    (step a).mono fun _ ht h' => ha (Transport.join h' ht.reverse))
  have h0 : (0 : unitInterval) ∈ S := by
    refine ⟨Homeomorph.refl _,contDiff_id,contDiff_id,fun _ _ => rfl,?_⟩
    exact fun _ _ => Eventually.of_forall fun y => by simp [slide]
  have h1 : (1 : unitInterval) ∈ S :=
    (show IsClopen S from ⟨cl,op⟩).eq_univ ⟨_,h0⟩ ▸ mem_univ _
  rw [show (fun x => x + v x) = slide v (1:unitInterval) by funext x; simp [slide]]
  exact h1

end AmbientMotion


def edges : Set Plane := range (rect ∘ (wall : Wall 1 1 → Handle 1 1))
def strip (s : ℝ) : Set Plane := {p | s < gap p.2}
def active (s : ℝ) : Set Plane := edges ∩ {p | s ≤ gap p.2}

lemma compact_edges : IsCompact edges := by
  have hw : Continuous (wall : Wall 1 1 → Handle 1 1) := by unfold wall; fun_prop
  exact isCompact_range (rect_embedding.continuous.comp hw)

lemma disk_abs (p : Disk 1) : |p.val 0| ≤ 1 := by
  nlinarith [sq_abs (p.val 0),disk1_bounds p]

lemma rect_iff (p : Plane) : p ∈ range rect ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨disk_abs q.1,disk_abs q.2⟩
  intro h
  exact ⟨(⟨_,vector1 _ h.1⟩,⟨_,vector1 _ h.2⟩),rfl⟩

lemma edge_of_abs (p : Plane) (h : |p.1| = 1) (hy : |p.2| ≤ 1) : p ∈ edges := by
  have he : ‖(!₂[p.1] : V 1)‖ = 1 := by
    simpa [EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs] using h
  exact ⟨(⟨_,he⟩,⟨_,vector1 _ hy⟩),rfl⟩

lemma strip_inside {s : ℝ} (hs : 0 < s) {p : Plane} (h : p ∈ strip s) : |p.2| < 1 := by
  change s < c^2-(c*p.2)^2 at h
  unfold c at h
  rw [abs_lt]
  constructor <;> nlinarith

lemma preserve_rect {s : ℝ} (hs : 0 < s) {e : Plane ≃ₜ Plane}
    (hoff : ∀ p ∉ strip s, e p = p) (hed : ∀ p ∈ edges, e p = p) :
    MapsTo e (range rect) (range rect) := by
  have fixed (p : Plane) (h : |p.1| = 1) : e p = p := by
    by_cases hv : p ∈ strip s
    · exact hed p (edge_of_abs p h (strip_inside hs hv).le)
    exact hoff p hv
  intro p hp
  by_cases h : p ∈ strip s
  swap
  · rwa [hoff p h]
  have ht : e p ∈ strip s := by
    by_contra he
    exact he ((e.injective (hoff _ he)).symm ▸ h)
  refine (rect_iff _).mpr ⟨?_,(strip_inside hs ht).le⟩
  have h1 := ((rect_iff _).mp hp).1
  rcases h1.eq_or_lt with h1|h1
  · rw [fixed _ h1,h1]
  by_contra! hh
  let a : ℝ → ℝ := fun t => |(e (p.1,t)).1|
  have ca : Continuous a := by unfold a; fun_prop
  have e1 : e (p.1,1) = (p.1,1) :=
    hoff _ (fun ht => (lt_irrefl (1:ℝ)) (by simpa using strip_inside hs ht))
  have ha : a 1 < 1 := by unfold a; rwa [e1]
  obtain ⟨t,ht'⟩ := intermediate_value_univ (a := 1) (b := p.2) ca
    (show (1:ℝ) ∈ Icc (a 1) (a p.2) from ⟨ha.le,hh.le⟩)
  have et := e.injective (fixed (e (p.1,t)) ht')
  change |(e (p.1,t)).1| = 1 at ht'
  rw [et] at ht'
  exact h1.ne ht'

lemma restrict_rect {e : Plane ≃ₜ Plane} (he : MapsTo e (range rect) (range rect))
    (hi : MapsTo e.symm (range rect) (range rect)) :
    ∃ g : Handle 1 1 ≃ₜ Handle 1 1, ∀ p, rect (g p) = e (rect p) := by
  have a (p) : ∃ y, rect y = e (rect p) := he (mem_range_self _)
  have b (p) : ∃ y, rect y = e.symm (rect p) := hi (mem_range_self _)
  choose f hf using a
  choose g hg using b
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_,continuous_invFun := ?_ },hf⟩
  · intro p
    apply rect_embedding.injective
    rw [hg,hf,e.symm_apply_apply]
  · intro p
    apply rect_embedding.injective
    rw [hf,hg,e.apply_symm_apply]
  · apply rect_embedding.isInducing.continuous_iff.mpr
    exact (e.continuous.comp rect_embedding.continuous).congr fun p => (hf p).symm
  · apply rect_embedding.isInducing.continuous_iff.mpr
    exact (e.symm.continuous.comp rect_embedding.continuous).congr fun p => (hg p).symm


lemma rect_plot {n} {S : Set (Euclidean n)} {p : S → Handle 1 1} {z : S} :
    handlePlots 1 1 S p z ↔ ambient rect S p z := by
  let I : Handle 1 1 → V 1 × V 1 := fun t => (t.1.val,t.2.val)
  let J : V 1 × V 1 → Plane := fun t => (t.1 0,t.2 0)
  let B : Plane → V 1 × V 1 := fun t => (!₂[t.1],!₂[t.2])
  have hb : ContDiff ℝ ∞ (fun t : ℝ => (!₂[t] : V 1)) := by
    have l : (fun t : ℝ => (!₂[t] : V 1)) = (fun t => t • (!₂[1] : V 1)) := by
      funext t
      ext i
      fin_cases i
      simp
    rw [l]
    fun_prop
  have hB : ContDiff ℝ ∞ B := (hb.comp contDiff_fst).prodMk (hb.comp contDiff_snd)
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp (i := I) (f := p) h isOpen_univ (mem_univ _)
      (show ContDiffOn ℝ ∞ J univ by unfold J; fun_prop)
  intro h
  have he : B ∘ rect = I := by
    funext x
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  change ambient I S p z
  rw [← he]
  exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) hB.contDiffOn

lemma rect_forward {n} {S : Set (Euclidean n)} {p : S → Handle 1 1} {z : S}
    {g : Handle 1 1 → Handle 1 1} {e : Plane → Plane} (he : ContDiff ℝ ∞ e)
    (eq : ∀ q, rect (g q) = e (rect q)) (hp : handlePlots 1 1 S p z) :
    handlePlots 1 1 S (g ∘ p) z := by
  obtain ⟨D,ho,hd,F,hF,eF⟩ := Surgery.Radial.ambient_comp (rect_plot.mp hp)
    isOpen_univ (mem_univ _) he.contDiffOn
  exact rect_plot.mpr ⟨D,ho,hd,F,hF,eF.trans (Eventually.of_forall fun t => (eq (p t)).symm)⟩

theorem Motion.realize {s : ℝ} (hs : 0 < s)
    {v : Plane → Plane} (h : Motion edges L₀ (range rect) (strip s) v) :
    ∃ g : Handle 1 1 ≃ₜ Handle 1 1, Adjusts s g ∧
      ∀ z : Wall 1 1, ∀ᶠ x in 𝓝 (wall z), rect (g x) = rect x + v (rect x) := by
  obtain ⟨e,he,hi,hoff,hg⟩ := h.extend
  have fixed : ∀ p ∈ edges, e p = p := by
    intro p hp
    have hm : p ∈ range rect := by obtain ⟨z,rfl⟩ := hp; exact mem_range_self _
    have eq := (hg p hp).self_of_nhdsWithin hm
    simpa [h.fixed p hp] using eq
  obtain ⟨g,eg⟩ := restrict_rect (preserve_rect hs hoff fixed)
    (preserve_rect hs (fun p hp => e.symm_apply_eq.mpr (hoff _ hp).symm)
      (fun p hp => e.symm_apply_eq.mpr (fixed _ hp).symm))
  have ei (p) : rect (g.symm p) = e.symm (rect p) := by
    apply e.injective
    rw [← eg,g.apply_symm_apply,e.apply_symm_apply]
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · intro p n S l z _
    refine ⟨rect_forward he eg,fun h => ?_⟩
    have hh := rect_forward hi ei h
    rwa [show g.symm ∘ g ∘ l = l from funext fun _ => g.symm_apply_apply _] at hh
  · rintro _ ⟨z,rfl⟩
    exact rect_embedding.injective ((eg _).trans (fixed _ (mem_range_self (f := rect ∘ wall) z)))
  · intro p hp
    exact rect_embedding.injective ((eg p).trans (hoff _ (not_lt.mpr hp.le)))
  intro z
  have ht : Tendsto rect (𝓝 (wall z)) (𝓝[range rect] (rect (wall z))) :=
    tendsto_nhdsWithin_iff.mpr ⟨rect_embedding.continuous.continuousAt,
      Eventually.of_forall fun _ => mem_range_self _⟩
  exact (ht.eventually (hg _ (mem_range_self (f := rect ∘ wall) z))).mono
    fun x hx => (eg x).trans hx


lemma rect_unique : UniqueDiffOn ℝ (range rect) := by
  have e : range rect = Metric.closedBall (0 : Plane) 1 := by
    ext p
    rw [rect_iff]; simp [Metric.mem_closedBall,Prod.norm_def]
  rw [e]
  exact uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr
    (Metric.closedBall_mem_nhds _ one_pos)⟩

lemma rect_event {P : Plane → Prop} {x : Handle 1 1} :
    (∀ᶠ p in 𝓝[range rect] (rect x), P p) ↔ ∀ᶠ q in 𝓝 x, P (rect q) := by
  rw [← rect_embedding.map_nhds_eq, eventually_map]

def side (x : ℝ) : HandleData.Sphere 1 :=
  if 0 < x then ⟨!₂[1],by simp [EuclideanSpace.norm_eq]⟩
  else ⟨!₂[-1],by simp [EuclideanSpace.norm_eq]⟩

lemma side_near (z : Wall 1 1) :
    ∀ᶠ p in 𝓝 (rect (wall z)), side p.1 = z.1 := by
  have hz := sign_sq z.1
  rcases le_or_gt (z.1.val 0) 0 with hn|hn
  · have he : z.1.val 0 = -1 := by nlinarith
    have h : (rect (wall z)).1 < 0 := by change z.1.val 0 < 0; linarith
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with p hp
    unfold side
    rw [ite_eq_right (not_lt.mpr (le_of_lt hp))]
    apply Subtype.ext
    ext i
    fin_cases i
    exact he.symm
  · have he : z.1.val 0 = 1 := by nlinarith
    have h : 0 < (rect (wall z)).1 := hn
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with p hp
    unfold side
    rw [ite_eq_left hp]
    apply Subtype.ext
    ext i
    fin_cases i
    exact he.symm

def decode (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) (p : Plane) : V 2 :=
  frame b ξ (2 - ξ.val 0 * p.1 * (2-L (c*p.2)),c*p.2)

lemma decode_read (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) (t : V 2) :
    decode b ξ (modelRead b ξ t) = t := by
  obtain ⟨p,rfl⟩ := (frame b ξ).surjective t
  rw [modelRead_frame]
  have hl : L p.2 ≤ 1 := Real.sqrt_le_iff.mpr ⟨one_pos.le,by nlinarith⟩
  have ht : 2-L p.2 ≠ 0 := by linarith
  unfold decode outRect
  simp only [mul_div_cancel₀ _ (show c ≠ 0 by unfold c; norm_num)]
  apply congrArg (frame b ξ)
  apply Prod.ext
  · change 2 - ξ.val 0 * (ξ.val 0 * (2-p.1)/(2-L p.2)) * (2-L p.2) = p.1
    rw [mul_div_assoc',← mul_assoc (ξ.val 0) (ξ.val 0),← sq,sign_sq,one_mul,div_mul_cancel₀ _ ht]
    ring
  rfl

lemma Reader.extension {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) :
    ∃ G : Plane → V 2, ContDiff ℝ ∞ G ∧ ∀ q, G (rect q) = f (j (k q)) := by
  apply Surgery.Radial.extendPlot rect rect_embedding.continuous rect_embedding.injective
    (fun q => f (j (k q)))
  intro n S p x hp
  have hk := (H.band (p x) n S p x rfl).mp (rect_plot.mpr hp)
  exact h.smooth _ (p := j ∘ k ∘ p) (x := x) rfl
    ((C.band_plots _ n S (k ∘ p) x rfl).mp hk)


/-- Coordinate change prescribed on the square, with an ambient extension near both walls. -/
structure Change (Y : Body.{u} 2) (f : Y.X → V 2) (j : Handle 1 1 → Y.X)
    (k : Handle 1 1 ≃ₜ Handle 1 1) (b : Prop) [Decidable b] (T : Plane → Plane) : Prop where
  nice : ∀ x ∈ edges, ∃ B, IsOpen B ∧ x ∈ B ∧ ContDiffOn ℝ ∞ T B
  formula : ∀ z : Wall 1 1, ∀ᶠ x in 𝓝 (wall z), T (rect x) = modelRead b z.1 (f (j (k x)))
  fixed : ∀ x ∈ edges, T x = x

def rootRegion : Set ℝ := {t | 0 < 1-t^2 ∧ 0 < 2-L t}

lemma root_open : IsOpen rootRegion :=
  (isOpen_lt continuous_const (continuous_const.sub (continuous_id.pow 2))).inter
    (isOpen_lt continuous_const (show Continuous (fun x => 2-L x) by unfold L; fun_prop))

lemma L_smooth : ContDiffOn ℝ ∞ L rootRegion := by
  unfold L
  apply ContDiffOn.sqrt (by fun_prop)
  exact fun _ h => h.1.ne'

lemma root_mem (p : Disk 1) : c*p.val 0 ∈ rootRegion := by
  have h := L_bounds p
  exact ⟨Real.sqrt_pos.mp h.1,by linarith [h.2]⟩

lemma Reader.change {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) :
    ∃ T, Change Y f j k b T := by
  obtain ⟨G,hG,eG⟩ := h.extension C H
  let T := fun p : Plane => modelRead b (side p.1) (G p)
  have he (z : Wall 1 1) : ∀ᶠ x in 𝓝 (wall z), T (rect x) = modelRead b z.1 (f (j (k x))) := by
    filter_upwards [rect_embedding.continuous.continuousAt.eventually (side_near z)] with x hx
    unfold T
    rw [hx,eG]
  refine ⟨T,?_,he,?_⟩
  · rintro _ ⟨z,rfl⟩
    let Z := fun p => σ b (z.1.val 0) * G p 1
    have hZ : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
    have ez : Z (rect (wall z)) = c*z.2.val 0 := by
      unfold Z
      rw [eG,← seam_eq C H z,h.disk]
      change σ b (z.1.val 0) * (σ b (z.1.val 0)*c*z.2.val 0) = _
      rw [← mul_assoc,← mul_assoc,← sq,σ_sq,one_mul]
    obtain ⟨B,hB,ho,hx⟩ := mem_nhds_iff.mp
      (inter_mem (side_near z) ((root_open.preimage hZ.continuous).mem_nhds
        (show rect (wall z) ∈ Z ⁻¹' rootRegion by rw [mem_preimage,ez]; exact root_mem _)))
    have hl : ContDiffOn ℝ ∞ (L ∘ Z) B := L_smooth.comp hZ.contDiffOn fun _ hp => (hB hp).2
    refine ⟨B,ho,hx,?_⟩
    suffices hs : ContDiffOn ℝ ∞ (fun p =>
        (z.1.val 0 * (2-z.1.val 0*G p 0)/(2-(L ∘ Z) p),Z p/c)) B by
      apply hs.congr
      intro p hp
      unfold T
      rw [(hB hp).1]
      rfl
    apply ContDiffOn.prodMk
    · apply ContDiffOn.div (by fun_prop) (contDiffOn_const.sub hl)
      intro p hp
      have hm : Z p ∈ rootRegion := (hB hp).2
      exact hm.2.ne'
    exact hZ.contDiffOn.div_const c
  · rintro _ ⟨z,rfl⟩
    exact (he z).self_of_nhds.trans (h.wall_value C H z)

lemma decode_smooth (b : Prop) [Decidable b] (ξ : HandleData.Sphere 1) :
    ContDiffOn ℝ ∞ (decode b ξ) {p | c*p.2 ∈ rootRegion} := by
  have hl : ContDiffOn ℝ ∞ (fun p : Plane => L (c*p.2)) {p | c*p.2 ∈ rootRegion} :=
    L_smooth.comp (f := fun p : Plane => c*p.2) (by fun_prop) (fun _ h => h)
  apply (frame b ξ).contDiff.comp_contDiffOn
    (f := fun p : Plane => (2 - ξ.val 0 * p.1 * (2-L (c*p.2)),c*p.2))
  apply ContDiffOn.prodMk _ (by fun_prop)
  exact contDiffOn_const.sub (ContDiffOn.mul (by fun_prop) (contDiffOn_const.sub hl))

lemma Change.inverse_germ {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) {T : Plane → Plane} (ch : Change Y f j k b T)
    (z : Wall 1 1) :
    ∃ R : Plane → Plane, DifferentiableAt ℝ R (rect (wall z)) ∧
      ∀ᶠ p in 𝓝[range rect] (rect (wall z)), R (T p) = p := by
  let x := rect (wall z)
  let y := j (k (wall z))
  obtain ⟨e,he,hy⟩ := Y.smooth.smoothStructure.property.1.1 y
  have hx : i (d (standard b z)) ∈ e.source := (seam_eq C H z).symm ▸ hy
  obtain ⟨U,K,hu,hU,_,hi,eq⟩ := h.inverse_chart C H he hx
  have uy : y ∈ U := (show i (d (standard b z)) = y from seam_eq C H z) ▸ hU
  let l := j ∘ k
  have emb : IsEmbedding l := C.right.comp k.isEmbedding
  have plots : ∀ q, matchesAt (handlePlots 1 1) (charts Y.smooth) l q := by
    intro q n S p t ht
    exact (H.band q n S p t ht).trans (C.band_plots _ n S (k ∘ p) t rfl)
  obtain ⟨B,G,ho,hB,hG,eG⟩ := read_model (Y := Y) (v := fun q : Handle 1 1 => (q.1.val,q.2.val))
    emb plots he (x := wall z) hy
  let D := flat ∘ decode b z.1
  have dD : DifferentiableAt ℝ D x := by
    have op : IsOpen {p : Plane | c*p.2 ∈ rootRegion} :=
      root_open.preimage (continuous_const.mul continuous_snd)
    exact flat.differentiableAt.comp x
      (((decode_smooth b z.1).contDiffAt (op.mem_nhds (show x ∈ _ from root_mem z.2))).differentiableAt (by simp))
  have eD : ∀ᶠ q in 𝓝 (wall z), D (T (rect q)) = K (e (l q)).val := by
    filter_upwards [ch.formula z,emb.continuous.continuousAt.eventually (hu.eventually_mem uy)]
      with q hq hq'
    unfold D
    rw [hq,Function.comp_apply,decode_read]
    exact (eq _ hq').2.2.symm
  have e0 : D x = K (e y).val := by
    have et : T x = x := ch.fixed _ (mem_range_self (f := rect ∘ wall) z)
    exact (congrArg D et.symm).trans eD.self_of_nhds
  have ht : D x ∈ K.target := e0.symm ▸ K.map_source (eq y uy).2.1
  have hs : K.symm (D x) = (e y).val := by rw [e0,K.left_inv (eq y uy).2.1]
  let π := fun t : V 1 × V 1 => (t.1 0,t.2 0)
  refine ⟨π ∘ G ∘ K.symm ∘ D,?_,?_⟩
  · have dπ : Differentiable ℝ π := by unfold π; fun_prop
    have dG := (hG.contDiffAt (ho.mem_nhds (show K.symm (D x) ∈ B by rw [hs]; exact hB))).differentiableAt (by simp)
    exact (dπ _).comp x (dG.comp x (((hi.contDiffAt (K.open_target.mem_nhds ht)).differentiableAt
      (by simp)).comp x dD))
  apply rect_event.mpr
  filter_upwards [eD,eG,emb.continuous.continuousAt.eventually (hu.eventually_mem uy)] with q hd hg hq
  simp only [Function.comp_apply,hd,K.left_inv (eq _ hq).2.1]
  exact congrArg π hg


lemma edge_abs {x : Plane} (hx : x ∈ edges) : |x.1| = 1 := by
  obtain ⟨z,rfl⟩ := hx
  change |z.1.val 0| = 1
  nlinarith [sq_abs (z.1.val 0),sign_sq z.1,abs_nonneg (z.1.val 0)]

lemma Change.inward {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) {T : Plane → Plane} (ch : Change Y f j k b T)
    (z : Wall 1 1) :
    ∀ᶠ p in 𝓝[range rect] (rect (wall z)), |(T p).1| ≤ 1 := by
  let x := rect (wall z)
  let y := j (k (wall z))
  let w := standard b z
  obtain ⟨U,hu,hr⟩ := h.local_coordinates C H w
  have hy : y ∈ U := (show i (d w) = y from seam_eq C H z) ▸ hu
  have ef : f y = w.val := (congrArg f (seam_eq C H z).symm).trans (h.disk w)
  have hm : ∀ᶠ t in 𝓝 w, i (d t) ∈ U :=
    (C.left.continuous.comp d.continuous).continuousAt.eventually (hr.op.eventually_mem hu)
  rw [IsInducing.subtypeVal.nhds_eq_comap w] at hm
  obtain ⟨V,hv,sub⟩ := mem_comap.mp hm
  have ty : Tendsto (j ∘ k) (𝓝 (wall z)) (𝓝 y) := (C.right.continuous.comp k.continuous).continuousAt
  have tf : Tendsto (f ∘ j ∘ k) (𝓝 (wall z)) (𝓝 w.val) := by
    rw [← ef]
    exact (hr.cont _ hy).tendsto.comp ty
  have hx : x ∈ edges := mem_range_self (f := rect ∘ wall) z
  obtain ⟨B,hB,bx,hT⟩ := ch.nice x hx
  have tt : Tendsto (T ∘ rect) (𝓝 (wall z)) (𝓝 x) := by
    have ht : ContinuousAt T x := hT.continuousOn.continuousAt (hB.mem_nhds bx)
    have htx : Tendsto T (𝓝 x) (𝓝 x) := by simpa only [ch.fixed _ hx] using ht.tendsto
    exact htx.comp rect_embedding.continuous.continuousAt
  let ξ := z.1.val 0
  let X' := fun p : Plane => 2 - ξ*p.1*(2-L (c*p.2))
  have hξ : ξ^2 = 1 := sign_sq _
  have hxx : ξ*x.1 = 1 := by change ξ*ξ = 1; nlinarith
  have hx' : 0 < X' x := by
    unfold X'
    rw [hxx]
    have he : 0 < L (c*x.2) := (L_bounds z.2).1
    linarith
  have hcx : Continuous X' := by unfold X' L; fun_prop
  have hc : Continuous (fun p : Plane => ξ*p.1) := by fun_prop
  have hm : Continuous (fun p : Plane => c*p.2) := by fun_prop
  apply rect_event.mpr
  filter_upwards [ch.formula z,ty.eventually (hr.op.eventually_mem hy),tf hv,
    tt.eventually (hcx.continuousAt.eventually (lt_mem_nhds hx')),
    tt.eventually (hc.continuousAt.eventually (lt_mem_nhds (show 0 < ξ*x.1 by rw [hxx]; norm_num))),
    tt.eventually ((root_open.preimage hm).eventually_mem (show c*x.2 ∈ rootRegion from root_mem z.2))]
    with q hq hqu hqv hqx hqξ hqz
  by_contra! h1
  let p := T (rect q)
  change 1 < |p.1| at h1
  change 0 < ξ*p.1 at hqξ
  change 0 < X' p at hqx
  change c*p.2 ∈ rootRegion at hqz
  have h2 : 1 < ξ*p.1 := by
    have hs : (ξ*p.1)^2 = |p.1|^2 := by rw [mul_pow,hξ,one_mul,sq_abs]
    nlinarith
  have hxL : X' p ≤ L (c*p.2) := by unfold X'; nlinarith [hqz.2]
  have hs : (L (c*p.2))^2 = 1-(c*p.2)^2 := Real.sq_sqrt hqz.1.le
  have he : decode b z.1 p = f (j (k q)) := by unfold p; rw [hq,decode_read]
  have hn : ‖f (j (k q))‖ ≤ 1 := by
    rw [← he]
    have he' : ‖decode b z.1 p‖^2 = (decode b z.1 p 0)^2 + (decode b z.1 p 1)^2 := by
      simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change ‖decode b z.1 p‖^2 = (ξ * X' p)^2 + (σ b (z.1.val 0) * (c*p.2))^2 at he'
    rw [mul_pow,mul_pow,hξ,σ_sq] at he'
    nlinarith
  let t : Disk 2 := ⟨_,hn⟩
  have hi : i (d t) = j (k q) := hr.inj (sub (a := t) hqv) hqu (h.disk t)
  obtain ⟨u,_,eu⟩ := (C.meet _ _).mp hi
  have hk : k q ∈ range wall := ⟨u,eu⟩
  rw [← H.walls] at hk
  obtain ⟨_,⟨z',rfl⟩,eq⟩ := hk
  have hq' : rect q ∈ edges := ⟨z',congrArg rect (k.injective eq)⟩
  exact h1.ne ((congrArg (fun t : Plane => |t.1|) (ch.fixed _ hq')).trans (edge_abs hq')).symm


lemma rect_deriv_id {F : Plane → Plane} {x : Plane} (hx : x ∈ range rect)
    (hF : DifferentiableAt ℝ F x) (he : ∀ᶠ y in 𝓝[range rect] x, F y = y) :
    fderiv ℝ F x = ContinuousLinearMap.id ℝ Plane := by
  have he' : F =ᶠ[𝓝[range rect] x] id := he
  exact (rect_unique x hx).eq (hF.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    he'.symm (he'.eq_of_nhdsWithin hx).symm) (hasFDerivAt_id _).hasFDerivWithinAt

lemma ray_deriv (x w : Plane) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
  simpa using! (((hasDerivAt_id (0:ℝ)).smul_const w).const_add x)

lemma wall_tangent {T : Plane → Plane} {x : Plane} (hx : x ∈ edges) (hy : |x.2| < 1)
    (hd : DifferentiableAt ℝ T x) (he : ∀ y ∈ edges, T y = y)
    (w : Plane) (hw : w.1 = 0) : fderiv ℝ T x w = w := by
  let γ := fun t : ℝ => x + t • w
  have h0 : γ 0 = x := by simp [γ]
  have hc : Continuous γ := by unfold γ; fun_prop
  have ht : T ∘ γ =ᶠ[𝓝 0] γ := by
    have h' : |(γ 0).2| < 1 := by rwa [h0]
    filter_upwards [hc.snd.abs.continuousAt.eventually (gt_mem_nhds h')] with r hr
    apply he
    apply edge_of_abs _ _ (le_of_lt hr)
    simpa [γ,hw] using edge_abs hx
  have hD : HasFDerivAt T (fderiv ℝ T x) (γ 0) := h0.symm ▸ hd.hasFDerivAt
  exact ((hD.comp_hasDerivAt (f := γ) 0 (ray_deriv x w)).congr_of_eventuallyEq ht.symm).unique
    (ray_deriv x w)

lemma wall_normal {T : Plane → Plane} {x : Plane} (hx : x ∈ edges) (hy : |x.2| < 1)
    (hd : DifferentiableAt ℝ T x) (he : T x = x)
    (hs : ∀ᶠ p in 𝓝[range rect] x, |(T p).1| ≤ 1)
    (w : Plane) (hw : x.1 * w.1 < 0) : x.1 * (fderiv ℝ T x w).1 ≤ 0 := by
  let γ := fun t : ℝ => x + t • w
  have h0 : γ 0 = x := by simp [γ]
  have hc : Continuous γ := by unfold γ; fun_prop
  have hx2 : x.1^2 = 1 := by rw [← sq_abs,edge_abs hx]; norm_num
  have hg : Tendsto γ (𝓝[>] 0) (𝓝[range rect] x) := by
    have ht : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
      simpa only [h0] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    have hxx : 0 < x.1 * x.1 := by nlinarith
    filter_upwards [self_mem_nhdsWithin,ht.eventually (continuousAt_snd.abs.eventually (gt_mem_nhds hy)),
      ht.eventually ((continuousAt_const.mul continuousAt_fst).eventually (lt_mem_nhds hxx))]
      with t ht h2 h1
    refine (rect_iff _).mpr ⟨?_,le_of_lt h2⟩
    have ha : x.1*(γ t).1 ≤ 1 := by
      change x.1*(x.1+t*w.1) ≤ 1
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < t from ht)) hw.le]
    rw [← one_mul |(γ t).1|,← edge_abs hx,← abs_mul,abs_of_pos (show 0 < x.1 * (γ t).1 from h1),edge_abs hx]
    exact ha
  have hD : HasFDerivAt T (fderiv ℝ T x) (γ 0) := by rw [h0]; exact hd.hasFDerivAt
  have hlim := (hD.comp_hasDerivAt (f := γ) 0 (ray_deriv x w)).tendsto_slope_zero_right
  have hl := (tendsto_const_nhds (x := x.1)).mul (continuousAt_fst.tendsto.comp hlim)
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,hg.eventually hs] with t ht ht'
  have hb : x.1*(T (γ t)).1 ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,edge_abs hx,one_mul]
    exact ht'
  simp only [Function.comp_apply,zero_add,h0,he,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
  rw [mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (show 0 < t from ht)))
    (by nlinarith)


lemma Change.regular {f : Y.X → V 2} (h : Reader A i j b ρ d f) (C : CoreMaps A i j)
    (H : Fitted A b ρ d k) (hρ : 0 < ρ) (hs : ρ < min A.rounding.radius (1/100))
    {T : Plane → Plane} (ch : Change Y f j k b T) (a : unitInterval) (z : Wall 1 1) :
    Function.Injective (fderiv ℝ (slide (T-id) a) (rect (wall z))) := by
  let x := rect (wall z)
  have hx : x ∈ edges := mem_range_self (f := rect ∘ wall) z
  have hx' : x ∈ range rect := mem_range_self _
  obtain ⟨B,ho,hb,ht⟩ := ch.nice x hx
  have dT := (ht.contDiffAt (ho.mem_nhds hb)).differentiableAt (by simp)
  have hd : fderiv ℝ (slide (T-id) a) x =
      ContinuousLinearMap.id ℝ Plane + a.val • (fderiv ℝ T x - ContinuousLinearMap.id ℝ Plane) :=
    ((hasFDerivAt_id x).add ((dT.hasFDerivAt.sub (hasFDerivAt_id x)).const_smul a.val)).fderiv
  change Function.Injective (fderiv ℝ (slide (T-id) a) x)
  rw [hd]
  by_cases hgap : gap (z.2.val 0) < 3*ρ/4
  · have he : ∀ᶠ y in 𝓝[range rect] x, T y = y := by
      apply rect_event.mpr
      filter_upwards [ch.formula z,h.fixed_end H hρ hs z hgap] with q hq he
      exact hq.trans he
    rw [rect_deriv_id hx' dT he,sub_self,smul_zero,add_zero]
    exact Function.injective_id
  have hy : |x.2| < 1 := strip_inside (s := ρ/2) (by positivity)
    (show x ∈ strip (ρ/2) by change ρ/2 < gap (z.2.val 0); linarith)
  obtain ⟨R,hR,er⟩ := ch.inverse_germ h C H z
  have dr : DifferentiableAt ℝ R (T x) := by rw [ch.fixed x hx]; exact hR
  have hr := dr.hasFDerivAt.comp x dT.hasFDerivAt
  have hi := hr.fderiv.symm.trans (rect_deriv_id hx' hr.differentiableAt er)
  have hinj : Function.Injective (fderiv ℝ T x) := by
    intro u v he
    exact (DFunLike.congr_fun hi u).symm.trans
      ((congrArg (fderiv ℝ R (T x)) he).trans (DFunLike.congr_fun hi v))
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  change w + a.val • (fderiv ℝ T x w - w) = 0 at hw
  rcases a.property.2.eq_or_lt with ha|ha
  · rw [ha,one_smul,add_sub_cancel] at hw
    exact hinj (hw.trans (map_zero _).symm)
  have normal (v : Plane) (hv : x.1*v.1 < 0) :
      x.1 * (fderiv ℝ T x v).1 ≤ 0 :=
    wall_normal hx hy dT (ch.fixed x hx) (ch.inward h C H z) v hv
  have hm : (1-a.val)*(x.1*w.1) + a.val*(x.1*(fderiv ℝ T x w).1) = 0 := by
    have he : w.1 + a.val*((fderiv ℝ T x w).1-w.1) = 0 := congrArg Prod.fst hw
    linear_combination x.1 * he
  rcases lt_trichotomy (x.1*w.1) 0 with hn|hn|hn
  · have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr ha) hn
    linarith [mul_nonpos_of_nonneg_of_nonpos a.property.1 (normal w hn)]
  · have hx1 : x.1 ≠ 0 := by
      intro he
      have := edge_abs hx
      simp [he] at this
    have ht := wall_tangent hx hy dT ch.fixed w ((mul_eq_zero.mp hn).resolve_left hx1)
    simpa [ht] using hw
  · have hp := normal (-w) (by simpa using hn)
    simp only [map_neg,Prod.fst_neg,mul_neg,neg_nonpos] at hp
    have h1 := mul_pos (sub_pos.mpr ha) hn
    linarith [mul_nonneg a.property.1 hp]


theorem Reader.realization {f : Y.X → V 2} (h : Reader A i j b ρ d f)
    (C : CoreMaps A i j) (H : Fitted A b ρ d k) (hρ : 0 < ρ)
    (hs : ρ < min A.rounding.radius (1/100)) :
    ∃ g, Adjusts (ρ/2) g ∧ Realizes Y f j k b g := by
  obtain ⟨T,ch⟩ := h.change C H
  have hc : Continuous (fun p : Plane => gap p.2) := by unfold gap; fun_prop
  have hmot : Motion edges (active (3*ρ/4)) (range rect) (strip (ρ/2)) (T-id) := by
    refine ⟨compact_edges,compact_edges.inter_right (isClosed_le continuous_const hc),
      inter_subset_left,isOpen_lt continuous_const hc,?_,?_,?_,?_,?_⟩
    · intro p hp
      exact lt_of_lt_of_le (show ρ/2 < 3*ρ/4 by linarith) hp.2
    · intro p hp
      exact sub_eq_zero.mpr (ch.fixed _ hp)
    · rintro _ ⟨z,rfl⟩ hn
      have hg : gap (z.2.val 0) < 3*ρ/4 :=
        lt_of_not_ge (fun hge => hn ⟨mem_range_self z,hge⟩)
      apply rect_event.mpr
      filter_upwards [ch.formula z,h.fixed_end H hρ hs z hg] with q hq he
      exact sub_eq_zero.mpr (hq.trans he)
    · intro x hx
      obtain ⟨B,ho,hb,hT⟩ := ch.nice x hx
      exact ⟨B,ho,hb,hT.sub contDiffOn_id⟩
    · rintro a _ ⟨z,rfl⟩
      exact ch.regular h C H hρ hs a z
  obtain ⟨g,hg,eg⟩ := hmot.realize (half_pos hρ)
  refine ⟨g,hg,?_⟩
  intro z
  filter_upwards [eg z,ch.formula z] with x hx he
  rw [hx,Pi.sub_apply,id_eq,add_sub_cancel,he]

/-- Straighten the signed germs along both attaching intervals, relative to the
fitted corners. Only the supplied fitted parametrizations and the core maps
enter the construction. -/
theorem fitSeams_conditional : fitSeamsType.{u} := by
  intro W Y a A b inst ρ hρ hs d k H e φ _ _ _ i j C
  obtain ⟨f,h⟩ := relative_reader hρ hs C H
  obtain ⟨g,hg,he⟩ := h.realization C H hρ hs
  exact h.conclusion C H hρ hg he

end JointTopology.Bands.Seams

universe v8_closure_6844e19559f2c837_u0
theorem _root_.«JointTopology».«Bands».«Seams».«fitSeams» : _root_.«JointTopology».«Bands».«Seams».«fitSeamsType».{v8_closure_6844e19559f2c837_u0} :=
  @_root_.«JointTopology».«Bands».«Seams».«fitSeams_conditional».{v8_closure_6844e19559f2c837_u0}
