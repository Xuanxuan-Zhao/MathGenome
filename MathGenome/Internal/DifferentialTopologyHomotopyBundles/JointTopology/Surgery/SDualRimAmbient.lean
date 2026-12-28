import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimAmbient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualSharpCollars
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare

noncomputable section
namespace JointTopology.RelativeTrace.Graph.Strip
open HandleData SurgeryData Topology Set Filter Sharp JointTopology.Surgery.Radial CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}

def band (k q : ℕ) : Set (Tang k q) :=
  Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : V k) 1 ×ˢ Metric.sphere (0 : V q) 1

theorem compact_band : IsCompact (band k q) :=
  isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))

def radialMix (b : ℝ) (x y : V k) : V k := ‖x‖ • normalizeV (blend b x y)

theorem radialMix_self (b : ℝ) (x : V k) : radialMix b x x = x := by
  rw [radialMix,Corner.blend_self,normalizeV,smul_smul]
  by_cases h : x = 0
  · simp [h]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem radialMix_norm {b : ℝ} {x y : V k} (h : blend b x y ≠ 0) :
    ‖radialMix b x y‖ = ‖x‖ := by
  rw [radialMix,norm_smul,Real.norm_of_nonneg (norm_nonneg _),normalizeV_norm h,mul_one]

theorem radialMix_sphere (b : ℝ) (x y : HandleData.Sphere k)
    (h : blend b x.val y.val ≠ 0) :
    radialMix b x.val y.val = (sphereBlend b x y).val := by
  rw [radialMix,x.property,one_smul,Corner.sphereBlend_val _ _ _ h]

def mixAt (H : Total k q → Total k q) (b : ℝ) (x : Total k q) : Total k q :=
  ((x.1.1,radialMix b x.1.2.1 (H x).1.2.1,radialMix b x.1.2.2 (H x).1.2.2),
    blend b x.2 (H x).2)

def regularMix (H : Total k q → Total k q) (b : ℝ) (x : Total k q) : Prop :=
  blend b x.1.2.1 (H x).1.2.1 ≠ 0 ∧ blend b x.1.2.2 (H x).1.2.2 ≠ 0

variable {H : Total k q → Total k q} {b : ℝ} {z : Tang k q}

theorem mixAt_fixed (fix : ∀ z, H (z,0) = (z,0)) (b : ℝ) (z : Tang k q) :
    mixAt H b (z,0) = (z,0) := by
  simp [mixAt,fix,radialMix_self,Corner.blend_self]

theorem regularMix_near (hc : Continuous H) {x : Total k q} (h : regularMix H b x) :
    ∀ᶠ y : ℝ × Total k q in 𝓝 (b,x), regularMix H y.1 y.2 := by
  have c : Continuous (fun y : ℝ × Total k q =>
      blend y.1 y.2.1.2.1 (H y.2).1.2.1) := by unfold blend; fun_prop
  have e : Continuous (fun y : ℝ × Total k q =>
      blend y.1 y.2.1.2.2 (H y.2).1.2.2) := by unfold blend; fun_prop
  exact (c.continuousAt.eventually_ne h.1).and (e.continuousAt.eventually_ne h.2)

theorem band_nonzero (hz : z ∈ band k q) : z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 := by
  simp only [band,mem_prod,Metric.mem_sphere,dist_zero_right] at hz
  exact ⟨norm_ne_zero_iff.mp (hz.2.1.trans_ne one_ne_zero),
    norm_ne_zero_iff.mp (hz.2.2.trans_ne one_ne_zero)⟩

theorem regularMix_center (fix : ∀ z, H (z,0) = (z,0)) (hz : z ∈ band k q) (b : ℝ) :
    regularMix H b (z,0) := by
  simpa only [regularMix,fix,Corner.blend_self] using band_nonzero hz

theorem regularMix_width (hc : Continuous H) (fix : ∀ z, H (z,0) = (z,0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ Icc (0:ℝ) 1, ∀ z ∈ band k q, ∀ s : ℝ, |s| < δ →
      regularMix H b (z,s) := by
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1 ×ˢ band k q,
      regularMix H y.1 (y.2,s) := by
    apply (isCompact_Icc.prod compact_band).eventually_forall_of_forall_eventually
    intro y hy
    have c : Continuous (fun w : ℝ × ℝ × Tang k q => (w.2.1,w.2.2,w.1)) := by fun_prop
    exact (c.continuousAt (x := (0,y))).eventually
      (regularMix_near hc (regularMix_center fix hy.2 y.1))
  obtain ⟨δ,hd,step⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨δ,hd,fun b hb z hz s hs => step (y := s) (by simpa [Real.dist_eq] using hs)
    (b,z) ⟨hb,hz⟩⟩

def interpolate (H : Total k q → Total k q) (u : ℝ × ℝ → ℝ)
    (w : ℝ × Total k q) := mixAt H (u (w.1,w.2.1.1)) w.2

theorem interpolate_nice (dh : ContDiff ℝ ∞ H) (fix : ∀ z, H (z,0) = (z,0))
    {u : ℝ × ℝ → ℝ} (du : ContDiff ℝ ∞ u) (hz : z ∈ band k q) (b : ℝ) :
    Nice (interpolate H u) (b,z,0) := by
  let v := fun w : ℝ × Total k q => u (w.1,w.2.1.1)
  have dv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have c : Continuous (fun w : ℝ × Total k q => (v w,w.2)) := dv.continuous.prodMk continuous_snd
  have da : ContDiff ℝ ∞ (fun w : ℝ × Total k q => w.2.1.2.1) := by fun_prop
  have db : ContDiff ℝ ∞ (fun w : ℝ × Total k q => w.2.1.2.2) := by fun_prop
  have e := band_nonzero hz
  apply Corner.smoothNear_of_eventually
  filter_upwards [(c.continuousAt (x := (b,z,0))).eventually
    (regularMix_near dh.continuous (regularMix_center fix hz (v (b,z,0)))),
    (da.continuous.continuousAt (x := (b,z,0))).eventually_ne e.1,
    (db.continuous.continuousAt (x := (b,z,0))).eventually_ne e.2] with w hw ha hb
  have d₁ : ContDiffAt ℝ ∞ (fun w => blend (v w) w.2.1.2.1 (H w.2).1.2.1) w := by
    unfold blend; fun_prop
  have d₂ : ContDiffAt ℝ ∞ (fun w => blend (v w) w.2.1.2.2 (H w.2).1.2.2) w := by
    unfold blend; fun_prop
  have dt : ContDiffAt ℝ ∞ (fun w : ℝ × Total k q => w.2.1.1) w := by fun_prop
  have ds : ContDiffAt ℝ ∞ (fun w => blend (v w) w.2.2 (H w.2).2) w := by
    unfold blend; fun_prop
  exact (dt.prodMk (((da.contDiffAt.norm ℝ ha).smul
    (((d₁.norm ℝ hw.1).inv (norm_ne_zero_iff.mpr hw.1)).smul d₁)).prodMk
    ((db.contDiffAt.norm ℝ hb).smul
      (((d₂.norm ℝ hw.2).inv (norm_ne_zero_iff.mpr hw.2)).smul d₂)))).prodMk ds

theorem packed_iff {r : ℝ} {x : Total k q} :
    x ∈ range (fun w : ℝ × Edge k q r => pack w.1 w.2) ↔
      ‖x.1.2.1‖ = 1 ∧ ‖x.1.2.2‖ = 1 ∧ x.2 ∈ Ioo (-r) r := by
  constructor
  · rintro ⟨⟨t,p⟩,rfl⟩
    exact ⟨p.1.1.property,p.1.2.property,p.2.property⟩
  · rintro ⟨h,g,m⟩
    exact ⟨(x.1.1,(⟨_,h⟩,⟨_,g⟩),⟨_,m⟩),rfl⟩

variable {t : ℝ} {p : Edge k q R.width} {f : ℝ → M.X → M.X}

theorem model_of_mix {v : Total k q → ℝ} (hc : Continuous H) (cv : Continuous v)
    (h : regularMix H (v (pack t p)) (pack t p))
    {G : Total k q → Total k q} (hg : ∀ x, G x = mixAt H (v x) x)
    (nice : Nice G (pack t p))
    (inv : ∃ j : OpenPartialHomeomorph (Total k q) (Total k q), pack t p ∈ j.source ∧
      (j : Total k q → Total k q) = G ∧ ContDiffOn ℝ ∞ j.symm j.target)
    (eq : ∀ᶠ w in 𝓝 (t,p), ∃ y : Edge k q R.width,
      G (pack w.1 w.2) = pack w.1 y ∧ f w.1 (R.seam w.2) = R.seam y) :
    Model R f t p := by
  obtain ⟨y,hy,_⟩ := eq.self_of_nhds
  have ht : (G (pack t p)).2 ∈ Ioo (-R.width) R.width := by
    change G (pack t p) = pack t y at hy
    rw [hy]
    exact y.2.property
  have ev : ∀ᶠ x in 𝓝 (pack t p), regularMix H (v x) x ∧
      x.2 ∈ Ioo (-R.width) R.width ∧ (G x).2 ∈ Ioo (-R.width) R.width :=
    (((cv.prodMk continuous_id).continuousAt).eventually (regularMix_near hc h)).and
      ((continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem p.2.property)).and
        (nice.diff.continuousAt.snd.eventually (isOpen_Ioo.eventually_mem ht)))
  obtain ⟨U,o,m,dg⟩ := nice
  obtain ⟨V,hv,ov,mv⟩ := mem_nhds_iff.mp ev
  obtain ⟨J,mj,ej,dj⟩ := inv
  let j := J.restrOpen (U ∩ V) (o.inter ov)
  have e : (j : Total k q → Total k q) = G := ej
  refine ⟨j,⟨mj,m,mv⟩,?_,dj.mono (fun _ h => h.1),?_,by rw [e]; exact eq⟩
  · rw [e]
    exact dg.mono (fun _ h => h.2.1)
  · intro x hx
    obtain ⟨hn,hi,ho⟩ := hv hx.2.2
    rw [packed_iff,packed_iff,e]
    rw [hg] at ho ⊢
    change blend (v x) x.2 (H x).2 ∈ Ioo (-R.width) R.width at ho
    simp only [mixAt,radialMix_norm hn.1,radialMix_norm hn.2,hi,ho,and_true]

theorem model_of_fixed (e : ∀ᶠ w in 𝓝 (t,p), f w.1 (R.seam w.2) = R.seam w.2) :
    Model R f t p := by
  refine ⟨OpenPartialHomeomorph.refl _,mem_univ _,contDiff_id.contDiffOn,
    contDiff_id.contDiffOn,fun _ _ => Iff.rfl,?_⟩
  exact e.mono fun w hw => ⟨w.2,rfl,hw⟩

theorem mixAt_pack {r : ℝ} {p y l : Edge k q r}
    (e : H (pack t p) = pack t y)
    (h : regularMix H b (pack t p))
    (hr : l.1 = rimBlend b p.1 y.1)
    (hs : l.2.val = blend b p.2.val y.2.val) :
    mixAt H b (pack t p) = pack t l := by
  unfold regularMix at h
  rw [e] at h
  rw [mixAt,e]
  exact Prod.ext (Prod.ext rfl (by
    change (radialMix b p.1.1.val y.1.1.val,radialMix b p.1.2.val y.1.2.val) =
      (l.1.1.val,l.1.2.val)
    rw [hr,radialMix_sphere _ _ _ h.1,radialMix_sphere _ _ _ h.2]
    rfl)) hs.symm

theorem model_of_representation {v : Total k q → ℝ} (hc : Continuous H) (cv : Continuous v)
    (h : regularMix H (v (pack t p)) (pack t p))
    {G : Total k q → Total k q} (hg : ∀ x, G x = mixAt H (v x) x)
    (nice : Nice G (pack t p))
    (inv : ∃ j : OpenPartialHomeomorph (Total k q) (Total k q), pack t p ∈ j.source ∧
      (j : Total k q → Total k q) = G ∧ ContDiffOn ℝ ∞ j.symm j.target)
    (eq : ∀ᶠ w in 𝓝 (t,p), ∃ y l : Edge k q R.width,
      H (pack w.1 w.2) = pack w.1 y ∧
      l.1 = rimBlend (v (pack w.1 w.2)) w.2.1 y.1 ∧
      l.2.val = blend (v (pack w.1 w.2)) w.2.2.val y.2.val ∧
      f w.1 (R.seam w.2) = R.seam l) : Model R f t p := by
  apply model_of_mix hc cv h hg nice inv
  have c : Continuous (fun w : ℝ × Edge k q R.width => pack w.1 w.2) := by
    unfold pack
    fun_prop
  filter_upwards [eq,(((cv.comp c).prodMk c).continuousAt (x := (t,p))).eventually
    (regularMix_near hc h)] with w ew hw
  obtain ⟨y,l,hy,hr,hs,hl⟩ := ew
  exact ⟨l,(hg _).trans (mixAt_pack hy hw hr hs),hl⟩

/-- Data on one side of the seam, or on both sides at the smooth endpoint. -/
def usable (R : Replacement a M) (B : Motion R) (τ : ℝ → ℝ)
    (S : Set ℝ) (v : Total k q → ℝ) (t : ℝ) (p : Edge k q R.width) : Prop :=
  ∃ H : Total k q → Total k q, Continuous H ∧ Continuous v ∧
    regularMix H (v (pack t p)) (pack t p) ∧
    (∀ s ∈ Icc (-1:ℝ) 2, ∀ x : Edge k q R.width, x.2.val ∈ S →
      ∃ y, R.seam y = B.path (τ s) (R.seam x) ∧ H (pack s x) = pack s y) ∧
    Nice (fun x => mixAt H (v x) x) (pack t p) ∧
    ∃ j : OpenPartialHomeomorph (Total k q) (Total k q), pack t p ∈ j.source ∧
      (j : Total k q → Total k q) = (fun x => mixAt H (v x) x) ∧
      ContDiffOn ℝ ∞ j.symm j.target

def agrees (B : Motion R) (f : ℝ → M.X → M.X) (b : ℝ → ℝ → ℝ) : Prop :=
  ∀ t (p y : Edge k q R.width), R.seam y = B.path (firstTime t) (R.seam p) →
    ∃ l : Edge k q R.width, l.1 = rimBlend (b t p.2.val) p.1 y.1 ∧
      l.2.val = blend (b t p.2.val) p.2.val y.2.val ∧ f t (R.seam p) = R.seam l

theorem usable.model {B : Motion R} {τ : ℝ → ℝ} {S : Set ℝ} {v : Total k q → ℝ}
    {b : ℝ → ℝ → ℝ} (h : usable R B τ S v t p) (e : agrees B f b)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : S ∈ 𝓝 p.2.val)
    (stage : ∀ᶠ s in 𝓝 t, τ s = firstTime s ∧ ∀ x : Edge k q R.width,
      v (pack s x) = b s x.2.val) : Model R f t p := by
  obtain ⟨H,hc,cv,hn,rep,nice,inv⟩ := h
  apply model_of_representation hc cv hn (fun _ => rfl) nice inv
  have ht' : Icc (-1:ℝ) 2 ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have c : Continuous (fun w : ℝ × Edge k q R.width => w.2.2.val) := by fun_prop
  filter_upwards [(continuous_fst.continuousAt (x := (t,p))).eventually stage,
    (continuous_fst.continuousAt (x := (t,p))).preimage_mem_nhds ht',
    (c.continuousAt (x := (t,p))).preimage_mem_nhds hp] with w hw hs hm
  obtain ⟨y,hy,he⟩ := rep w.1 hs w.2 hm
  rw [hw.1] at hy
  obtain ⟨l,hl⟩ := e _ _ _ hy
  exact ⟨y,l,he,by rw [hw.2]; exact hl⟩

theorem models_by_stages {B : Motion R} {χ last : ℝ → ℝ} {δ : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hp : |p.2.val| < δ)
    (e : agrees B f (fun t s => (1-last t)*χ s + last t))
    (stage : (∀ᶠ s in 𝓝 t, last s = 0) ∨ (∀ᶠ s in 𝓝 t, firstTime s = 1))
    (zero : ∀ᶠ s in 𝓝 (0:ℝ), χ s = 0)
    (pos : usable R B firstTime (Icc 0 δ) (fun x => χ x.2) t p)
    (neg : usable R B firstTime (Icc (-δ) 0) (fun x => χ x.2) t p)
    (lastStep : usable R B (fun _ => 1) (Icc (-δ) δ)
      (fun x => (1-last x.1.1)*χ x.2 + last x.1.1) t p) : Model R f t p := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hp
  rcases stage with h|h
  · have st : ∀ᶠ s in 𝓝 t, firstTime s = firstTime s ∧ ∀ x : Edge k q R.width,
        χ (pack s x).2 = (1-last s)*χ x.2.val + last s := by
      filter_upwards [h] with s hs
      simp [hs,pack]
    rcases lt_trichotomy p.2.val 0 with m|m|m
    · exact neg.model e ht (Icc_mem_nhds lo m) st
    · apply model_of_fixed
      have c : Continuous (fun w : ℝ × Edge k q R.width => w.2.2.val) := by fun_prop
      have z : ∀ᶠ s in 𝓝 p.2.val, χ s = 0 := m.symm ▸ zero
      have ht' : Icc (-1:ℝ) 2 ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨_,_,_,_,rp,_⟩ := pos
      obtain ⟨_,_,_,_,rn,_⟩ := neg
      filter_upwards [(continuous_fst.continuousAt (x := (t,p))).eventually h,
        (continuous_fst.continuousAt (x := (t,p))).preimage_mem_nhds ht',
        (c.continuousAt (x := (t,p))).eventually z,
        (c.continuousAt (x := (t,p))).preimage_mem_nhds (Icc_mem_nhds lo hi)] with w hw hs hz hm
      have ex : ∃ y, R.seam y = B.path (firstTime w.1) (R.seam w.2) := by
        rcases le_total 0 w.2.2.val with a|a
        · obtain ⟨y,hy,_⟩ := rp _ hs w.2 ⟨a,hm.2⟩
          exact ⟨y,hy⟩
        · obtain ⟨y,hy,_⟩ := rn _ hs w.2 ⟨hm.1,a⟩
          exact ⟨y,hy⟩
      obtain ⟨y,hy⟩ := ex
      obtain ⟨l,hl,hh,he⟩ := e _ _ _ hy
      simp [hw,hz,rimBlend,blend] at hl hh
      exact he.trans (congrArg R.seam (Prod.ext hl (Subtype.ext hh)))
    · exact pos.model e ht (Icc_mem_nhds m hi) st
  · exact lastStep.model e ht (Icc_mem_nhds lo hi) (h.mono fun _ hs => ⟨hs.symm,fun _ => rfl⟩)

theorem inverse_endpoint (B : Motion R)
    (hf : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x) :
    ∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1).symm x := by
  intro x n s g y _
  simpa [Function.comp_def] using (hf _ n s ((B.path 1).symm ∘ g) y rfl).symm

/-- Indices 0 and 1 follow the motion from opposite sides of the seam.
Index 2 uses the terminal diffeomorphism on an interval across the seam. -/
def stageSet (δ : ℝ) (i : Fin 3) : Set ℝ :=
  if i = 0 then Icc 0 δ else if i = 1 then Icc (-δ) 0 else Icc (-δ) δ

def stageTime (i : Fin 3) : ℝ → ℝ := if i = 2 then fun _ => 1 else firstTime

def stageFraction (last : ℝ → ℝ) (i : Fin 3) (w : ℝ × ℝ) : ℝ :=
  if i = 2 then (1 - last w.2) * w.1 + last w.2 else w.1

theorem stageTime_smooth (i : Fin 3) : ContDiff ℝ ∞ (stageTime i) := by
  unfold stageTime firstTime
  split <;> fun_prop

theorem stageTime_range (i : Fin 3) (s : ℝ) : stageTime i s ∈ Icc (0:ℝ) 1 := by
  unfold stageTime
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

variable {δ ρ : ℝ} {last χ : ℝ → ℝ}

theorem stageFraction_smooth (dl : ContDiff ℝ ∞ last) (i : Fin 3) :
    ContDiff ℝ ∞ (stageFraction last i) := by
  unfold stageFraction
  by_cases e : i = 2 <;> simp only [e, ↓reduceIte] <;> fun_prop

theorem stageFraction_range (hl : ∀ s, last s ∈ Icc (0:ℝ) 1)
    (i : Fin 3) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (s : ℝ) :
    stageFraction last i (x,s) ∈ Icc (0:ℝ) 1 := by
  unfold stageFraction
  split
  · have h := hl s
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) hx.1) h.1,
      by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hx.2)]⟩
  · exact hx

theorem stageSet_properties (hd : 0 < δ) (i : Fin 3) :
    IsCompact (stageSet δ i) ∧ 0 ∈ stageSet δ i ∧ stageSet δ i ⊆ Icc (-δ) δ ∧
    ((∀ t, stageTime i t = 1) ∨ (∀ s ∈ stageSet δ i, 0 ≤ s) ∨
      (∀ s ∈ stageSet δ i, s ≤ 0)) ∧
    ∃ b : ℝ, b ≠ 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ b*s → s ∈ stageSet δ i := by
  have h := neg_lt_zero.mpr hd
  fin_cases i
  · change IsCompact (Icc (0:ℝ) δ) ∧ _
    refine ⟨isCompact_Icc,⟨le_rfl,hd.le⟩,Icc_subset_Icc h.le le_rfl,
      Or.inr (Or.inl fun _ hs => hs.1),1,one_ne_zero,?_⟩
    filter_upwards [gt_mem_nhds hd] with s hs m
    exact ⟨by simpa using m,le_of_lt hs⟩
  · refine ⟨isCompact_Icc,⟨h.le,le_rfl⟩,Icc_subset_Icc le_rfl hd.le,
      Or.inr (Or.inr fun _ hs => hs.2),-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    filter_upwards [lt_mem_nhds h] with s hs m
    exact ⟨le_of_lt hs,by simpa using m⟩
  · refine ⟨isCompact_Icc,⟨h.le,hd.le⟩,Subset.rfl,Or.inl fun _ => rfl,1,one_ne_zero,?_⟩
    filter_upwards [Icc_mem_nhds h hd] with s hs _
    exact hs

theorem band_rim (hz : z ∈ band k q) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ p : Rim k q, z = (t,p.1.val,p.2.val) := by
  simp only [band,mem_prod,Metric.mem_sphere,dist_zero_right] at hz
  exact ⟨z.1,hz.1,(⟨_,hz.2.1⟩,⟨_,hz.2.2⟩),rfl⟩

theorem pack_band (ht : t ∈ Icc (0:ℝ) 1) (x : Edge k q δ) : (pack t x).1 ∈ band k q := by
  simpa only [band,mem_prod,Metric.mem_sphere,dist_zero_right,pack] using
    And.intro ht (And.intro x.1.1.property x.1.2.property)

variable {B : Motion R} {A : Fin 3 → Total k q → Total k q}

theorem common_mix_width (hd : 0 < δ) (dA : ∀ i, ContDiff ℝ ∞ (A i))
    (fix : ∀ i z, A i (z,0) = (z,0)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ i b, b ∈ Icc (0:ℝ) 1 →
      ∀ z ∈ band k q, ∀ s : ℝ, |s| < r → regularMix (A i) b (z,s) := by
  choose η hη good using fun i => regularMix_width (dA i).continuous (fix i)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  exact ⟨min δ (η j),lt_min hd (hη j),min_le_left _ _,fun i b hb z hz s hs =>
    good i b hb z hz s (hs.trans_le ((min_le_right _ _).trans (hj i (Finset.mem_univ i))))⟩

def familyMix (A : Fin 3 → Total k q → Total k q) (last : ℝ → ℝ) (i : Fin 3) :=
  interpolate (A i) (stageFraction last i)

theorem familyMix_data (dA : ∀ i, ContDiff ℝ ∞ (A i))
    (fix : ∀ i z, A i (z,0) = (z,0))
    (dl : ContDiff ℝ ∞ last) (hl : ∀ s, last s ∈ Icc (0:ℝ) 1)
    (i : Fin 3) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (z : Tang k q) (hz : z ∈ band k q) :
    Nice (familyMix A last i) (b,z,0) ∧
    (∀ᶠ w : ℝ × Tang k q in 𝓝 (b,z), familyMix A last i (w.1,w.2,0) = (w.2,0)) ∧
    ∃ c ∈ Icc (0:ℝ) 1, ∀ᶠ s in 𝓝 (0:ℝ),
      (familyMix A last i (b,z,s)).2 = (1-c)*s + c*(A i (z,s)).2 := by
  refine ⟨interpolate_nice (dA i) (fix i) (stageFraction_smooth dl i) hz b,
    Eventually.of_forall fun w => mixAt_fixed (fix i) _ _,
    _,stageFraction_range hl i hb z.1,Eventually.of_forall fun s => ?_⟩
  simp only [familyMix,interpolate,mixAt,blend,smul_eq_mul]

theorem models_of_weight {r : ℝ}
    (dA : ∀ i, ContDiff ℝ ∞ (A i))
    (rep : ∀ i s, s ∈ Icc (-1:ℝ) 2 → ∀ x : Edge k q R.width, x.2.val ∈ stageSet δ i →
      ∃ y, R.seam y = B.path (stageTime i s) (R.seam x) ∧ A i (pack s x) = pack s y)
    (dl : ContDiff ℝ ∞ last) (hl : ∀ s, last s ∈ Icc (0:ℝ) 1)
    (hr : r ≤ δ)
    (good : ∀ i b, b ∈ Icc (0:ℝ) 1 → ∀ z ∈ band k q, ∀ s : ℝ, |s| < r →
      regularMix (A i) b (z,s))
    (lt : ρ < r) (dc : ContDiff ℝ ∞ χ) (hc : ∀ s, χ s ∈ Icc (0:ℝ) 1)
    (zero : ∀ᶠ s in 𝓝 (0:ℝ), χ s = 0)
    (localInv : ∀ i z, z ∈ band k q → ∀ s : ℝ, |s| ≤ ρ →
      Nice (fun x : Total k q => familyMix A last i (χ x.2,x)) (z,s) ∧
      ∃ j : OpenPartialHomeomorph (Total k q) (Total k q), (z,s) ∈ j.source ∧
        (j : Total k q → Total k q) = (fun x => familyMix A last i (χ x.2,x)) ∧
        ContDiffOn ℝ ∞ j.symm j.target)
    (e : agrees B f (fun t s => (1-last t)*χ s + last t))
    (stage : ∀ t, (∀ᶠ s in 𝓝 t, last s = 0) ∨ (∀ᶠ s in 𝓝 t, firstTime s = 1)) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Edge k q R.width, |p.2.val| ≤ ρ → Model R f t p := by
  intro t ht p hp
  have hz := pack_band ht p
  have useStage (i : Fin 3) : usable R B (stageTime i) (stageSet δ i)
      (fun x => stageFraction last i (χ x.2,x.1.1)) t p := by
    refine ⟨A i,(dA i).continuous,?_,good i _ (stageFraction_range hl i (hc _) t)
      _ hz _ (hp.trans_lt lt),rep i,localInv i _ hz _ hp⟩
    exact (stageFraction_smooth dl i).continuous.comp
      ((dc.continuous.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))
  exact models_by_stages ht ((hp.trans_lt lt).trans_le hr) e (stage t) zero
    (useStage 0) (useStage 1) (useStage 2)

theorem exterior_fraction (one : ∀ s, ρ ≤ |s| → χ s = 1)
    (x : M.X) (out : x ∉ R.seam '' {p | |p.2.val| ≤ ρ}) (l : ℝ)
    (p : Edge k q R.width) (he : R.seam p = x) :
    (1-l)*χ p.2.val + l = 1 := by
  have h : ρ < |p.2.val| := lt_of_not_ge fun h => out ⟨p,h,he⟩
  rw [one _ h.le,mul_one,sub_add_cancel]

/-- For the disk birth and cap there is no seam to smooth. -/
theorem motion_empty_rim (B : Motion R) (empty : IsEmpty (Rim k q)) :
    ∃ (ρ : ℝ) (f : ℝ → M.X → M.X), 0 < ρ ∧ ρ < R.width ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x, f t x = x) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ x, f t x = B.path 1 x) ∧
      (∀ t x, x ∉ R.seam '' {p | |p.2.val| ≤ ρ} → f t x = B.path (firstTime t) x) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Edge k q R.width, |p.2.val| ≤ ρ → Model R f t p := by
  refine ⟨R.width/2,fun t x => B.path (firstTime t) x,half_pos R.pos,half_lt_self R.pos,
    ?_,?_,fun _ _ _ => rfl,fun _ _ p => (empty.false p.1).elim⟩
  · intro t ht x
    have e : firstTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [e,B.start]
  · intro t ht x
    have e : firstTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [e]

theorem ambient_motion : ambientMotionType.{u} := by
  intro d k q L M a R B hf
  obtain ⟨u,hu,ur,fu⟩ := extensions B hf
  obtain ⟨v,hv,vr,gv⟩ := extensions (Piecewise.inverse B) (inverse_endpoint B hf)
  let δ := min u v
  have hd : 0 < δ := lt_min hu hv
  have dr : δ < R.width := (min_le_left _ _).trans_lt ur
  have aux (i : Fin 3) : ∃ H : Total k q → Total k q, ContDiff ℝ ∞ H ∧
      (∀ z, H (z,0) = (z,0)) ∧ Represents B (stageTime i) (stageSet δ i) H ∧
      ∀ z ∈ band k q, 0 < (fderiv ℝ H (z,0) (0,1)).2 := by
    obtain ⟨hc,h0,hs,side,b,hb,ray⟩ := stageSet_properties hd i
    have su : δ ≤ u := min_le_left _ _
    have sv : δ ≤ v := min_le_right _ _
    obtain ⟨F,dF,rF⟩ := fu _ hc (hs.trans (Icc_subset_Icc (neg_le_neg su) su))
      _ (stageTime_smooth i) (stageTime_range i) side
    obtain ⟨G,dG,rG⟩ := gv _ hc (hs.trans (Icc_subset_Icc (neg_le_neg sv) sv))
      _ (stageTime_smooth i) (stageTime_range i) side
    have df : ContDiff ℝ ∞ (flat F) := by unfold flat; fun_prop
    have dg : ContDiff ℝ ∞ (flat G) := by unfold flat; fun_prop
    refine ⟨flat F,df,flat_fixed F,rF.flat h0,?_⟩
    intro z hz
    obtain ⟨t,ht,p,rfl⟩ := band_rim hz
    exact normal df dg (flat_fixed F) (flat_fixed G) (rF.flat h0) (rG.flat h0)
      t ht p b hb ray
  choose A dA fix rep pos using aux
  have dl : ContDiff ℝ ∞ lastTime := by unfold lastTime; fun_prop
  have hl : ∀ s, lastTime s ∈ Icc (0:ℝ) 1 := fun _ =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have seam : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ z ∈ band k q,
      Damping.AtSeam (familyMix A lastTime i) a z := by
    intro i a ha z hz
    obtain ⟨nice,plane,c,hc,height⟩ := familyMix_data dA fix dl hl i a ha z hz
    exact Damping.of_interpolation nice plane hc
      ((dA i).differentiable (by simp) _) (pos i z hz) height
  obtain ⟨r,hr,rd,good⟩ := common_mix_width hd dA fix
  obtain ⟨ρ,χ,hρ,lt,dc,hc,zero,one,inv⟩ :=
    Damping.common_weight compact_band (familyMix A lastTime) seam r hr
  let C : ℝ → unitInterval := fun s => ⟨χ s,hc s⟩
  refine ⟨ρ,patch B C,hρ,(lt.trans_le rd).trans dr,
    start B C,finish B C,?_,?_⟩
  · intro t x out
    exact full B C t x (exterior_fraction one x out (lastTime t))
  · refine models_of_weight dA rep dl hl rd good lt dc hc zero inv ?_ stages
    intro t p y e
    exact ⟨Strip.join (fraction C t p.2.val) p y,rfl,rfl,eval B C t p y e⟩

end JointTopology.RelativeTrace.Graph.Strip
