import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound

noncomputable section
namespace JointTopology.TraceMorse
open HandleData SurgeryData QuadraticData MorseData Set DualData QuadraticTransport
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}
open Quadratic Filter Topology SmoothManifolds.ModelData
open scoped ContDiff
variable {n : ℕ} {s : Set (Euclidean n)} {t : s} {g : s → L.X} {h : s → M.X}
variable {b : ℝ} {C : Cobordism L M}
variable (G : Gluing a b C)
theorem quadratic_bounds (x : C.W.X) : G.height x ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨z|p,e⟩ := G.quotient.surjective x
  · change G.inside z = x at e
    rw [← e,G.onBlock]
    exact z.property.1
  · change G.outside p = x at e
    rw [← e,G.onCylinder]
    exact p.2.property

theorem quadratic_low : level G.height (-1) = range C.incoming.map := by
  ext x
  constructor
  · intro hx
    change G.height x = -1 at hx
    obtain ⟨z|p,e⟩ := G.quotient.surjective x
    · change G.inside z = x at e
      rw [← e,G.onBlock] at hx
      have hz : z.val ∈ range (@bottom k q b) := by
        rw [bottom_range (G.small.1.trans G.small.2)]
        exact ⟨z.property,hx⟩
      obtain ⟨w,hw⟩ := hz
      obtain ⟨u,hu,eu⟩ := G.low w
      exact ⟨_,eu.symm.trans ((congrArg G.inside (Subtype.ext (hu.trans hw))).trans e)⟩
    · change G.outside p = x at e
      rw [← e,G.onCylinder] at hx
      have hp : p = (p.1,⟨-1,le_rfl,by norm_num⟩) := Prod.ext rfl (Subtype.ext hx)
      exact ⟨_,(G.left p.1).symm.trans ((congrArg G.outside hp.symm).trans e)⟩
  · rintro ⟨y,rfl⟩
    change G.height (C.incoming.map y) = -1
    rw [← G.ends.left.base y,G.incoming]; simp

theorem quadratic_high : level G.height 1 = range C.outgoing.map := by
  ext x
  constructor
  · intro hx
    change G.height x = 1 at hx
    obtain ⟨z|p,e⟩ := G.quotient.surjective x
    · change G.inside z = x at e
      rw [← e,G.onBlock] at hx
      have hz : z.val ∈ range (fun w : Wall q k => (bottom b w).swap) := by
        rw [top_range (G.small.1.trans G.small.2)]
        exact ⟨z.property,hx⟩
      obtain ⟨w,hw⟩ := hz
      obtain ⟨u,hu,eu⟩ := G.high w
      exact ⟨_,eu.symm.trans ((congrArg G.inside (Subtype.ext (hu.trans hw))).trans e)⟩
    · change G.outside p = x at e
      rw [← e,G.onCylinder] at hx
      have hp : p = (p.1,finish) := Prod.ext rfl (Subtype.ext hx)
      exact ⟨_,(G.right p.1).symm.trans ((congrArg G.outside hp.symm).trans e)⟩
  · rintro ⟨y,rfl⟩
    change G.height (C.outgoing.map y) = 1
    rw [← G.ends.right.base y,G.outgoing]; simp

theorem quadratic_height :
    ∃ D : Collared C, Height D [k] (rescale (1/2) (1/2) G.height) := by
  let f := rescale (1/2) (1/2) G.height
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hm : IsMorse C.W.smooth f := morse_rescale ha _ G.morse
  obtain ⟨z,hz,hi,hc⟩ := G.critical
  have crit (x) : IsCritical C.W.smooth f x ↔ x = G.inside z :=
    (critical_rescale_iff ha.ne' _).trans (hc x)
  have cv : f (G.inside z) = 1/2 := by
    simp [f,rescale,G.onBlock,hz,QuadraticData.f]
  obtain ⟨J,hJ,eJ⟩ := DCollar.scale (X := L.toBody) G.ends.left
    (G.ends.left.width/2) 2 (half_pos G.ends.left.pos) (by norm_num) (by linarith)
  obtain ⟨K,hK,eK⟩ := DCollar.scale (X := M.toBody) G.ends.right
    (G.ends.right.width/2) 2 (half_pos G.ends.right.pos) (by norm_num) (by linarith)
  refine ⟨⟨J,K⟩,hm,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨l,r⟩ := quadratic_bounds G x
    change (1:ℝ)/2 * G.height x + 1/2 ∈ Icc 0 1
    exact ⟨by linarith,by linarith⟩
  · rw [← quadratic_low G]
    ext x
    change (1:ℝ)/2 * G.height x + 1/2 = 0 ↔ G.height x = -1
    constructor <;> intro <;> linarith
  · rw [← quadratic_high G]
    ext x
    change (1:ℝ)/2 * G.height x + 1/2 = 1 ↔ G.height x = 1
    constructor <;> intro <;> linarith
  · apply regular_of_no_critical hm.1
    intro x hx h
    rw [(crit x).mp h,cv] at hx
    norm_num at hx
  · apply regular_of_no_critical hm.1
    intro x hx h
    rw [(crit x).mp h,cv] at hx
    norm_num at hx
  · obtain ⟨ε,hε,he⟩ := exists_between (lt_min J.pos K.pos)
    refine ⟨ε,hε,(lt_min_iff.mp he).1,(lt_min_iff.mp he).2,?_,?_⟩
    · intro p _
      obtain ⟨q,hq,eq⟩ := eJ p
      change rescale _ _ _ (J.j p) = _
      rw [eq,rescale,G.incoming]
      dsimp
      linarith
    · intro p _
      obtain ⟨q,hq,eq⟩ := eK p
      change rescale _ _ _ (K.j p) = _
      rw [eq,rescale,G.outgoing]
      dsimp
      linarith
  · refine ⟨fun _ => G.inside z, ?_, ?_, ?_⟩
    · intro i j h
      exact (h.ne (Subsingleton.elim (α := Fin 1) i j)).elim
    · intro i
      have e : i = (⟨0,by simp⟩ : Fin [k].length) := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact index_rescale ha _ hi
    · intro x
      rw [crit]
      exact ⟨fun e => ⟨⟨0,by simp⟩,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩

open RimData

/-- The zero-dimensional disk needs no extension. Its enlarged version has
exactly the same points, with the identical ambient plot test. -/
private theorem cap_band (a : Framing L k 0) (hb : 0 < b) : Nonempty (Band a b) := by
  let w := b/2
  let R := max 1 (scale b w) + 1
  have hr : 1 < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hs : scale b w < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  let e : Wide k 0 R ≃ₜ Wall k 0 :=
    { toFun := fun p => (p.1,⟨p.2.val,by rw [Subsingleton.elim p.2.val 0,norm_zero]; norm_num⟩)
      invFun := includeWall hr
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk (fun p => by change ‖p.2.val‖ ≤ 1; rw [Subsingleton.elim p.2.val 0,norm_zero]; norm_num))
      continuous_invFun := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk (fun p => p.2.property.trans hr.le)) }
  refine ⟨⟨hb,w,half_pos hb,half_lt_self hb,R,hr,hs,a.a ∘ e,?_,fun _ => rfl⟩⟩
  exact ⟨a.emb.comp e.isEmbedding,fun z n s f t h =>
    a.smooth (e z) n s (e ∘ f) t (congrArg e h)⟩

theorem framed_quadratic_height (a : Framing L k q) (hb : 0 < b) :
    ∃ (M : Closed.{u} d) (C : Cobordism L M)
      (G : Gluing a b C) (D : Collared C), Height D [k] (rescale (1/2) (1/2) G.height) := by
  have h : Nonempty (Band a b) := by
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · exact cap_band a hb
    exact band_exists a hb hq
  obtain ⟨B⟩ := h
  obtain ⟨M,C,⟨G⟩⟩ := B.realize
  exact ⟨M,C,G,quadratic_height G⟩

section Smaller
variable {c : ℝ}

def smallPoint (c : ℝ) (p : Handle k q) := foot c (p.1.val,p.2.val)

private theorem small_bounds (hc : 0 < c) (hc1 : c < 1) (p : Handle k q) :
    -1 ≤ QuadraticData.f (smallPoint c p) ∧ QuadraticData.f (smallPoint c p) < 1 ∧
      r (smallPoint c p) ≤ c ∧
      (QuadraticData.f (smallPoint c p) = -1 ↔ ‖p.1.val‖ = 1) := by
  let z := smallPoint c p
  have hy : ‖z.2‖ ≤ radius (-1) c := by
    change ‖radius (-1) c • p.2.val‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos _ hc)]
    exact mul_le_of_le_one_right (radius_pos _ hc).le p.2.property
  have hr := (radius_bound hc z.2).mpr hy
  have hy1 : ‖z.2‖^2 < 1 := by nlinarith [sq_nonneg (‖z.2‖^2)]
  have hx : ‖z.1‖^2 = (1 + ‖z.2‖^2)*‖p.1.val‖^2 := by
    change ‖Real.sqrt (1 + ‖z.2‖^2) • p.1.val‖^2 = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (by positivity)]
  have le : ‖z.1‖^2 ≤ 1 + ‖z.2‖^2 := by
    rw [hx]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [p.1.property,norm_nonneg p.1.val])
  change -1 ≤ ‖z.2‖^2 - ‖z.1‖^2 ∧ ‖z.2‖^2 - ‖z.1‖^2 < 1 ∧
    ‖z.1‖^2 * ‖z.2‖^2 ≤ c ∧ (‖z.2‖^2 - ‖z.1‖^2 = -1 ↔ ‖p.1.val‖ = 1)
  refine ⟨by linarith,by linarith [sq_nonneg ‖z.1‖],
    (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans hr,?_⟩
  constructor
  · intro h
    have e : ‖p.1.val‖^2 = 1 := mul_left_cancel₀
      (show 1 + ‖z.2‖^2 ≠ 0 by positivity) (by linarith)
    nlinarith [norm_nonneg p.1.val]
  · intro e
    rw [e] at hx
    linarith

def smallBlock (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) (p : Handle k q) : block k q b :=
  let h := small_bounds hc hc1 p
  ⟨smallPoint c p,⟨h.1,h.2.1.le⟩,h.2.2.1.trans hcb.le⟩

theorem small_embedding (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    IsEmbedding (G.inside ∘ smallBlock hc hc1 hcb) ∧
    ∀ z, matchesAt (handlePlots k q) (charts C.W.smooth) (G.inside ∘ smallBlock hc hc1 hcb) z := by
  constructor
  · apply G.innerEmb.comp
    have := diskCompact k
    have := diskCompact q
    have h : Continuous (smallBlock (k := k) (q := q) hc hc1 hcb) := by
      apply Continuous.subtype_mk
      apply (foot_smooth c).continuous.comp
      fun_prop
    refine (h.isClosedEmbedding ?_).toIsEmbedding
    intro x y e
    have E := congrArg (fun z => unfoot c z.val) e
    change unfoot c (foot c (x.1.val,x.2.val)) = unfoot c (foot c (y.1.val,y.2.val)) at E
    rw [unfoot_foot hc,unfoot_foot hc] at E
    exact Prod.ext (Subtype.ext (congrArg Prod.fst E)) (Subtype.ext (congrArg Prod.snd E))
  · intro z n s g x _
    refine Iff.trans ?_ (G.innerSmooth _ n s (smallBlock hc hc1 hcb ∘ g) x rfl)
    change ambient (fun p : Handle k q => (p.1.val,p.2.val)) s g x ↔ ambient (smallPoint c) s g x
    exact ⟨fun h => ambientMap h isOpen_univ (mem_univ _) (foot_smooth c).contDiffOn (fun _ => rfl),
      fun h => ambientMap h isOpen_univ (mem_univ _) (unfoot_smooth c).contDiffOn
        (fun p => unfoot_foot hc (p.1.val,p.2.val))⟩

theorem small_attachment (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    ∃ A : unitInterval → Framing L k q, AttachTransport.Isotopy A ∧ A 0 = a ∧
      (∀ p, G.inside (smallBlock hc hc1 hcb (wall p)) = C.incoming.map ((A 1).a p)) ∧
      (∀ p, G.height (G.inside (smallBlock hc hc1 hcb p)) = -1 ↔ p ∈ range wall) ∧
      (∀ p, G.height (G.inside (smallBlock hc hc1 hcb p)) < 1 ∧
        r (smallBlock hc hc1 hcb p).val < b) := by
  have hb := hc.trans hcb
  have lt : radius (-1) c < radius (-1) b := by
    have hx := scale_strict hb (s := c-b) (t := 0) (by linarith) (by linarith)
    rw [scale_zero hb,scale,add_sub_cancel,div_lt_one (radius_pos _ hb)] at hx
    exact hx
  obtain ⟨A,hA,h0,H⟩ := Surgery.shrinkAttachment a (radius (-1) c / radius (-1) b)
    (div_pos (radius_pos _ hc) (radius_pos _ hb)) ((div_le_one (radius_pos _ hb)).mpr lt.le)
  refine ⟨A,hA,h0,?_,?_,?_⟩
  · intro p
    obtain ⟨y,hy,ey⟩ := H 1 p
    obtain ⟨z,hz,ez⟩ := G.low (p.1,y)
    rw [ey,← ez]
    apply congrArg G.inside
    apply Subtype.ext
    rw [hz]
    have eq : radius (-1) b • y.val = radius (-1) c • p.2.val := by
      simp [hy,smul_smul,mul_div_cancel₀ _ (radius_pos (-1) hb).ne']
    simp only [smallBlock,smallPoint,foot,wall,bottom,eq]
  · intro p
    rw [G.onBlock]
    refine (small_bounds hc hc1 p).2.2.2.trans ?_
    exact ⟨fun h => ⟨(⟨_,h⟩,p.2),rfl⟩,fun ⟨w,e⟩ => e ▸ w.1.property⟩
  · intro p
    rw [G.onBlock]
    exact ⟨(small_bounds hc hc1 p).2.1,(small_bounds hc hc1 p).2.2.1.trans_lt hcb⟩

private def trivialChange (k q : ℕ) : AttachTransport.Change k q where
  block := Homeomorph.refl _
  foot := Homeomorph.refl _
  blockSmooth := fun _ _ _ _ _ _ => Iff.rfl
  footSmooth := fun _ _ _ _ _ _ => Iff.rfl
  onWall := fun _ => rfl
  onFree := fun _ => Iff.rfl

/-- Align a marked step with the small wall. The induced outgoing map
transports the whole parametrization of each subsequent foot. -/
theorem align_step (hc : 0 < c) (hc1 : c < 1) (hcb : c < b)
    {A B : Closed.{u} d} {P : Cobordism A L} {Q : Cobordism A B}
    (D : Collared P) (S : Step P.outgoing Q.outgoing a)
    (hS : S.glue.old ∘ P.incoming.map = Q.incoming.map) :
    ∃ (a' : Framing L k q) (N : Closed.{u} d) (E : Cobordism A N)
      (T : Step P.outgoing E.outgoing a') (F : Q.W.X → E.W.X) (g : B.X → N.X),
      (∀ p, G.inside (smallBlock hc hc1 hcb (wall p)) = C.incoming.map (a'.a p)) ∧
      T.glue.old ∘ P.incoming.map = E.incoming.map ∧
      IsDiffeomorphism Q.W.smooth E.W.smooth F ∧ IsDiffeomorphism B.smooth N.smooth g ∧
      F ∘ Q.incoming.map = E.incoming.map ∧ F ∘ Q.outgoing.map = E.outgoing.map ∘ g ∧
      F ∘ S.glue.block = T.glue.block := by
  obtain ⟨α,hα,h0,hw,_⟩ := small_attachment G hc hc1 hcb
  obtain ⟨H,_,hH,_,_,e⟩ := Surgery.extendAttachment α hα univ isOpen_univ
    (fun _ _ => mem_univ _)
  have eq (p) : H (1,a.a p) = (α 1).a ((trivialChange k q).foot p) := by
    have := e.2 1 p
    rw [h0] at this
    exact this
  obtain ⟨f,_,_,_,N,E,T,F,g,_,_,_,_,_,_,_,_,_,⟨ε,hε,hf⟩,ht,hF,hg,ho,hold,hn⟩ :=
    Surgery.transportAttachment D a (α 1) S hS H hH (trivialChange k q) eq
  refine ⟨α 1,N,E,T,F,g,hw,ht,hF,hg,?_,ho,hn⟩
  have fix : f ∘ P.incoming.map = P.incoming.map := by
    funext x
    rw [Function.comp_apply,← D.left.base x]
    exact hf x _ hε
  rw [← hS,← Function.comp_assoc,hold,Function.comp_assoc,fix,ht]

end Smaller
namespace Shell
open QuadraticData
local notation "E" => QuadraticData.Plane

/-- For nonzero product the entire line of heights is accessible.
On either axis the height must keep its strict sign. -/
def Can (p l m : ℝ) := 0 < p ∨ ∃ up, regular up l ∧ regular up m

def polarShift (z : E k q) (l : ℝ) := recover ((coords z).1,l,r z)
def shiftTo (z : E k q) (l : ℝ) :=
  if 0 < r z then polarShift z l else move (decide (0 < f z)) z l

variable {z : E k q} {l m : ℝ}

theorem polar_form (h : 0 < r z) :
    ∃ u : Rim k q, z = recover (dirs u,f z,r z) ∧ (coords z).1 = dirs u := by
  obtain ⟨hx,hy,hz⟩ := recover_coords z h
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),hz.symm,rfl⟩

theorem shift_side (u : Rim k q) (hp : 0 < b) (l m : ℝ) :
    shiftTo (recover (dirs u,l,b)) m = recover (dirs u,m,b) := by
  have h := coords_recover u l _ hp
  have hr : r (recover (dirs u,l,b)) = b := congrArg (fun p => p.2.2) h
  rw [shiftTo,ite_eq_left (hp.trans_eq hr.symm),polarShift,h,hr]

theorem sign_eq {up : Bool} (h : regular up m) : decide (0 < m) = up := by
  cases up
  · exact decide_eq_false (not_lt.mpr (le_of_lt (show m < 0 from h)))
  exact decide_eq_true h

theorem shift_regular {up : Bool} (hz : regular up (f z)) (h : regular up m) :
    shiftTo z m = move up z m := by
  by_cases hp : 0 < r z
  · obtain ⟨u,e,_⟩ := polar_form hp
    conv_lhs => rw [e,shift_side u hp]
    exact (move_side u hp (f z) h).symm.trans
      (congrArg (fun w => move up w m) e.symm)
  simp [shiftTo,hp,sign_eq hz]

theorem shift_eq (h : Can (r z) (f z) l) :
    f (shiftTo z l) = l ∧ r (shiftTo z l) = r z ∧
    ∀ m, shiftTo (shiftTo z l) m = shiftTo z m := by
  rcases h with hp|⟨up,hz,hl⟩
  · obtain ⟨u,e,_⟩ := polar_form hp
    have he : shiftTo z l = recover (dirs u,l,r z) :=
      (congrArg (fun w => shiftTo w l) e).trans (shift_side u hp _ _)
    rw [he]
    have H := coords_recover u l _ hp
    refine ⟨congrArg (fun p => p.2.1) H,congrArg (fun p => p.2.2) H,fun m => ?_⟩
    rw [shift_side u hp]
    exact ((congrArg (fun w => shiftTo w m) e).trans (shift_side u hp _ _)).symm
  · rw [shift_regular hz hl]
    obtain ⟨hf,hr⟩ := move_eq (up := up) (z := z) hz (t := l) hl
    refine ⟨hf,hr,fun m => ?_⟩
    by_cases hp : 0 < r z
    · obtain ⟨u,e,_⟩ := polar_form hp
      have he := (congrArg (fun w => move up w l) e).trans (move_side u hp _ (up := up) (s := l) hl)
      rw [he,shift_side u hp]
      exact ((congrArg (fun w => shiftTo w m) e).trans (shift_side u hp _ _)).symm
    simp only [shiftTo,hr,hf,ite_eq_right hp,sign_eq hz,sign_eq hl]
    exact move_move (up := up) hz hl m

theorem shift_self (h : Can (r z) (f z) l) : shiftTo z (f z) = z := by
  rcases h with hp|⟨up,hz,_⟩
  · rw [shiftTo,ite_eq_left hp]
    exact (recover_coords z hp).2.2
  rw [shift_regular hz hz]
  exact move_self (up := up) hz

def domain (k q : ℕ) : Set (E k q × ℝ) := {p | Can (r p.1) (f p.1) p.2}

theorem domain_open : IsOpen (domain k q) := by
  have hr : Continuous (@r k q) := by unfold r; fun_prop
  apply IsOpen.union (isOpen_lt continuous_const (hr.comp continuous_fst))
  exact isOpen_iff_mem_nhds.mpr fun p ⟨up,hp⟩ =>
    Filter.mem_of_superset ((move_open (up := up)).mem_nhds hp) (fun _ h => ⟨up,h⟩)

theorem shift_smooth :
    ContDiffOn ℝ ∞ (fun p : E k q × ℝ => shiftTo p.1 p.2) (domain k q) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  rcases hp with hr|hm
  · let U := {w : E k q × ℝ | 0 < r w.1}
    have ho : IsOpen U := isOpen_lt continuous_const (by unfold r; fun_prop)
    have H : ContDiffOn ℝ ∞ (fun w : E k q × ℝ => coords w.1) U :=
      (smooth_coords k q).comp contDiffOn_fst (fun _ h => h)
    have hs : ContDiffOn ℝ ∞ (fun w : E k q × ℝ => polarShift w.1 w.2) U :=
      (smooth_recover k q).comp (H.fst.prodMk (contDiffOn_snd.prodMk H.snd.snd)) (fun _ h => h)
    apply (hs.contDiffAt (ho.mem_nhds hr)).congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hr] with w hw
    exact ite_eq_left hw
  · obtain ⟨up,h⟩ := hm
    apply (move_smooth.contDiffAt (move_open.mem_nhds
      (show p ∈ moveDomain up k q from h))).congr_of_eventuallyEq
    filter_upwards [(move_open (up := up)).eventually_mem h] with w hw
    exact shift_regular hw.1 hw.2

theorem Can.chain {p x y z : ℝ} (h : Can p x y) (g : Can p x z) : Can p y z := by
  rcases h with hp|⟨u,hx,hy⟩
  · exact .inl hp
  rcases g with hp|⟨v,hv,hz⟩
  · exact .inl hp
  have e := (sign_eq hx).symm.trans (sign_eq hv)
  subst v
  exact .inr ⟨u,hy,hz⟩

theorem pieces (x : C.W.X) : x ∈ range G.inside ∨ x ∈ range G.outside := by
  obtain ⟨z|p,e⟩ := G.quotient.surjective x
  · exact .inl ⟨z,e⟩
  · exact .inr ⟨p,e⟩

/-- Extend the invariant constantly over the exterior cylinder.
Only compositions flat near b will be used as smooth functions. -/
def invariant (x : C.W.X) : ℝ := by
  classical
  exact if hx : x ∈ range G.inside then r hx.choose.val else b

theorem inv_in (z : block k q b) : invariant G (G.inside z) = r z.val := by
  unfold invariant
  have h : G.inside z ∈ range G.inside := mem_range_self _
  rw [dite_eq_left h,G.innerEmb.injective h.choose_spec]

theorem inv_out (p : complement a × Time) : invariant G (G.outside p) = b := by
  unfold invariant
  split
  next h =>
    obtain ⟨u,e,_⟩ := (G.meet _ p).mp h.choose_spec
    rw [e]
    exact congrArg (fun z => z.2.2) (coords_recover u p.2.val b (G.small.1.trans G.small.2))
  rfl

theorem inv_cont : Continuous (invariant G) := by
  apply G.quotient.continuous_iff.mpr
  have h : invariant G ∘ Sum.elim G.inside G.outside =
      Sum.elim (fun z : block k q b => r z.val) (fun _ => b) := by
    funext p
    cases p with
    | inl z => exact inv_in G z
    | inr p => exact inv_out G p
  rw [h]
  exact Continuous.sumElim (by unfold r; fun_prop) continuous_const

theorem inv_bounds (x : C.W.X) : invariant G x ∈ Icc 0 b := by
  rcases pieces G x with ⟨z,rfl⟩|⟨p,rfl⟩
  · rw [inv_in]; exact ⟨r_nonneg _,z.property.2⟩
  rw [inv_out]; exact ⟨(G.small.1.trans G.small.2).le,le_rfl⟩

def moved (z : block k q b) (l : Time) (h : Can (r z.val) (f z.val) l.val) : block k q b :=
  ⟨shiftTo z.val l.val,by
    obtain ⟨hf,hr,_⟩ := shift_eq h
    exact ⟨by rw [hf];exact l.property,by rw [hr];exact z.property.2⟩⟩

def travel (x : C.W.X) (l : Time) : C.W.X := by
  classical
  exact if h : x ∈ range G.outside then G.outside (h.choose.1,l)
    else if h : ∃ z, G.inside z = x ∧ Can (r z.val) (f z.val) l.val then
      G.inside (moved h.choose l h.choose_spec.2)
    else x

theorem travel_out (p : complement a × Time) (l : Time) :
    travel G (G.outside p) l = G.outside (p.1,l) := by
  have h : G.outside p ∈ range G.outside := mem_range_self _
  rw [travel,dite_eq_left h,G.outerEmb.injective h.choose_spec]

theorem travel_in (z : block k q b) (l : Time) (h : Can (r z.val) (f z.val) l.val) :
    travel G (G.inside z) l = G.inside (moved z l h) := by
  unfold travel
  split
  next ho =>
    obtain ⟨u,e,hu⟩ := (G.meet z _).mp ho.choose_spec.symm
    symm
    apply (G.meet _ _).mpr
    refine ⟨u,?_,hu⟩
    change shiftTo z.val l.val = _
    rw [e,shift_side u (G.small.1.trans G.small.2)]
  next =>
    have H : ∃ w, G.inside w = G.inside z ∧ Can (r w.val) (f w.val) l.val := ⟨z,rfl,h⟩
    rw [dite_eq_left H]
    exact congrArg G.inside (Subtype.ext (congrArg (fun v : block k q b =>
      shiftTo v.val l.val) (G.innerEmb.injective H.choose_spec.1)))

theorem travel_seam (p : Side k q G.width) (l : Time) :
    travel G (G.seam p) l = G.seam (p.1,l,p.2.2) := by
  rcases le_total 0 p.2.2.val with hp|hp
  · rw [G.plus p hp,travel_out,G.plus (p.1,l,p.2.2) hp]
  obtain ⟨z,hz,ez⟩ := G.minus p hp
  obtain ⟨w,hw,ew⟩ := G.minus (p.1,l,p.2.2) hp
  have h : 0 < b+p.2.2.val := by linarith [p.2.2.property.1,G.small.2]
  have hr : 0 < r z.val := by
    rw [ez]
    exact h.trans_eq (congrArg (fun z => z.2.2) (coords_recover p.1 p.2.1.val _ h)).symm
  rw [← hz,← hw,travel_in _ _ _ (.inl hr)]
  apply congrArg G.inside
  apply Subtype.ext
  change shiftTo z.val l.val = w.val
  rw [ez,ew,shift_side _ h]

theorem travel_laws (x : C.W.X) (l : Time)
    (h : Can (invariant G x) (G.height x) l.val) :
    G.height (travel G x l) = l.val ∧ invariant G (travel G x l) = invariant G x ∧
    (∀ m : Time, Can (invariant G x) (G.height x) m.val → travel G (travel G x l) m = travel G x m) ∧
    (∀ m : Time, G.height x = m.val → travel G x m = x) := by
  rcases pieces G x with ⟨z,rfl⟩|⟨p,rfl⟩
  · rw [inv_in,G.onBlock] at h
    obtain ⟨hf,hr,ht⟩ := shift_eq h
    rw [travel_in G z l h,G.onBlock,inv_in,inv_in,G.onBlock]
    refine ⟨hf,hr,?_,?_⟩
    · intro m hm
      have hm' : Can (r (moved z l h).val) (f (moved z l h).val) m.val := by
        change Can (r (shiftTo z.val l.val)) (f (shiftTo z.val l.val)) m.val
        rw [hr,hf]
        exact h.chain hm
      rw [travel_in _ _ _ hm',travel_in _ _ _ hm]
      exact congrArg G.inside (Subtype.ext (ht m.val))
    · intro m e
      have hm : Can (r z.val) (f z.val) m.val := by
        rw [← e]
        exact h.imp_right fun ⟨u,hx,_⟩ => ⟨u,hx,hx⟩
      rw [travel_in _ _ _ hm]
      apply congrArg G.inside
      apply Subtype.ext
      change shiftTo z.val m.val = _
      rw [← e,shift_self h]
  · simp only [travel_out,G.onCylinder,inv_out]
    exact ⟨trivial,trivial,fun _ _ => trivial,fun m e => congrArg G.outside (Prod.ext rfl (Subtype.ext e.symm))⟩

variable {y : s → C.W.X} {l : s → Time}

private theorem lift_near {Z : Type*} (i : Z → C.W.X)
    (h : ∀ᶠ u in 𝓝 t, y u ∈ range i) : ∃ p : s → Z, i ∘ p =ᶠ[𝓝 t] y := by
  classical
  let p u := if e : y u ∈ range i then e.choose else h.self_of_nhds.choose
  refine ⟨p,?_⟩
  filter_upwards [h] with u hu
  simp only [Function.comp_apply,p,dite_eq_left hu]
  exact hu.choose_spec

theorem seam_of_both (z : block k q b) (p : complement a × Time)
    (h : G.inside z = G.outside p) : G.inside z ∈ range G.seam := by
  obtain ⟨v,hv,_⟩ := (G.meet z p).mp h
  let w : Side k q G.width := (v,p.2,⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩)
  obtain ⟨x,hx,ex⟩ := G.minus w le_rfl
  exact ⟨w,hx.symm.trans (congrArg G.inside (Subtype.ext (by rw [ex,hv];simp [w])))⟩

theorem chart_cases (hy : charts C.W.smooth s y t) :
    (∃ p, G.seam ∘ p =ᶠ[𝓝 t] y) ∨ (∃ p, G.inside ∘ p =ᶠ[𝓝 t] y) ∨
      (∃ p, G.outside ∘ p =ᶠ[𝓝 t] y) := by
  have := C.W.smooth.topologicalManifold.hausdorff
  have := isCompact_iff_compactSpace.mp (compactBlock k q b)
  by_cases hs : y t ∈ range G.seam
  · exact .inl (lift_near _ (hy.1.eventually (G.smooth.1.isOpen_range.eventually_mem hs)))
  right
  by_cases ho : y t ∈ range G.outside
  · have hi : y t ∉ range G.inside := by
      obtain ⟨p,hp⟩ := ho
      rintro ⟨z,hz⟩
      exact hs (hz ▸ seam_of_both G z p (hz.trans hp.symm))
    right
    apply lift_near
    filter_upwards [hy.1.eventually ((isCompact_range G.innerEmb.continuous).isClosed.isOpen_compl.eventually_mem hi)] with u hu
    exact (pieces G _).resolve_left hu
  left
  apply lift_near
  filter_upwards [hy.1.eventually ((isCompact_range G.outerEmb.continuous).isClosed.isOpen_compl.eventually_mem ho)] with u hu
  exact (pieces G _).resolve_right hu

theorem travel_plot (hy : charts C.W.smooth s y t)
    (hl : Germ (fun u => (l u).val) t)
    (hc : Can (invariant G (y t)) (G.height (y t)) (l t).val) :
    charts C.W.smooth s (fun u => travel G (y u) (l u)) t := by
  rcases chart_cases G hy with ⟨p,ep⟩|⟨p,ep⟩|⟨p,ep⟩
  · have hp : Germ (fun u => (dirs (p u).1,(p u).2.1.val,(p u).2.2.val)) t :=
      (G.smooth.2 _ n s p t rfl).mpr ((DGlue.chartsCongr _ ep).mpr hy)
    let w : s → Side k q G.width := fun u => ((p u).1,l u,(p u).2.2)
    have ew : G.seam ∘ w =ᶠ[𝓝 t] fun u => travel G (y u) (l u) := by
      filter_upwards [ep] with u hu
      exact (travel_seam G (p u) _).symm.trans (congrArg (fun z => travel G z (l u)) hu)
    apply (DGlue.chartsCongr _ ew).mp
    apply (G.smooth.2 _ n s w t rfl).mp
    exact (hp.pair hl).map (G := fun z => (z.1.1,z.2,z.1.2.2)) (by fun_prop)
  · have hp : Germ (fun u => (p u).val) t :=
      (G.innerSmooth _ n s p t rfl).mpr ((DGlue.chartsCongr _ ep).mpr hy)
    rw [← ep.eq_of_nhds,Function.comp_apply,inv_in,G.onBlock] at hc
    have H := hp.pair hl
    have hm : ((p t).val,(l t).val) ∈ domain k q := hc
    have hs := H.comp domain_open hm shift_smooth
    have ev : ∀ᶠ u in 𝓝 t, ((p u).val,(l u).val) ∈ domain k q :=
      H.cont.eventually (domain_open.eventually_mem hm)
    obtain ⟨w,hw,ew⟩ := germ_subtype (V := block k q b) hs
      (ev.mono fun u hu => (moved (p u) (l u) hu).property)
    refine (DGlue.chartsCongr _ (f := G.inside ∘ w) ?_).mp ((G.innerSmooth _ n s w t rfl).mp hw)
    filter_upwards [ev,ep,ew] with u hu eu he
    rw [← eu,Function.comp_apply,Function.comp_apply,travel_in G _ _ hu]
    exact congrArg G.inside (Subtype.ext he)
  · have hp := (G.outerSmooth _ n s p t rfl).mpr ((DGlue.chartsCongr _ ep).mpr hy)
    let w : s → complement a × Time := fun u => ((p u).1,l u)
    refine (DGlue.chartsCongr _ (f := G.outside ∘ w) ?_).mp ((G.outerSmooth _ n s w t rfl).mp ⟨hp.1,hl⟩)
    filter_upwards [ep] with u hu
    exact (travel_out G (p u) _).symm.trans (congrArg (fun z => travel G z (l u)) hu)


/-- Height of the lower boundary of the shell as a function of p. -/
structure Profile (b : ℝ) where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  flat : ∀ᶠ p in 𝓝 b, val p = -1
  bounds : ∀ p, 0 ≤ p → val p ∈ Ico (-1:ℝ) 1
  axis : 0 < val 0

variable (P : Profile b)

def base (x : C.W.X) : ℝ := P.val (invariant G x)
def region : Set C.W.X := {x | base G P x ≤ G.height x}

theorem base_cont : Continuous (base G P) :=
  P.smooth.continuous.comp (inv_cont G)

theorem height_cont : Continuous G.height :=
  continuous_iff_continuousAt.mpr fun x => continuousAt_pi.mp (G.morse.1 x).1 0

theorem base_bounds (x : C.W.X) : base G P x ∈ Ico (-1:ℝ) 1 :=
  P.bounds _ (inv_bounds G x).1

theorem region_compact : IsCompact (region G P) := by
  have := C.compact
  exact (isClosed_le (base_cont G P) (height_cont G)).isCompact

theorem base_plot (hy : charts C.W.smooth s y t) : Germ (base G P ∘ y) t := by
  by_cases h : y t ∈ range G.outside
  · obtain ⟨z,e⟩ := h
    have hi : invariant G (y t) = b := by rw [← e,inv_out]
    have hf : ∀ᶠ p in 𝓝 (invariant G (y t)), P.val p = -1 := hi.symm ▸ P.flat
    exact (germ_const (-1:ℝ)).congr
      ((((inv_cont G).continuousAt.comp hy.1).eventually hf).mono fun _ hu => hu.symm)
  have := C.W.smooth.topologicalManifold.hausdorff
  have he : ∀ᶠ u in 𝓝 t, y u ∈ range G.inside := by
    filter_upwards [hy.1.eventually ((isCompact_range G.outerEmb.continuous).isClosed.isOpen_compl.eventually_mem h)] with u hu
    exact (pieces G _).resolve_right hu
  obtain ⟨p,ep⟩ := lift_near _ he
  have hp : Germ (fun u => (p u).val) t :=
    (G.innerSmooth _ n s p t rfl).mpr ((DGlue.chartsCongr _ ep).mpr hy)
  have hr : ContDiff ℝ ∞ (@r k q) :=
    (contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ)
  apply ((hp.map hr).map P.smooth).congr
  filter_upwards [ep] with u hu
  change P.val (r (p u).val) = P.val (invariant G (y u))
  rw [← hu,Function.comp_apply,inv_in]

theorem height_plot (hy : charts C.W.smooth s y t) : Germ (G.height ∘ y) t := by
  obtain ⟨c,hc,hx⟩ := C.W.smooth.smoothStructure.property.1.1 (y t)
  obtain ⟨U,o,hu,g,hg,e⟩ := (G.morse.1 _).2 c hc hx
  have h : Germ (fun u => (c (y u)).val) t := hy.2 c hc hx
  apply (h.comp o hu (contDiffOn_pi.mp hg 0)).congr
  exact (hy.1.eventually e).mono fun _ h => congrFun h 0

theorem can_travel {x : C.W.X} (hx : x ∈ region G P) {w : ℝ} (hw : base G P x ≤ w) :
    Can (invariant G x) (G.height x) w := by
  rcases (inv_bounds G x).1.eq_or_lt with e|h
  · have h0 : 0 < base G P x := by rw [base,← e];exact P.axis
    exact .inr ⟨true,h0.trans_le hx,h0.trans_le hw⟩
  exact .inl h

def line (c p : ℝ) := (radius (-1) c)^2 - p / (radius (-1) c)^2

theorem line_test {c : ℝ} (hc : 0 < c) (z : E k q) :
    line c (r z) ≤ f z ↔ (radius (-1) c)^2 ≤ ‖z.2‖^2 := by
  have ht := sq_pos_of_pos (radius_pos (-1) hc)
  rw [line,sub_le_comm,le_div_iff₀ ht,f,r]
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg ‖z.1‖) ht
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

theorem line_test_rev {c : ℝ} (hc : 0 < c) (z : E k q) :
    f z ≤ line c (r z) ↔ ‖z.2‖^2 ≤ (radius (-1) c)^2 := by
  have ht := sq_pos_of_pos (radius_pos (-1) hc)
  rw [line,le_sub_comm,div_le_iff₀ ht,f,r]
  have hp := add_pos_of_nonneg_of_pos (sq_nonneg ‖z.1‖) ht
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

theorem rounded_profile {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hcb : c < b)
    {η : ℝ} (hη : 0 < η) :
    ∃ (P : Profile b) (e : ℝ), 0 < e ∧ e < η ∧
      ∀ p, max (-1) (line c p) ≤ P.val p ∧ P.val p ≤ max (-1) (line c p) + e/2 ∧
        (e ≤ |(-1) - line c p| → P.val p = max (-1) (line c p)) := by
  have ht := sq_pos_of_pos (radius_pos (-1) hc)
  have h := radius_equation hc
  have hu : radius (-1) c ^ 2 < 1 := by nlinarith [sq_nonneg (radius (-1) c ^ 2)]
  have hb : line c b < -1 := by
    rw [line,sub_lt_comm,lt_div_iff₀ ht]
    linarith
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hη (lt_min (sub_pos.mpr hu) (sub_pos.mpr hb)))
  obtain ⟨heη,he1,he2⟩ := (show e < η ∧ e < 1 - radius (-1) c ^ 2 ∧ e < -1 - line c b by
    simpa only [lt_min_iff] using he')
  obtain ⟨φ,_,_,_,sm,H⟩ := DRound.exists_rounding e he
  have hs : ContDiff ℝ ∞ (line c) := contDiff_const.sub (contDiff_id.div_const _)
  refine ⟨⟨fun p => DRound.smoothMax φ (-1) (line c p),
    sm.comp (contDiff_const.prodMk hs),?_,?_,?_⟩,e,he,heη,fun p =>
      ⟨(H _ _).1,(H _ _).2.1,(H _ _).2.2.1⟩⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_const.sub hs.continuous)).eventually_mem he2] with p hp
    change e < -1 - line c p at hp
    rw [(H _ _).2.2.1 (hp.le.trans (le_abs_self _)),max_eq_left (by linarith)]
  · intro p hp
    refine ⟨(le_max_left _ _).trans (H _ _).1,(H _ _).2.1.trans_lt ?_⟩
    have le : max (-1) (line c p) ≤ radius (-1) c ^ 2 :=
      max_le (by linarith) (sub_le_self _ (div_nonneg hp ht.le))
    linarith
  · apply lt_of_lt_of_le _ ((le_max_right _ _).trans (H _ _).1)
    simpa [line] using ht


theorem upper_cont {x : C.W.X} (hx : x ∈ region G P) :
    ContinuousAt (fun w => travel G w finish) x := by
  obtain ⟨c,hc,h⟩ := C.W.smooth.smoothStructure.property.1.1 x
  have ht := c.map_source h
  have hy : charts C.W.smooth _ c.symm (c x) := by
    apply (DGlue.testChart C.W.smooth hc _ _ _ (c.map_target ht)).mpr
    exact ⟨c.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      (c.open_target.eventually_mem ht).mono fun _ hu => congrArg Subtype.val (c.right_inv hu).symm⟩
  have H : Can (invariant G (c.symm (c x))) (G.height (c.symm (c x))) finish.val := by
    rw [c.left_inv h]
    exact can_travel G P hx (base_bounds G P x).2.le
  have hct := (travel_plot G (l := fun _ => finish) hy (germ_const _) H).1.comp (c.continuousAt h)
  apply hct.congr
  filter_upwards [c.open_source.eventually_mem h] with w hw
  exact congrArg (fun u => travel G u finish) (c.left_inv hw)

theorem top_height (x : M.X) : G.height (C.outgoing.map x) = 1 := by
  rw [← G.ends.right.base x,G.outgoing]; simp

theorem top_mem (x : M.X) : C.outgoing.map x ∈ region G P := by
  change base G P _ ≤ _
  rw [top_height]
  exact (base_bounds _ _ _).2.le

include G in theorem top_emb : IsEmbedding C.outgoing.map := by
  let J := G.ends.right
  let z : Ico (0:ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  have eq : C.outgoing.map = J.j ∘ fun x => (x,z) := funext fun x => (J.base x).symm
  rw [eq]
  exact J.product.1.isEmbedding.comp
    (isEmbedding_prodMkLeft z)

def read (x : C.W.X) := (G.height x - base G P x) / (1 - base G P x)
def write (x : C.W.X) (v : ℝ) := base G P x + v * (1 - base G P x)

theorem read_mem {x : C.W.X} (hx : x ∈ region G P) : read G P x ∈ unitInterval := by
  have h := sub_pos.mpr (base_bounds G P x).2
  exact ⟨div_nonneg (sub_nonneg.mpr hx) h.le,(div_le_iff₀ h).mpr (by
    rw [one_mul]; linarith [(quadratic_bounds G x).2])⟩

theorem read_cont : Continuous (read G P) :=
  ((height_cont G).sub (base_cont G P)).div (continuous_const.sub (base_cont G P))
    (fun x => (sub_pos.mpr (base_bounds G P x).2).ne')

theorem read_plot (hy : charts C.W.smooth s y t) : Germ (read G P ∘ y) t := by
  let U := {p : ℝ × ℝ | p.2 < 1}
  have ho : IsOpen U := isOpen_lt continuous_snd continuous_const
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1-p.2)/(1-p.2)) U :=
    (contDiffOn_fst.sub contDiffOn_snd).div (contDiffOn_const.sub contDiffOn_snd)
      (fun _ h => (sub_pos.mpr h).ne')
  exact ((height_plot G hy).pair (base_plot G P hy)).comp ho (base_bounds G P _).2 hf

def clock (x : C.W.X) (v : unitInterval) : Time :=
  let h := base_bounds G P x
  ⟨write G P x v.val,by
    have hv := mul_nonneg v.property.1 (sub_nonneg.mpr h.2.le)
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr h.2.le) v.property.2
    unfold write
    exact ⟨h.1.trans (le_add_of_nonneg_right hv),by linarith⟩⟩

theorem clock_ge (x : C.W.X) (v : unitInterval) : base G P x ≤ (clock G P x v).val :=
  le_add_of_nonneg_right (mul_nonneg v.property.1 (sub_nonneg.mpr (base_bounds G P x).2.le))

def param (p : M.X × unitInterval) :=
  travel G (C.outgoing.map p.1) (clock G P (C.outgoing.map p.1) p.2)

theorem param_spec (p : M.X × unitInterval) :
    G.height (param G P p) = write G P (C.outgoing.map p.1) p.2.val ∧
    base G P (param G P p) = base G P (C.outgoing.map p.1) ∧
    travel G (param G P p) finish = C.outgoing.map p.1 := by
  obtain ⟨h1,h2,h3,h4⟩ := travel_laws G _ _
    (can_travel G P (top_mem G P p.1) (clock_ge G P _ p.2))
  have h := can_travel G P (top_mem G P p.1) (base_bounds G P _).2.le
  exact ⟨h1,congrArg P.val h2,(h3 finish h).trans (h4 finish (top_height G _))⟩

theorem param_read (p : M.X × unitInterval) : read G P (param G P p) = p.2.val := by
  obtain ⟨h1,h2,_⟩ := param_spec G P p
  rw [read,h1,h2,write,add_sub_cancel_left,mul_div_cancel_right₀ _
    (sub_pos.mpr (base_bounds G P _).2).ne']

theorem param_mem (p : M.X × unitInterval) : param G P p ∈ region G P := by
  obtain ⟨h1,h2,_⟩ := param_spec G P p
  change base G P _ ≤ _
  rw [h1,h2]
  exact clock_ge _ _ _ _

theorem param_cover : range (param G P) = region G P := by
  refine Set.Subset.antisymm (range_subset_iff.mpr (param_mem G P)) ?_
  intro x hx
  have hc := can_travel G P hx (base_bounds G P x).2.le
  obtain ⟨hf,hi,ht,hs⟩ := travel_laws G x finish hc
  have he : travel G x finish ∈ range C.outgoing.map := by
    rw [← quadratic_high G];exact hf
  obtain ⟨u,hu⟩ := he
  let v : unitInterval := ⟨_,read_mem G P hx⟩
  refine ⟨(u,v),?_⟩
  have eq : (clock G P (travel G x finish) v).val = G.height x := by
    have hb : base G P (travel G x finish) = base G P x := congrArg P.val hi
    change write _ _ _ (read G P x) = _
    rw [write,hb,read,div_mul_cancel₀ _ (sub_pos.mpr (base_bounds G P x).2).ne',add_sub_cancel]
  change travel G (C.outgoing.map u) (clock G P (C.outgoing.map u) v) = _
  rw [hu,ht _ (can_travel G P hx (eq.symm ▸ (show base G P x ≤ G.height x from hx)))]
  exact hs _ eq.symm


theorem param_embedding : IsEmbedding (param G P) := by
  let J : region G P → C.W.X × ℝ := fun x => (travel G x.val finish, read G P x.val)
  let K : M.X × unitInterval → region G P := fun p => ⟨_,param_mem G P p⟩
  have eq : J ∘ K = Prod.map C.outgoing.map (Subtype.val : unitInterval → ℝ) :=
    funext fun p => Prod.ext (param_spec G P p).2.2 (param_read G P p)
  have emb : IsEmbedding (J ∘ K) := eq ▸ (top_emb G).prodMap IsEmbedding.subtypeVal
  have sur : Function.Surjective K := by
    intro x
    obtain ⟨p,hp⟩ := (show x.val ∈ range (param G P) by rw [param_cover];exact x.property)
    exact ⟨p,Subtype.ext hp⟩
  have inj : Function.Injective J := by
    intro x y h
    obtain ⟨p,rfl⟩ := sur x
    obtain ⟨q,rfl⟩ := sur y
    exact congrArg K (emb.injective h)
  have hJ : Continuous J := by
    apply Continuous.prodMk _ ((read_cont G P).comp continuous_subtype_val)
    exact continuous_iff_continuousAt.mpr fun x =>
      (upper_cont G P x.property).comp continuousAt_subtype_val
  have := isCompact_iff_compactSpace.mp (region_compact G P)
  have := C.W.smooth.topologicalManifold.hausdorff
  have e := (hJ.isClosedEmbedding inj).toIsEmbedding
  have hk := e.continuous_iff.mpr emb.continuous
  have := M.closed.1
  exact IsEmbedding.subtypeVal.comp (hk.isClosedEmbedding
    (fun _ _ h => emb.injective (congrArg J h))).toIsEmbedding

theorem param_matches (p : M.X × unitInterval) :
    matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts C.W.smooth)
      (param G P) p := by
  intro n s g t _
  let u := C.outgoing.map ∘ Prod.fst ∘ g
  have hu : charts M.smooth s (Prod.fst ∘ g) t ↔ charts C.W.smooth s u t :=
    collar_plot G.ends.right _
  constructor
  · rintro ⟨hx,ht⟩
    have hy := hu.mp hx
    have hv : Germ (fun x => (g x).2.val) t := ht
    have hw : Germ (fun x => (clock G P (u x) (g x).2).val) t :=
      ((base_plot G P hy).pair hv).map (G := fun z => z.1 + z.2 * (1 - z.1)) (by fun_prop)
    exact travel_plot G (l := fun x => clock G P (u x) (g x).2) hy hw
      (can_travel G P (top_mem G P _) (clock_ge G P _ _))
  · intro hy
    have hc := can_travel G P (param_mem G P (g t)) (base_bounds G P _).2.le
    have h := travel_plot G (l := fun _ => finish) hy (germ_const _) hc
    refine ⟨hu.mpr ((DGlue.chartsCongr _ ?_).mp h),?_⟩
    · exact Eventually.of_forall fun x => (param_spec G P (g x)).2.2
    · have hr : Germ (fun x => (g x).2.val) t :=
        (read_plot G P hy).congr (Eventually.of_forall fun x => param_read G P (g x))
      exact hr

theorem param_top (x : M.X) : param G P (x,1) = C.outgoing.map x := by
  have H := travel_laws G _ finish (can_travel G P (top_mem G P x) (base_bounds G P _).2.le)
  apply H.2.2.2 (clock G P (C.outgoing.map x) 1)
  rw [top_height]
  change (1:ℝ) = write G P _ 1
  simp [write]

theorem param_bottom : range (fun x => param G P (x,0)) =
    {x | G.height x = base G P x} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨h1,h2,_⟩ := param_spec G P (u,0)
    change G.height _ = base G P _
    rw [h1,h2];simp [write]
  · intro h
    change G.height x = base G P x at h
    have hx : x ∈ region G P := h.ge
    rw [← param_cover] at hx
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    have hv : v = 0 := Subtype.ext (by
      change v.val = 0
      rw [← show read G P (param G P (u,v)) = v.val from param_read G P _,read,h]
      simp)
    exact ⟨u,by rw [hv]⟩


variable {c : ℝ}

theorem small_iff (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) (z : block k q b) :
    z ∈ range (smallBlock hc hc1 hcb) ↔ ‖z.val.2‖ ≤ radius (-1) c := by
  have hδ := radius_pos (-1) hc
  constructor
  · rintro ⟨p,rfl⟩
    change ‖radius (-1) c • p.2.val‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le p.2.property
  · intro h
    have hx : ‖(unfoot c z.val).1‖ ≤ 1 := by
      have hl : -1 ≤ ‖z.val.2‖^2 - ‖z.val.1‖^2 := z.property.1.1
      have ht : 0 < Real.sqrt (1 + ‖z.val.2‖^2) := by positivity
      change ‖(Real.sqrt (1 + ‖z.val.2‖^2))⁻¹ • z.val.1‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hy : ‖(unfoot c z.val).2‖ ≤ 1 := by
      change ‖(radius (-1) c)⁻¹ • z.val.2‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ,mul_one]
      exact h
    exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Subtype.ext (foot_unfoot hc z.val)⟩

theorem block_test (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) (x : C.W.X) :
    x ∈ range (G.inside ∘ smallBlock hc hc1 hcb) ↔ G.height x ≤ line c (invariant G x) := by
  have hδ := radius_pos (-1) hc
  rcases pieces G x with ⟨z,rfl⟩|⟨p,rfl⟩
  · rw [inv_in,G.onBlock,line_test_rev hc,sq_le_sq₀ (norm_nonneg _) hδ.le]
    rw [← small_iff hc hc1 hcb]
    exact ⟨fun ⟨w,e⟩ => ⟨w,G.innerEmb.injective e⟩,
      fun ⟨w,e⟩ => ⟨w,congrArg G.inside e⟩⟩
  · rw [inv_out]
    have hb : line c b < -1 := by
      rw [line,sub_lt_comm,lt_div_iff₀ (sq_pos_of_pos hδ)]
      linarith [radius_equation hc]
    apply iff_of_false _ (not_le.mpr (hb.trans_le (quadratic_bounds G _).1))
    rintro ⟨w,hw⟩
    have e := congrArg (invariant G) hw
    rw [Function.comp_apply,inv_in,inv_out] at e
    exact ((small_bounds hc hc1 w).2.2.1.trans_lt hcb).ne e

theorem free_test (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) (p : Handle k q) :
    let x := G.inside (smallBlock hc hc1 hcb p)
    p ∈ freeFace k q ↔ G.height x = line c (invariant G x) := by
  have hδ := radius_pos (-1) hc
  have h := (block_test G hc hc1 hcb _).mp (mem_range_self p)
  rw [Function.comp_apply] at h
  dsimp only
  rw [le_antisymm_iff,and_iff_right h,G.onBlock,inv_in,line_test hc,
    sq_le_sq₀ hδ.le (norm_nonneg _)]
  change ‖p.2.val‖ = 1 ↔ _ ≤ ‖radius (-1) c • p.2.val‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ,le_mul_iff_one_le_right hδ]
  exact ⟨fun e => e.ge,fun e => le_antisymm p.2.property e⟩

/-- Before smoothing, the union of the incoming face and the smaller
handle is exactly the region below the maximum of two height graphs. -/
theorem sharp_graph (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    range C.incoming.map ∪ range (G.inside ∘ smallBlock hc hc1 hcb) =
      {x | G.height x ≤ max (-1) (line c (invariant G x))} := by
  rw [← quadratic_low G]
  ext x
  have low : G.height x = -1 ↔ G.height x ≤ -1 :=
    ⟨Eq.le,fun e => le_antisymm e (quadratic_bounds G x).1⟩
  change (G.height x = -1 ∨ _) ↔ G.height x ≤ _
  rw [low,le_max_iff,block_test G hc hc1 hcb]

def lower : Set C.W.X := {x | G.height x ≤ base G P x}

theorem lower_compact : IsCompact (lower G P) := by
  have := C.compact
  exact (isClosed_le (height_cont G) (base_cont G P)).isCompact

theorem lower_meet (p : M.X × unitInterval) :
    param G P p ∈ lower G P ↔ p.2 = 0 := by
  obtain ⟨h1,h2,_⟩ := param_spec G P p
  change G.height _ ≤ _ ↔ _
  rw [h1,h2,write,add_le_iff_nonpos_right]
  have h := sub_pos.mpr (base_bounds G P (C.outgoing.map p.1)).2
  constructor
  · intro he
    exact Subtype.ext (le_antisymm (le_of_not_gt fun hp => (mul_pos hp h).not_ge he) p.2.property.1)
  · intro he
    rw [he];simp

theorem lower_cover : lower G P ∪ range (param G P) = univ := by
  rw [param_cover]
  exact eq_univ_of_forall fun x => le_total (G.height x) (base G P x)

theorem rounded_shell (hc : 0 < c) (hc1 : c < 1) (hcb : c < b)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Q : Profile b), let A := range C.incoming.map ∪ range (G.inside ∘ smallBlock hc hc1 hcb)
                      A ⊆ lower G Q ∧ lower G Q \ A ⊆
                        {x | |(-1) - line c (invariant G x)| < η ∧ G.height x < -1 + 2*η} ∧
                      IsEmbedding (param G Q) ∧
                      (∀ p, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
                        (charts C.W.smooth) (param G Q) p) ∧
                      (∀ p, param G Q p ∈ lower G Q ↔ p.2 = 0) ∧
                      (∀ x, param G Q (x,1) = C.outgoing.map x) ∧
                      lower G Q ∪ range (param G Q) = univ := by
  obtain ⟨Q,e,he,heη,hQ⟩ := rounded_profile hc hc1 hcb hη
  refine ⟨Q,?_⟩
  dsimp only
  rw [sharp_graph G hc hc1 hcb]
  refine ⟨fun x hx => le_trans hx (hQ _).1,?_,param_embedding G Q,param_matches G Q,
    lower_meet G Q,param_top G Q,lower_cover G Q⟩
  rintro x ⟨hx,hn⟩
  change G.height x ≤ Q.val (invariant G x) at hx
  change ¬ G.height x ≤ max (-1) (line c (invariant G x)) at hn
  obtain ⟨_,hu,ht⟩ := hQ (invariant G x)
  have hs := lt_of_not_ge fun h => hn (hx.trans_eq (ht h))
  refine ⟨hs.trans heη,?_⟩
  have hl := (abs_lt.mp hs).1
  rcases max_choice (-1) (line c (invariant G x)) with h|h <;> rw [h] at hu <;> linarith

end Shell

open SmoothManifolds
open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

variable {W : Body.{u} (d+1)}

theorem faceCollar (F : Face W L) : Nonempty (Collar L.smooth W F.map) := by
  obtain ⟨V⟩ := DCollar.allDimensions W
  obtain ⟨U,_⟩ := DCollar.restrict (convertCollar V F.induced) L.toBody F.incl
    F.embedding F.components.isOpen
  exact ⟨U⟩

theorem signedJoin (cw : CompactSpace W.X) (F : Face W L) (D : Collared C)
    (U : Collar L.smooth W F.map) :
    ∃ (Y : Body.{u} (d+1)) (i : W.X → Y.X) (j : C.W.X → Y.X),
      CompactSpace Y.X ∧
      Surgery.Remark.Preserves (charts W.smooth) (charts Y.smooth) i ∧
      Surgery.Remark.Preserves (charts C.W.smooth) (charts Y.smooth) j ∧
      Joined (Y := Y) F D i j := by
  let I : GlueData.Input d := ⟨W,C.W,cw,C.compact,L,L,F,C.incoming,U,D.left,id,
    Surgery.CollarLift.identity L.toBody⟩
  obtain ⟨Q⟩ := DGlue.topology I
  obtain ⟨S,_,he,hl,hr,hs⟩ := DGlue.gluedAtlas Q
  let Y : Body (d+1) := ⟨Q.Y,.halfSpace,S⟩
  refine ⟨Y,Q.i,Q.j,Q.compact,hl,hr,Q.left,Q.right,?_,Q.meet,fun x _ => hl x,fun y _ => hr y,?_,U,?_⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x|x,hx⟩ := Q.quotient.surjective y
    · exact Or.inl ⟨x,hx⟩
    · exact Or.inr ⟨x,hx⟩
  · have eq : range C.outgoing.map = boundary C.W.smooth \ range C.incoming.map := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        refine ⟨(C.outgoing.incl z).property,?_⟩
        rintro ⟨x,e⟩
        exact disjoint_left.mp C.separate (mem_range_self x) ⟨z,Subtype.ext e.symm⟩
      · rintro ⟨hy,h⟩
        have hm : (⟨y,hy⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
          C.cover.symm ▸ mem_univ _
        rcases hm with ⟨x,e⟩ | ⟨z,e⟩
        · exact (h ⟨x,congrArg Subtype.val e⟩).elim
        · exact ⟨z,congrArg Subtype.val e⟩
    rw [eq]
    exact he
  · obtain ⟨r,h,h'⟩ := exists_between (lt_min U.pos D.left.pos)
    obtain ⟨l,w⟩ := lt_min_iff.mp h'
    have sub : Ioo (-r) r ⊆ Ioo (-U.width) D.left.width :=
      Ioo_subset_Ioo (neg_le_neg l.le) w.le
    let g : L.X × Ioo (-r) r → GlueData.Strip I := Prod.map id (Set.inclusion sub)
    refine ⟨r,h,h',Q.seam ∘ g,⟨hs.1.comp (IsOpenEmbedding.id.prodMap
      (IsOpenEmbedding.inclusion sub (isOpen_Ioo.preimage continuous_subtype_val))),?_⟩,
      fun p hp => Q.minus (g p) hp,fun p hp => Q.plus (g p) hp⟩
    intro z n s f x _
    exact hs.2 _ n s (g ∘ f) x rfl

open Surgery.CollarLift in
theorem alignFoot (cw : CompactSpace W.X) (F : Face W L) (U : Collar L.smooth W F.map)
    {A : unitInterval → Framing L k q} (hA : AttachTransport.Isotopy A) :
    ∃ E : W.X ≃ₜ W.X, Surgery.Remark.Preserves (charts W.smooth) (charts W.smooth) E ∧
      (∀ p, E (F.map ((A 0).a p)) = F.map ((A 1).a p)) ∧
      (∀ x, E x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth) ∧
      EqOn E id (boundary W.smooth \ range F.map) := by
  classical
  obtain ⟨H,_,hH,_,_,_,ha⟩ := Surgery.extendAttachment A hA univ isOpen_univ
    (fun _ _ => mem_univ _)
  obtain ⟨χ,r,δ,hχ,hδ,_,hr,h1,h0⟩ := cutoff U.pos
  choose K hK using fun t => (hH.2.1 t).2
  let e : Equiv.Perm (L.X × Ico (0:ℝ) U.width) :=
    { toFun := fun p => (H (χ p.2.val,p.1),p.2)
      invFun := fun p => (K (χ p.2.val) p.1,p.2)
      left_inv := fun p => Prod.ext ((hK _).2.1 p.1) rfl
      right_inv := fun p => Prod.ext ((hK _).2.2 p.1) rfl }
  let j := Equiv.ofInjective U.j U.product.1.injective
  let f := e.extendDomain j
  have hj (x s) : f (U.j (x,s)) = U.j (H (χ s.val,x),s) := e.extendDomain_apply_image j (x,s)
  have ho (x) (hx : x ∉ range U.j) : f x = x := e.extendDomain_apply_not_subtype j hx
  have off : ∀ z, z ∉ range U.j → f =ᶠ[𝓝 z] id := by
    let : CompactSpace L.X := L.closed.1
    let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
    let i := fun p : L.X × Icc (0:ℝ) r =>
      U.j (p.1,⟨p.2.val,p.2.property.1,p.2.property.2.trans_lt hr⟩)
    have ci : Continuous i := U.product.1.continuous.comp (by fun_prop)
    intro z hz
    have hn : z ∉ range i := fun ⟨p,hp⟩ => hz ⟨_,hp⟩
    filter_upwards [(isCompact_range ci).isClosed.isOpen_compl.mem_nhds hn] with w hw
    by_cases hm : w ∈ range U.j
    · obtain ⟨⟨y,t⟩,rfl⟩ := hm
      have ht : r ≤ t.val := le_of_not_gt fun h => hw ⟨(y,⟨t.val,t.property.1,h.le⟩),rfl⟩
      rw [hj,h0 _ ht,hH.2.2]; rfl
    exact ho w hm
  obtain ⟨E,hE,hp⟩ := lift_homeo U.product hH hχ f hj off
  refine ⟨E,hp,?_,?_,?_⟩
  · intro p
    have t := hj ((A 0).a p) ⟨0,le_rfl,U.pos⟩
    rw [U.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,ha,U.base] at t
    rw [hE]; exact t
  · intro x
    rw [hE]
    by_cases hx : x ∈ range U.j
    · obtain ⟨⟨y,t⟩,rfl⟩ := hx
      rw [hj,U.inward,U.inward]
    rw [ho x hx]
  · intro x hx
    rw [hE]
    apply ho
    rintro ⟨⟨y,s⟩,rfl⟩
    have hs : s = ⟨0,le_rfl,U.pos⟩ := Subtype.ext ((U.inward _).mp hx.1)
    subst s
    exact hx.2 ⟨y,(U.base y).symm⟩

theorem collarBaseEmbedding {i : L.X → W.X} (U : Collar L.smooth W i) :
    IsEmbedding i := by
  let z : Ico (0:ℝ) U.width := ⟨0,le_rfl,U.pos⟩
  let g := fun x : L.X => (x,z)
  have hg : IsEmbedding g := .of_comp (by unfold g; fun_prop) continuous_fst IsEmbedding.id
  rw [show i = U.j ∘ g from funext fun x => (U.base x).symm]
  exact U.product.1.isEmbedding.comp hg

theorem faceFramed (F : Face W L) (a : Framing L k q) : framed W (F.map ∘ a.a) := by
  obtain ⟨U⟩ := faceCollar F
  refine ⟨a.dim,?_,(collarBaseEmbedding U).comp a.emb,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (F.incl (a.a z)).property
  · intro z n s p t h
    exact (a.smooth z n s p t h).trans (collar_plot U (a.a ∘ p))

variable {Y : Body.{u} (d+1)} {c : ℝ}

/-- The unrounded union inside the signed join. The embedding of the old
body incorporates the isotopy of the whole attaching disk. -/
theorem sharpUnion (cw : CompactSpace W.X) (F : Face W L)
    {D : Collared C} {i : W.X → Y.X} {j : C.W.X → Y.X}
    (J : Joined (Y := Y) F D i j)
    (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    ∃ E : W.X ≃ₜ W.X, Surgery.Remark.Preserves (charts W.smooth) (charts W.smooth) E ∧
      (∀ x, E x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth) ∧
      EqOn E id (boundary W.smooth \ range F.map) ∧
      ∀ x p, i (E x) = j (G.inside (smallBlock hc hc1 hcb p)) ↔
        ∃ z, F.map (a.a z) = x ∧ wall z = p := by
  obtain ⟨U⟩ := faceCollar F
  obtain ⟨A,hA,h0,hw,hl,_⟩ := small_attachment G hc hc1 hcb
  obtain ⟨E,hE,ha,hbd,hfix⟩ := alignFoot cw F U hA
  rw [h0] at ha
  refine ⟨E,hE,hbd,hfix,?_⟩
  intro x p
  rw [J.2.2.2.1]
  constructor
  · rintro ⟨y,hy,ey⟩
    have hm : G.inside (smallBlock hc hc1 hcb p) ∈ range C.incoming.map := ⟨y,ey⟩
    rw [← quadratic_low G] at hm
    obtain ⟨z,rfl⟩ := (hl p).mp hm
    have e := (collarBaseEmbedding D.left).injective (ey.trans (hw z))
    exact ⟨z,E.injective ((ha z).trans ((congrArg F.map e.symm).trans hy)),rfl⟩
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨_,(ha z).symm,(hw z).symm⟩

namespace Shell
open Corners
open private changeGraph oldGraph small signedGraph from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

theorem profile_support {P : Profile b} {s e : ℝ} (he : e < s/4)
    (H : ∀ p, max (-1) (line c p) ≤ P.val p ∧ P.val p ≤ max (-1) (line c p) + e/2 ∧
        (e ≤ |(-1) - line c p| → P.val p = max (-1) (line c p))) :
    ∀ p, max (-1) (line c p) ≤ P.val p ∧
      (∀ t, max (-1) (line c p) < t → t ≤ P.val p →
        (-1-t,line c p-t) ∈ square s) := by
  intro p
  obtain ⟨h1,h2,h3⟩ := H p
  refine ⟨h1,?_⟩
  intro t ht ht'
  have h : |(-1) - line c p| < e := lt_of_not_ge fun h =>
    ht.not_ge (ht'.trans_eq (h3 h))
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  obtain ⟨hl,hr⟩ := max_lt_iff.mp ht
  change |(-1)-t| < s ∧ |line c p-t| < s
  rw [abs_lt,abs_lt]
  rcases le_total (-1) (line c p) with hp|hp
  · rw [max_eq_right hp] at h2
    constructor <;> constructor <;> linarith
  rw [max_eq_left hp] at h2
  constructor <;> constructor <;> linarith

/-- In the normal coordinates u = -1 - height and v = line - height,
the same profile used for transport yields the graph for a reentrant rounding. -/
theorem profileChange (hc : 0 < c) (hc1 : c < 1) (hcb : c < b)
    {s r : ℝ} (hs : 0 < s) (hr : s < r) :
    ∃ (P : Profile b) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧
      (∀ p t : ℝ, t ≤ P.val p ↔ g ((-1-t) - (line c p-t)) ≤ (-1-t) + (line c p-t)) ∧
      (∀ w, g w ≤ -|w|) ∧
      (∀ p, max (-1) (line c p) ≤ P.val p ∧
        (∀ t, max (-1) (line c p) < t → t ≤ P.val p →
          (-1-t,line c p-t) ∈ square s)) ∧
      ∃ f : angle r ≃ₜ rounded g r, ∀ p, p.val ∉ square s → (f p).val = p.val := by
  obtain ⟨P,e,he,hes,H⟩ := rounded_profile hc hc1 hcb (show 0 < s/4 by positivity)
  let D := radius (-1) c ^ 2
  have hd : 0 < D := sq_pos_of_pos (radius_pos _ hc)
  let v := fun w : ℝ => (w+1+D)*D
  let g := fun w => -2-w-2*P.val (v w)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.sub contDiff_id).sub (contDiff_const.mul
      (P.smooth.comp (by unfold v; fun_prop)))
  have est (w : ℝ) : -|w| - e ≤ g w ∧ g w ≤ -|w| ∧ (e ≤ |w| → g w = -|w|) := by
    obtain ⟨h1,h2,h3⟩ := H (v w)
    have eq : line c (v w) = -1-w := by
      change D - (w+1+D)*D / D = _
      rw [mul_div_cancel_right₀ _ hd.ne']; ring
    rw [eq,show (-1:ℝ) - (-1-w) = w by ring] at h3
    rw [eq] at h1 h2
    unfold g
    rcases le_total 0 w with hw|hw
    · rw [max_eq_left (by linarith : -1-w ≤ -1)] at h1 h2 h3
      rw [abs_of_nonneg hw] at h3 ⊢
      exact ⟨by linarith,by linarith,fun h => by linarith [h3 h]⟩
    · rw [max_eq_right (by linarith : -1 ≤ -1-w)] at h1 h2 h3
      rw [abs_of_nonpos hw] at h3 ⊢
      exact ⟨by linarith,by linarith,fun h => by linarith [h3 h]⟩
  refine ⟨P,g,hg,?_,fun w => (est w).2.1,profile_support hes H,?_⟩
  · intro p t
    have ev : v ((-1-t)-(line c p-t)) = p := by
      change (-1-t-(D-p/D-t)+1+D)*D = p
      field_simp; ring
    unfold g
    rw [ev]
    constructor <;> intro h <;> linarith
  · let a := fun w : ℝ => -|w|
    let l := fun w => a w + s/2
    have ca : Continuous a := by unfold a; fun_prop
    have ha : ∀ w, a w < l w := fun _ => lt_add_of_pos_right _ (by positivity)
    have hl : ∀ w, g w < l w := fun w => (est w).2.1.trans_lt (ha w)
    have sm : small s l a g := by
      intro w
      rcases lt_or_ge |w| e with h|h
      · right
        refine ⟨h.trans hes,?_,?_,?_⟩
        · unfold a; linarith
        · linarith [(est w).1]
        · unfold l a; linarith [abs_nonneg w]
      exact Or.inl ((est w).2.2 h).symm
    change ∃ f : original false r ≃ₜ rounded g r, ∀ p, p.val ∉ square s → (f p).val = p.val
    rw [oldGraph false r]
    exact (changeGraph hr (ca.add continuous_const) ca hg.continuous ha hl sm).2
end Shell

/-- Package the quotient after changing the sharp domain by a homeomorphism. -/
theorem pushSharp (cw : CompactSpace W.X) {a : Wall k q → W.X}
    {i : W.X → Y.X} {j : Handle k q → Y.X}
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (meet : ∀ x p, i x = j p ↔ ∃ z, a z = x ∧ wall z = p)
    (e : (range i ∪ range j : Set Y.X) ≃ₜ Y.X) :
    ∃ P : Pushout W Y a, (∀ x, P.old x = e ⟨i x,Or.inl (mem_range_self x)⟩) ∧
      ∀ p, P.block p = e ⟨j p,Or.inr (mem_range_self p)⟩ := by
  let u := fun x => (⟨i x,Or.inl (mem_range_self x)⟩ : (range i ∪ range j : Set Y.X))
  let v := fun p => (⟨j p,Or.inr (mem_range_self p)⟩ : (range i ∪ range j : Set Y.X))
  have hu : IsEmbedding u :=
    .of_comp (hi.continuous.subtype_mk _) continuous_subtype_val hi
  have hv : IsEmbedding v :=
    .of_comp (hj.continuous.subtype_mk _) continuous_subtype_val hj
  refine ⟨⟨e ∘ u,e ∘ v,e.isEmbedding.comp hu,e.isEmbedding.comp hv,?_,?_⟩,
    fun _ => rfl,fun _ => rfl⟩
  · intro x p
    exact e.injective.eq_iff.trans (Subtype.ext_iff.trans (meet x p))
  · let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
    have := diskCompact k
    have := diskCompact q
    have h := (e.continuous.comp hu.continuous).sumElim (e.continuous.comp hv.continuous)
    apply h.isClosedMap.isQuotientMap h
    intro y
    obtain ⟨⟨z,hz⟩,rfl⟩ := e.surjective y
    rcases hz with ⟨x,rfl⟩|⟨p,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr p,rfl⟩

namespace Shell

/-- In the signed join the remaining product has no overlap with the
protected boundary, even along its lower face. -/
theorem joinedShell (F : Face W L) {D : Collared C} {i : W.X → Y.X} {j : C.W.X → Y.X}
    (J : Joined (Y := Y) F D i j) (P : Profile b) :
    let K := range i ∪ j '' lower G P
    let f := j ∘ param G P
    K ∪ range f = univ ∧ (∀ p, f p ∈ K ↔ p.2 = 0) ∧
      Disjoint (i '' (boundary W.smooth \ range F.map)) (range j) ∧
      IsEmbedding f ∧ ∀ x, f (x,1) = j (C.outgoing.map x) := by
  refine ⟨?_,?_,?_,J.2.1.comp (param_embedding G P),fun x => congrArg j (param_top G P x)⟩
  · rw [range_comp,union_assoc,← image_union,lower_cover,image_univ]
    exact J.2.2.1
  · intro p
    rw [← lower_meet G P p]
    constructor
    · rintro (⟨x,hx⟩|⟨z,hz,ez⟩)
      · obtain ⟨y,_,hy⟩ := (J.2.2.2.1 x _).mp hx
        have hm : param G P p ∈ range C.incoming.map := ⟨y,hy⟩
        rw [← quadratic_low G] at hm
        exact le_trans (le_of_eq hm) (base_bounds G P _).1
      exact J.2.1.injective ez ▸ hz
    exact fun h => Or.inr ⟨_,h,rfl⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := (J.2.2.2.1 x y).mp hy.symm
    exact hx.2 ⟨z,hz⟩
end Shell

open Surgery.Remark


namespace Shell

/-- Incoming product using the same trajectories as the outgoing shell. -/
abbrev ShortDepth := Ico (0:ℝ) (1/4)
def lowTime (v : ShortDepth) : Time :=
  ⟨-1+2*v.val,by constructor <;> linarith [v.property.1,v.property.2]⟩

def enter (p : L.X × ShortDepth) := travel G (C.incoming.map p.1) (lowTime p.2)

theorem low_height (x : L.X) : G.height (C.incoming.map x) = -1 := by
  rw [← G.ends.left.base x,G.incoming]; simp

theorem enter_spec (p : L.X × ShortDepth) :
    G.height (enter G p) = -1+2*p.2.val ∧
    invariant G (enter G p) = invariant G (C.incoming.map p.1) ∧
    travel G (enter G p) Quadratic.start = C.incoming.map p.1 := by
  have hn : G.height (C.incoming.map p.1) < 0 := by rw [low_height];norm_num
  have ht : (lowTime p.2).val < 0 := by unfold lowTime; dsimp; linarith [p.2.property.2]
  obtain ⟨h,e,ht',hs⟩ := travel_laws G _ (lowTime p.2) (.inr ⟨false,hn,ht⟩)
  exact ⟨h,e,(ht' Quadratic.start (.inr ⟨false,hn,by change (-1:ℝ) < 0;norm_num⟩)).trans
    (hs _ (low_height G _))⟩

theorem enter_range : range (enter G) = {x | G.height x < -1/2} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change G.height _ < _
    rw [(enter_spec G p).1]
    linarith [p.2.property.2]
  intro hx
  change G.height x < -1/2 at hx
  have hn : G.height x < 0 := by linarith
  obtain ⟨h,_,ht,hs⟩ := travel_laws G x Quadratic.start
    (.inr ⟨false,hn,by change (-1:ℝ) < 0; norm_num⟩)
  obtain ⟨u,hu⟩ := show travel G x Quadratic.start ∈ range C.incoming.map by
    rw [← quadratic_low G]; exact h
  let v : ShortDepth := ⟨(G.height x + 1)/2,by
    constructor <;> linarith [(quadratic_bounds G x).1]⟩
  have e : G.height x = (lowTime v).val := by simp only [lowTime,v];ring
  refine ⟨(u,v),?_⟩
  change travel G (C.incoming.map u) (lowTime v) = x
  rw [hu,ht _ (.inr ⟨false,hn,e ▸ hn⟩)]
  exact hs _ e

theorem low_cont {x : C.W.X} (hx : G.height x < 0) :
    ContinuousAt (fun w => travel G w Quadratic.start) x := by
  obtain ⟨c,hc,h⟩ := C.W.smooth.smoothStructure.property.1.1 x
  have ht := c.map_source h
  have hy : charts C.W.smooth _ c.symm (c x) := by
    apply (DGlue.testChart C.W.smooth hc _ _ _ (c.map_target ht)).mpr
    exact ⟨c.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      (c.open_target.eventually_mem ht).mono fun _ hu => congrArg Subtype.val (c.right_inv hu).symm⟩
  have hn : G.height (c.symm (c x)) < 0 := by rw [c.left_inv h];exact hx
  have hct := (travel_plot G (l := fun _ => Quadratic.start) hy (germ_const _)
    (.inr ⟨false,hn,by change (-1:ℝ) < 0;norm_num⟩)).1.comp (c.continuousAt h)
  apply hct.congr
  filter_upwards [c.open_source.eventually_mem h] with w hw
  exact congrArg (fun u => travel G u Quadratic.start) (c.left_inv hw)

theorem enter_open : IsOpenEmbedding (enter G) := by
  let V := {x | G.height x ≤ -1/2}
  let J : V → C.W.X × ℝ := fun x => (travel G x.val Quadratic.start,(G.height x.val+1)/2)
  let K : L.X × ShortDepth → V := fun p => ⟨enter G p,by
    change G.height _ ≤ _
    rw [(enter_spec G p).1]
    linarith [p.2.property.2]⟩
  have eq : J ∘ K = Prod.map C.incoming.map (Subtype.val : ShortDepth → ℝ) := by
    funext p
    refine Prod.ext (enter_spec G p).2.2 ?_
    change (G.height (enter G p)+1)/2 = p.2.val
    rw [(enter_spec G p).1];ring
  have emb : IsEmbedding (J ∘ K) := by
    rw [eq]
    exact (collarBaseEmbedding G.ends.left).prodMap IsEmbedding.subtypeVal
  have neg (x : V) : G.height x.val < 0 :=
    lt_of_le_of_lt x.property (by norm_num)
  have inj : Function.Injective J := by
    intro x y e
    have he : travel G x.val Quadratic.start = travel G y.val Quadratic.start :=
      congrArg Prod.fst e
    have hh : (G.height x.val+1)/2 = (G.height y.val+1)/2 := congrArg Prod.snd e
    let m : Time := ⟨_,quadratic_bounds G x.val⟩
    have back (z : V) (hz : G.height z.val = m.val) :
        travel G (travel G z.val Quadratic.start) m = z.val := by
      obtain ⟨_,_,ht,hs⟩ := travel_laws G z.val Quadratic.start
        (.inr ⟨false,neg z,by change (-1:ℝ) < 0; norm_num⟩)
      exact (ht _ (.inr ⟨false,neg z,hz ▸ neg z⟩)).trans (hs _ hz)
    exact Subtype.ext (((back x rfl).symm.trans (congrArg (fun w => travel G w m) he)).trans
      (back y (by change G.height _ = G.height x.val; linarith)))
  have hJ : Continuous J := by
    apply Continuous.prodMk _ ((((height_cont G).comp continuous_subtype_val).add
      continuous_const).div_const _)
    exact continuous_iff_continuousAt.mpr fun x =>
      (low_cont G (neg x)).comp continuousAt_subtype_val
  have := C.compact
  have := C.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace V := isCompact_iff_compactSpace.mp
    (isClosed_le (height_cont G) continuous_const).isCompact
  have hk := (hJ.isClosedEmbedding inj).toIsEmbedding.of_comp_iff.mp emb
  refine ⟨IsEmbedding.subtypeVal.comp hk,?_⟩
  rw [enter_range]
  exact isOpen_lt (height_cont G) continuous_const

theorem enter_product :
    openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts C.W.smooth)
      (enter G) := by
  refine ⟨enter_open G,?_⟩
  intro p n s g t _
  let u := C.incoming.map ∘ Prod.fst ∘ g
  have hu : charts L.smooth s (Prod.fst ∘ g) t ↔ charts C.W.smooth s u t :=
    collar_plot G.ends.left _
  constructor
  · rintro ⟨hx,ht⟩
    have hv : Germ (fun x => (g x).2.val) t := ht
    have hw : Germ (fun x => (lowTime (g x).2).val) t :=
      hv.map (G := fun v => -1+2*v) (by fun_prop)
    have hn : G.height (u t) < 0 := by unfold u; simp [low_height G]
    have hl : (lowTime (g t).2).val < 0 := by
      simp only [lowTime];linarith [(g t).2.property.2]
    exact travel_plot G (l := fun x => lowTime (g x).2) (hu.mp hx) hw (.inr ⟨false,hn,hl⟩)
  · intro hy
    have hn : G.height ((enter G ∘ g) t) < 0 := by
      rw [Function.comp_apply,(enter_spec G _).1]
      linarith [(g t).2.property.2]
    have h := travel_plot G (l := fun _ => Quadratic.start) hy (germ_const _)
      (.inr ⟨false,hn,by change (-1:ℝ) < 0;norm_num⟩)
    refine ⟨hu.mpr ((DGlue.chartsCongr _ ?_).mp h),?_⟩
    · exact Eventually.of_forall fun x => (enter_spec G (g x)).2.2
    · apply ((height_plot G hy).map (G := fun v => (v+1)/2) (by fun_prop)).congr
      apply Eventually.of_forall
      intro x
      change (G.height (enter G (g x))+1)/2 = (g x).2.val
      rw [(enter_spec G _).1];ring

def incomingCollar : Collar L.smooth C.W C.incoming.map where
  width := 1/4
  pos := by norm_num
  j := enter G
  product := enter_product G
  base := by
    intro x
    have hn : G.height (C.incoming.map x) < 0 := by rw [low_height];norm_num
    have H := travel_laws G _ Quadratic.start
      (.inr ⟨false,hn,by change (-1:ℝ) < 0;norm_num⟩)
    apply H.2.2.2
    rw [low_height]
    simp [lowTime]
  inward := by
    intro p
    have hh := (enter_spec G p).1
    constructor
    · intro hy
      have hm : (⟨enter G p,hy⟩ : boundary C.W.smooth) ∈
          range C.incoming.incl ∪ range C.outgoing.incl := C.cover.symm ▸ mem_univ _
      rcases hm with ⟨x,e⟩|⟨x,e⟩
      · have he : C.incoming.map x = enter G p := congrArg Subtype.val e
        rw [← he,low_height] at hh
        linarith
      · have he : C.outgoing.map x = enter G p := congrArg Subtype.val e
        rw [← he,top_height] at hh
        linarith [p.2.property.2]
    · intro hp
      obtain ⟨x,hx⟩ := show enter G p ∈ range C.incoming.map by
        rw [← quadratic_low G]
        change G.height _ = -1
        linarith
      rw [← hx]
      exact (C.incoming.incl x).property

theorem incoming_height :
    ∃ D : Collared C, D.left = incomingCollar G ∧
      Height D [k] (rescale (1/2) (1/2) G.height) := by
  obtain ⟨D,hm,hr,hl,hh,ha,hb,⟨ε,he,_,hs,_,ht⟩,hc⟩ := quadratic_height G
  obtain ⟨r,hp,hw⟩ := exists_between (lt_min he (incomingCollar G).pos)
  obtain ⟨he',hl'⟩ := lt_min_iff.mp hw
  refine ⟨⟨incomingCollar G,D.right⟩,rfl,hm,hr,hl,hh,ha,hb,
    ⟨r,hp,hl',he'.trans hs,?_,fun p h => ht p (h.trans he')⟩,hc⟩
  intro p _
  change L.X × ShortDepth at p
  change (1:ℝ)/2 * G.height (enter G p) + 1/2 = p.2.val
  rw [(enter_spec G _).1]
  ring

end Shell
namespace Shell
variable {W Y : Body.{u} (d+1)} {F : Face W L} {D : Collared C}
  {i : W.X → Y.X} {j : C.W.X → Y.X} {c : ℝ}

theorem join_tests (J : Joined (Y := Y) F D i j) (hD : D.left = incomingCollar G)
    (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    ∃ (U : Collar L.smooth W F.map) (w : ℝ), 0 < w ∧
      ∃ (hw : w < U.width) (e : L.X × Ioo (-w) w → Y.X),
        openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Y.smooth) e ∧
        (∀ p (h : p.2.val ≤ 0), e p = i (U.j (p.1, ⟨-p.2.val, neg_nonneg.mpr h,
          lt_trans (by linarith [p.2.property.1]) hw⟩))) ∧
        w ≤ 1/4 ∧
        (∀ (p : L.X × ShortDepth) (h : p.2.val < w),
          e (p.1,⟨p.2.val,by linarith [p.2.property.1],h⟩) = j (enter G p)) ∧
        ∀ (P : Profile b) p, let t := p.2.val
             let z := invariant G (C.incoming.map p.1)
             (e p ∈ range i ↔ t ≤ 0) ∧
             (e p ∈ range (j ∘ G.inside ∘ smallBlock hc hc1 hcb) ↔
               0 ≤ t ∧ -1+2*t ≤ line c z) ∧
             (e p ∈ range i ∪ j '' lower G P ↔ -1+2*t ≤ P.val z) ∧
             e p ∉ i '' (boundary W.smooth \ range F.map) := by
  rcases D with ⟨left,right⟩
  change left = incomingCollar G at hD
  subst left
  obtain ⟨U,w,hw,hr,e,he,hl,hj⟩ := J.2.2.2.2.2.2.2
  refine ⟨U,w,hw,(lt_min_iff.mp hr).1,e,he,hl,(lt_min_iff.mp hr).2.le,?_,?_⟩
  · intro p h
    exact hj _ p.2.property.1
  intro P p
  dsimp only
  by_cases ht : 0 ≤ p.2.val
  · have hw' := (lt_min_iff.mp hr).2

    let v : ShortDepth := ⟨_,ht,p.2.property.2.trans hw'⟩
    let y := enter G (p.1,v)
    have ey : e p = j y := hj p ht
    have hh : G.height y = -1+2*p.2.val := (enter_spec G (p.1,v)).1
    have hz : invariant G y = invariant G (C.incoming.map p.1) := (enter_spec G (p.1,v)).2.1
    have hi : j y ∈ range i ↔ p.2.val ≤ 0 := by
      have hm : j y ∈ range i ↔ y ∈ range C.incoming.map := by
        constructor
        · rintro ⟨x,hx⟩
          obtain ⟨z,_,ez⟩ := (J.2.2.2.1 x y).mp hx
          exact ⟨z,ez⟩
        rintro ⟨z,hz⟩
        exact ⟨_,(J.2.2.2.1 _ _).mpr ⟨z,rfl,hz⟩⟩
      rw [hm,← quadratic_low G]
      change G.height y = -1 ↔ _
      rw [hh]
      constructor <;> intro <;> linarith
    rw [ey]
    refine ⟨hi,?_,?_,?_⟩
    · rw [range_comp,J.2.1.injective.mem_set_image,block_test G hc hc1 hcb,hh,hz,
        and_iff_right ht]
    · rw [mem_union,hi,J.2.1.injective.mem_set_image]
      change _ ∨ G.height y ≤ P.val (invariant G y) ↔ _
      rw [hh,hz]
      constructor
      · rintro (h|h)
        · exact le_trans (by linarith) (base_bounds G P (C.incoming.map p.1)).1
        exact h
      exact Or.inr
    · exact disjoint_left.mp (joinedShell G F J P).2.2.1.symm (mem_range_self y)
  · have hn := lt_of_not_ge ht
    rw [hl p hn.le]
    let v : Ico (0:ℝ) U.width := ⟨-p.2.val,by linarith,by linarith [p.2.property.1,(lt_min_iff.mp hr).1]⟩
    have nb : U.j (p.1,v) ∉ boundary W.smooth := fun h =>
      (neg_pos.mpr hn).ne' ((U.inward _).mp h)
    refine ⟨iff_of_true (mem_range_self _) hn.le,iff_of_false ?_ (fun h => ht h.1),
      iff_of_true (.inl (mem_range_self _)) ?_,?_⟩
    · rintro ⟨z,hz⟩
      obtain ⟨u,hu,_⟩ := (J.2.2.2.1 _ _).mp hz.symm
      exact nb (hu ▸ (show F.map u ∈ boundary W.smooth from (F.incl u).property))
    · exact le_trans (by linarith) (base_bounds G P (C.incoming.map p.1)).1
    · rintro ⟨x,hx,h⟩
      exact nb (J.1.injective h ▸ hx.1)
end Shell

namespace Shell
variable {W Y : Body.{u} (d+1)} {F : Face W L} {D : Collared C}
  {i : W.X → Y.X} {j : C.W.X → Y.X} {c : ℝ}

/-- The enlargement is supported in a small square, including where the
old body meets the bottom of the trace. -/
theorem enlargement (J : Joined (Y := Y) F D i j)
    (hc : 0 < c) (hc1 : c < 1) (hcb : c < b)
    {s w : ℝ} (hs : 0 < s) (hsw : s < w) (hw : w ≤ 1/4)
    (P : Profile b)
    (H : ∀ p, max (-1) (line c p) ≤ P.val p ∧
      (∀ t, max (-1) (line c p) < t → t ≤ P.val p →
        (-1-t,line c p-t) ∈ square s)) :
    let A := range i ∪ range (j ∘ G.inside ∘ smallBlock hc hc1 hcb)
    let K := range i ∪ j '' lower G P
    A ⊆ K ∧ ∀ y ∈ K \ A, ∃ p : L.X × ShortDepth,
      p.2.val < w ∧ y = j (enter G p) ∧
      (-2*p.2.val,line c (invariant G (C.incoming.map p.1))+1-2*p.2.val) ∈ square s := by
  dsimp only
  constructor
  · rintro y (h|⟨u,rfl⟩)
    · exact Or.inl h
    let x := G.inside (smallBlock hc hc1 hcb u)
    exact Or.inr ⟨x,((block_test G hc hc1 hcb x).mp (mem_range_self u)).trans
      ((le_max_right _ _).trans (H _).1),rfl⟩
  rintro y ⟨hy,hno⟩
  rcases hy with hy|⟨x,hx,rfl⟩
  · exact (hno (Or.inl hy)).elim
  have hn : max (-1) (line c (invariant G x)) < G.height x := by
    by_contra! hn
    have h : x ∈ range C.incoming.map ∪ range (G.inside ∘ smallBlock hc hc1 hcb) := by
      rw [sharp_graph G hc hc1 hcb]
      exact hn
    rcases h with ⟨z,hz⟩|⟨z,hz⟩
    · exact hno (.inl ⟨_,(J.2.2.2.1 _ _).mpr ⟨z,rfl,hz⟩⟩)
    exact hno (.inr ⟨z,congrArg j hz⟩)
  have hsq := (H _).2 _ hn hx
  have hleft : -s < -1-G.height x := (abs_lt.mp hsq.1).1
  obtain ⟨p,rfl⟩ := show x ∈ range (enter G) by
    rw [enter_range]
    change G.height x < -1/2
    linarith
  rw [(enter_spec G p).1] at hleft
  refine ⟨p,by linarith,rfl,?_⟩
  rw [(enter_spec G p).1,(enter_spec G p).2.1] at hsq
  convert hsq using 2 <;> ring

end Shell

namespace Shell

def rayPoint (p : Rim k q × Ioo 0 b) : block k q b :=
  ⟨recover (dirs p.1,-1,p.2.val),by
    have h := coords_recover p.1 (-1) _ p.2.property.1
    have hf := congrArg (fun z => z.2.1) h
    have hr := congrArg (fun z => z.2.2) h
    exact ⟨(show f _ = -1 from hf).symm ▸ Quadratic.start.property,
      le_trans (le_of_eq hr) p.2.property.2.le⟩⟩

theorem ray_coord (p : Rim k q × Ioo 0 b) :
    coords (rayPoint p).val = (dirs p.1,-1,p.2.val) :=
  coords_recover _ _ _ p.2.property.1

theorem ray_low (p : Rim k q × Ioo 0 b) :
    G.inside (rayPoint p) ∈ range C.incoming.map := by
  rw [← quadratic_low G]
  change G.height _ = -1
  rw [G.onBlock]
  exact congrArg (fun z => z.2.1) (ray_coord p)

def ray (p : Rim k q × Ioo 0 b) : L.X := (ray_low G p).choose

theorem ray_eq (p : Rim k q × Ioo 0 b) :
    C.incoming.map (ray G p) = G.inside (rayPoint p) := (ray_low G p).choose_spec

theorem ray_inv (p : Rim k q × Ioo 0 b) :
    invariant G (C.incoming.map (ray G p)) = p.2.val := by
  rw [ray_eq,inv_in]
  exact congrArg (fun z => z.2.2) (ray_coord p)

theorem ray_range : range (ray G) =
    {x | invariant G (C.incoming.map x) ∈ Ioo 0 b} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    simp only [mem_ofPred_eq,ray_inv]
    exact p.2.property
  intro h
  change invariant G _ ∈ Ioo 0 b at h
  rcases pieces G (C.incoming.map x) with ⟨z,hz⟩|⟨p,hp⟩
  · rw [← hz,inv_in] at h
    have hf : f z.val = -1 := by rw [← G.onBlock,hz,low_height]
    obtain ⟨u,hu,_⟩ := polar_form h.1
    refine ⟨(u,⟨_,h⟩),(collarBaseEmbedding G.ends.left).injective ?_⟩
    rw [ray_eq,← hz]
    exact congrArg G.inside (Subtype.ext (hf ▸ hu.symm : recover (dirs u,-1,r z.val) = z.val))
  rw [← hp,inv_out] at h
  exact (lt_irrefl _ h.2).elim

theorem ray_emb : IsEmbedding (@rayPoint k q b) := by
  let U := {z : QuadraticData.Plane k q | 0 < r z}
  let g : Rim k q × Ioo 0 b → U := fun p => ⟨(rayPoint p).val,by
    change 0 < r _
    exact p.2.property.1.trans_eq (congrArg (fun z => z.2.2) (ray_coord p)).symm⟩
  have h : Continuous (fun p : Rim k q × Ioo 0 b => (rayPoint p).val) :=
    (smooth_recover k q).continuousOn.comp_continuous
      (show Continuous (fun p : Rim k q × Ioo 0 b => (dirs p.1,(-1:ℝ),p.2.val)) by
        unfold dirs; fun_prop) (fun p => p.2.property.1)
  let undo : QuadraticData.Plane k q × ℝ × ℝ → QuadraticData.Plane k q × ℝ :=
    fun z => (z.1,z.2.2)
  have hi : IsEmbedding g := by
    apply IsEmbedding.of_comp (show Continuous g from h.subtype_mk _)
      ((show Continuous undo by unfold undo; fun_prop).comp
        (continuousOn_iff_continuous_domRestrict.mp (smooth_coords k q).continuousOn))
    rw [show (undo ∘ U.domRestrict coords) ∘ g =
        (fun p => (dirs p.1,p.2.val)) by
          funext p
          change undo (coords (rayPoint p).val) = _
          rw [ray_coord]]
    exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
  have hi' := IsEmbedding.subtypeVal.comp hi
  exact IsEmbedding.subtypeVal.of_comp_iff.mp hi'

theorem ray_product :
    openProduct (ambient (fun p => (dirs p.1,p.2.val))) (charts L.smooth) (ray G) := by
  have eq : C.incoming.map ∘ ray G = G.inside ∘ rayPoint := funext (ray_eq G)
  constructor
  · constructor
    · apply (collarBaseEmbedding G.ends.left).of_comp_iff.mp
      rw [eq]
      exact G.innerEmb.comp ray_emb
    rw [ray_range]
    exact isOpen_Ioo.preimage ((inv_cont G).comp (collarBaseEmbedding G.ends.left).continuous)
  intro p n s g t _
  change _ ↔ charts L.smooth s (ray G ∘ g) t
  rw [collar_plot G.ends.left,← Function.comp_assoc,eq,Function.comp_assoc]
  refine Iff.trans ?_ (G.innerSmooth _ n s (rayPoint ∘ g) t rfl)
  constructor
  · intro h
    have H : Germ (fun x => (dirs (g x).1,(g x).2.val)) t := h
    have K := H.map (G := fun z => (z.1,(-1:ℝ),z.2)) (by fun_prop)
    exact K.comp (isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_snd.comp continuous_snd)) (g t).2.property.1
      (smooth_recover k q)
  intro h
  have H : Germ (fun x => (rayPoint (g x)).val) t := h
  have hp : 0 < r (rayPoint (g t)).val :=
    (g t).2.property.1.trans_eq (congrArg (fun z => z.2.2) (ray_coord (g t))).symm
  have K := H.comp (isOpen_lt continuous_const (show Continuous (@r k q) by unfold r;fun_prop))
    hp (smooth_coords k q)
  apply (K.map (G := fun z => (z.1,z.2.2)) (by fun_prop)).congr
  exact Eventually.of_forall fun x => congrArg (fun z => (z.1,z.2.2)) (ray_coord (g x))

end Shell
namespace Shell
variable {c w R : ℝ}

def polarTime (c : ℝ) (z : HandleData.Plane) :=
  ((z.1-z.2+1+radius (-1) c ^ 2)*radius (-1) c ^ 2, -z.1/2)

def normal (c p t : ℝ) : HandleData.Plane := (-2*t,line c p + 1 - 2*t)

theorem normal_polar (hc : 0 < c) (z : HandleData.Plane) :
    normal c (polarTime c z).1 (polarTime c z).2 = z := by
  have h := sq_pos_of_pos (radius_pos (-1) hc)
  ext <;> simp only [normal,polarTime,line,mul_div_cancel_right₀ _ h.ne'] <;> ring

theorem polar_normal (hc : 0 < c) (p t : ℝ) :
    polarTime c (normal c p t) = (p,t) := by
  have h := sq_pos_of_pos (radius_pos (-1) hc)
  have hr := radius_pos (-1) hc
  ext <;> simp only [normal,polarTime,line] <;> field_simp; ring

def Fits (b c w R : ℝ) := ∀ z ∈ square R,
    (polarTime c z).1 ∈ Ioo 0 b ∧ (polarTime c z).2 ∈ Ioo (-w) w

theorem fits_exists (hc : 0 < c) (hb : c < b) (hw : 0 < w) :
    ∃ R, 0 < R ∧ Fits b c w R := by
  have h : polarTime c (0,0) = (c,0) := by simp [polarTime,radius_equation hc]
  have ct : Continuous (polarTime c) := by unfold polarTime;fun_prop
  have hm : polarTime c (0,0) ∈ Ioo 0 b ×ˢ Ioo (-w) w := by
    rw [h];exact ⟨⟨hc,hb⟩,neg_neg_of_pos hw,hw⟩
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.prod isOpen_Ioo).preimage ct |>.mem_nhds hm)
  refine ⟨R,hR,fun z hz => hr ?_⟩
  simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using
    (show |z.1| < R ∧ |z.2| < R from hz)

variable (H : Fits b c w R)

def planeMap (p : Rim k q × square R) : (Rim k q × Ioo 0 b) × Ioo (-w) w :=
  ((p.1,⟨_,(H _ p.2.property).1⟩),⟨_,(H _ p.2.property).2⟩)

theorem plane_open (hc : 0 < c) : IsOpenEmbedding (planeMap (k := k) (q := q) H) := by

  let undo := fun p : (Rim k q × Ioo 0 b) × Ioo (-w) w => (p.1.1,normal c p.1.2.val p.2.val)
  have cu : Continuous undo := by unfold undo normal line;fun_prop
  have hf : Continuous (planeMap (k := k) (q := q) H) := by
    unfold planeMap polarTime; fun_prop
  constructor
  · apply IsEmbedding.of_comp hf cu
    rw [show undo ∘ planeMap H = Prod.map id Subtype.val by
      funext p; exact Prod.ext rfl (normal_polar hc p.2.val)]
    exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have eq : range (planeMap (k := k) (q := q) H) = {p : (Rim k q × Ioo 0 b) × Ioo (-w) w | (undo p).2 ∈ square R} := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      change normal c (polarTime c z.2.val).1 (polarTime c z.2.val).2 ∈ square R
      rw [normal_polar hc];exact z.2.property
    intro h
    have e := polar_normal hc p.1.2.val p.2.val
    exact ⟨(p.1.1,⟨_,h⟩),Prod.ext (Prod.ext rfl (Subtype.ext (congrArg Prod.fst e)))
      (Subtype.ext (congrArg Prod.snd e))⟩
  rw [eq]
  have ho : IsOpen (square R) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact ho.preimage cu.snd

def squareMap (p : Rim k q × square R) : L.X × Ioo (-w) w :=
  Prod.map (ray G) id (planeMap H p)

theorem square_product (hc : 0 < c) :
    openProduct (seamPlots k q (square R)) (pair (charts L.smooth) (ambient Subtype.val))
      (squareMap G H) := by
  refine ⟨((ray_product G).1.prodMap IsOpenEmbedding.id).comp (plane_open H hc),?_⟩
  intro p n s g t _
  let u := Prod.fst ∘ planeMap H ∘ g
  have e := (ray_product G).2 _ n s u t rfl
  constructor
  · intro h
    have h1 : Germ (fun x => ((g x).1.1.val,(g x).1.2.val,(g x).2.val)) t := h
    refine ⟨e.mp ?_,?_⟩
    · exact h1.map (G := fun z => ((z.1,z.2.1),(polarTime c z.2.2).1))
        (by unfold polarTime;fun_prop)
    exact h1.map (G := fun z => (polarTime c z.2.2).2) (by unfold polarTime;fun_prop)
  rintro ⟨h,h'⟩
  have h1 : Germ (fun x => (dirs (u x).1,(u x).2.val)) t := e.mpr h
  have h2 : Germ (fun x => (planeMap H (g x)).2.val) t := h'
  apply ((h1.pair h2).map (G := fun z => (z.1.1.1,z.1.1.2,normal c z.1.2 z.2))
    (by unfold normal line;fun_prop)).congr
  exact Eventually.of_forall fun x =>
    congrArg (fun v => ((g x).1.1.val,(g x).1.2.val,v)) (normal_polar hc (g x).2.val)
end Shell
namespace Shell
variable {W Y : Body.{u} (d+1)} {F : Face W L} {D : Collared C}
  {i : W.X → Y.X} {j : C.W.X → Y.X} {c : ℝ}

/-- One open product in the joined body simultaneously displays the two
sharp pieces, their rounding, and the entire difference of the domains. -/
theorem cornerChart (J : Joined (Y := Y) F D i j) (hD : D.left = incomingCollar G)
    (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    let block := j ∘ G.inside ∘ smallBlock hc hc1 hcb
    let A := range i ∪ range block
    ∃ (P : Profile b) (R s : ℝ) (g : ℝ → ℝ),
      0 < s ∧ s < R ∧ ContDiff ℝ ∞ g ∧
      ∃ (f : angle R ≃ₜ Corners.rounded g R) (φ : Rim k q × square R → Y.X),
        let K := range i ∪ j '' lower G P
        (∀ p, p.val ∉ square s → (f p).val = p.val) ∧
        openProduct (seamPlots k q (square R)) (charts Y.smooth) φ ∧
        A ⊆ K ∧ K \ A ⊆ φ '' {p | p.2.val ∈ square s} ∧
        ∀ p, (φ p ∈ range i ↔ 0 ≤ p.2.val.1) ∧
          (φ p ∈ range block ↔ p.2.val.1 ≤ 0 ∧ 0 ≤ p.2.val.2) ∧
          (φ p ∈ K ↔ p.2.val ∈ Corners.rounded g R) ∧
          (p.2.val = (0,0) → φ p = block (wall (rim p.1))) ∧
          (∀ z, φ p = block z → (z ∈ freeFace k q ↔ p.2.val.2 = 0)) ∧
          (∀ x, φ p = i x → (x ∈ boundary W.smooth ↔ p.2.val.1 = 0)) ∧
          φ p ∉ i '' (boundary W.smooth \ range F.map) := by
  obtain ⟨U,w,hw,_,e,he,hl,hw',ee,T⟩ := join_tests G J hD hc hc1 hcb
  obtain ⟨R,hR,H⟩ := fits_exists hc hcb hw
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hR hw)
  obtain ⟨hr,hw''⟩ := lt_min_iff.mp h
  obtain ⟨P,g,hg,eg,_,hP,f,hf⟩ := profileChange hc hc1 hcb hs hr
  obtain ⟨sub,cover⟩ := enlargement G J hc hc1 hcb hs hw'' hw' P hP
  let φ := e ∘ squareMap G H
  have hsquare := square_product G H hc
  refine ⟨P,R,s,g,hs,hr,hg,f,φ,hf,⟨he.1.comp hsquare.1,?_⟩,sub,?_,?_⟩
  · intro p n s g t _
    exact (hsquare.2 _ n s g t rfl).trans (he.2 _ n s (squareMap G H ∘ g) t rfl)
  · intro y hy
    obtain ⟨p,hp,rfl,hz⟩ := cover y hy
    let a := invariant G (C.incoming.map p.1)
    let z := normal c a p.2.val
    have hRz : z ∈ square R := ⟨hz.1.trans hr,hz.2.trans hr⟩
    have eq : polarTime c z = (a,p.2.val) := polar_normal hc _ _
    have ha : a ∈ Ioo 0 b := by
      have ha := (H z hRz).1
      rw [eq] at ha
      exact ha
    obtain ⟨v,hv⟩ := show p.1 ∈ range (ray G) by rw [ray_range];exact ha
    have ev : v.2.val = a := (ray_inv G v).symm.trans (congrArg
      (fun x => invariant G (C.incoming.map x)) hv)
    let q' : Rim k q × square R := (v.1,⟨z,hRz⟩)
    refine ⟨q',hz,Eq.trans (congrArg e ?_) (ee p hp)⟩
    refine Prod.ext (Eq.trans (congrArg (ray G) ?_) hv) (Subtype.ext (congrArg Prod.snd eq))
    exact Prod.ext rfl (Subtype.ext ((congrArg Prod.fst eq).trans ev.symm))
  · intro p
    obtain ⟨hi,hb,hk,hfix⟩ := T P (squareMap G H p)
    let x := invariant G (C.incoming.map (squareMap G H p).1)
    let t := (squareMap G H p).2.val
    have en : normal c x t = p.2.val := by
      have hx : x = (polarTime c p.2.val).1 := ray_inv G (planeMap H p).1
      rw [hx]
      exact normal_polar hc _
    have eu : -2*t = p.2.val.1 := congrArg Prod.fst en
    have ev : line c x+1-2*t = p.2.val.2 := congrArg Prod.snd en
    have ep (ht : 0 ≤ t) :
        ∃ v : ShortDepth, v.val = t ∧ φ p = j (enter G ((squareMap G H p).1,v)) := by
      have ht' : t < w := (squareMap G H p).2.property.2
      let v : ShortDepth := ⟨_,ht,ht'.trans_le hw'⟩
      exact ⟨v,rfl,ee (_,v) ht'⟩
    refine ⟨hi.trans ?_,hb.trans ?_,hk.trans ?_,?_,?_,?_,hfix⟩
    · change t ≤ 0 ↔ _
      rw [← eu];constructor <;> intro <;> linarith
    · change 0 ≤ t ∧ -1+2*t ≤ line c x ↔ _
      rw [← eu,← ev]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    · change -1+2*t ≤ P.val x ↔ _ ∧ _
      rw [eg,and_iff_right p.2.property,show -1-(-1+2*t) = p.2.val.1 by linarith,
        show line c x-(-1+2*t) = p.2.val.2 by linarith]
    · intro h0
      have ht : t = 0 := by rw [h0] at eu; dsimp at eu; linarith
      obtain ⟨v,hv,ey⟩ := ep ht.ge
      have ev0 : v = ⟨0,le_rfl,by norm_num⟩ := Subtype.ext (hv.trans ht)
      rw [ey,ev0]
      apply congrArg j
      refine ((incomingCollar G).base _).trans ?_
      change C.incoming.map (ray G (planeMap H p).1) = _
      rw [ray_eq]
      apply congrArg G.inside
      apply Subtype.ext
      change recover (dirs p.1,-1,(polarTime c p.2.val).1) = bottom c (rim p.1)
      rw [rim_bottom hc,h0]
      simp [polarTime,radius_equation hc]
    · intro z hz
      have ht : 0 ≤ t := (hb.mp ⟨z,hz.symm⟩).1
      obtain ⟨v,hv,ey⟩ := ep ht
      have eq : G.inside (smallBlock hc hc1 hcb z) = enter G ((squareMap G H p).1,v) :=
        J.2.1.injective (hz.symm.trans ey)
      refine (free_test G hc hc1 hcb z).trans ?_
      rw [eq,(enter_spec G _).1,(enter_spec G _).2.1]
      change -1+2*v.val = line c x ↔ _
      rw [hv,← ev]
      constructor <;> intro <;> linarith
    · intro y hy
      have ht : t ≤ 0 := hi.mp ⟨y,hy.symm⟩
      have ey := J.1.injective (hy.symm.trans (hl (squareMap G H p) ht))
      rw [ey,U.inward]
      change -t = 0 ↔ _
      rw [← eu]
      constructor <;> intro <;> linarith
end Shell

/-- All the marked pieces in a common smooth ambient body before changing
the sharp domain. The old and block plots are tested even at their common wall. -/
theorem fitPieces (cw : CompactSpace W.X) (F : Face W L) (A : Framing L k q)
    (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) :
    ∃ (Y : Body.{u} (d+1)) (M : Closed.{u} d) (C : Cobordism L M) (G : Gluing A b C)
      (D : Collared C) (i : W.X → Y.X) (j : C.W.X → Y.X) (E : W.X ≃ₜ W.X),
      let old := i ∘ E
      let block := j ∘ G.inside ∘ smallBlock hc hc1 hcb
      CompactSpace Y.X ∧ D.left = Shell.incomingCollar G ∧ Height D [k] (rescale (1/2) (1/2) G.height) ∧
      Joined (Y := Y) F D i j ∧ framed W (F.map ∘ A.a) ∧
      (∀ x, E x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth) ∧
      EqOn old i (boundary W.smooth \ range F.map) ∧
      IsEmbedding old ∧ IsEmbedding block ∧
      Preserves (charts W.smooth) (charts Y.smooth) old ∧
      Preserves (handlePlots k q) (charts Y.smooth) block ∧
      Preserves (charts C.W.smooth) (charts Y.smooth) j ∧
      ∀ x p, old x = block p ↔ ∃ z, F.map (A.a z) = x ∧ wall z = p := by
  obtain ⟨M,C,G,_,_⟩ := framed_quadratic_height A (hc.trans hcb)
  obtain ⟨D,hd,h⟩ := Shell.incoming_height G
  obtain ⟨U⟩ := faceCollar F
  obtain ⟨Y,i,j,cy,hi,hj,J⟩ := signedJoin cw F D U
  obtain ⟨E,hE,hbd,hfix,hm⟩ := sharpUnion G cw F J hc hc1 hcb
  obtain ⟨he,hp⟩ := small_embedding G hc hc1 hcb
  exact ⟨Y,M,C,G,D,i,j,E,cy,hd,h,J,faceFramed F A,hbd,fun x hx => congrArg i (hfix hx),
    J.1.comp E.isEmbedding,J.2.1.comp he,hi.comp hE,hj.comp hp,hj,hm⟩

namespace Shell
open Corners
universe v w
variable {X : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Z]
  {R s : ℝ} {φ : Rim k q × square R → X} {D : Set HandleData.Plane}

def incl (sub : D ⊆ square R) (p : Rim k q × D) : Rim k q × square R :=
  (p.1,⟨_,sub p.2.property⟩)

/-- Restrict a square chart along an embedding by pulling back its image. -/
theorem restrictSquare (hφ : IsOpenEmbedding φ) {i : Z → X} (hi : IsEmbedding i)
    (sub : D ⊆ square R) (test : ∀ p, φ p ∈ range i ↔ p.2.val ∈ D) :
    ∃ a : Rim k q × D → Z, IsOpenEmbedding a ∧
      (∀ p, i (a p) = φ (incl sub p)) ∧ ∀ x, x ∈ range a ↔ i x ∈ range φ := by
  have ex (p : Rim k q × D) : φ (incl sub p) ∈ range i :=
    (test _).mpr p.2.property
  choose a ha using ex
  have ra (x : Z) : x ∈ range a ↔ i x ∈ range φ := by
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(ha p).symm⟩
    rintro ⟨p,hp⟩
    have hd := (test p).mp ⟨x,hp.symm⟩
    exact ⟨(p.1,⟨_,hd⟩),hi.injective ((ha _).trans hp)⟩
  refine ⟨a,⟨hi.of_comp_iff.mp ?_,?_⟩,ha,ra⟩
  · rw [show i ∘ a = φ ∘ incl sub from funext ha]
    have hi : IsEmbedding (Set.inclusion sub) := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    exact hφ.isEmbedding.comp (IsEmbedding.id.prodMap
      hi)
  · rw [show range a = i ⁻¹' range φ by ext;exact ra _]
    exact hφ.isOpen_range.preimage hi.continuous

theorem squareClosed [T2Space X] (hφ : Continuous φ) (hs : s < R) :
    ∃ U : Set X, IsClosed U ∧ φ '' {p | p.2.val ∈ square s} ⊆ U ∧
      ∀ t, s < t → U ⊆ φ '' {p | p.2.val ∈ square t} := by
  let T := Icc (-s) s ×ˢ Icc (-s) s
  have cp : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have := isCompact_iff_compactSpace.mp cp
  have := HandleBlock.compactDirections k q
  have sub {t} (h : s < t) : T ⊆ square t :=
    fun _ hz => ⟨(abs_le.mpr hz.1).trans_lt h,(abs_le.mpr hz.2).trans_lt h⟩
  have h : Continuous (incl (k := k) (q := q) (sub hs)) := by unfold incl;fun_prop
  refine ⟨_,(isCompact_range (hφ.comp h)).isClosed,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have ht : p.2.val ∈ T := ⟨abs_le.mp hp.1.le,abs_le.mp hp.2.le⟩
    exact ⟨(p.1,⟨_,ht⟩),rfl⟩
  · rintro t ht _ ⟨p,rfl⟩
    exact ⟨incl (sub hs) p,sub ht p.2.property,rfl⟩

variable {g : ℝ → ℝ} {A K : Set X}

/-- Apply the planar change inside the chart and the identity elsewhere.
The closed support lies strictly inside any larger rounding zone. -/
theorem globalChange [T2Space X] (hφ : IsOpenEmbedding φ)
    (hA : ∀ p, φ p ∈ A ↔ p.2.val ∈ angle R)
    (hK : ∀ p, φ p ∈ K ↔ p.2.val ∈ rounded g R)
    (hsub : A ⊆ K) (hnew : K \ A ⊆ φ '' {p | p.2.val ∈ square s})
    (hs : s < R) (f : angle R ≃ₜ rounded g R)
    (hf : ∀ z, z.val ∉ square s → (f z).val = z.val) :
    ∃ (e : A ≃ₜ K) (U : Set X), IsClosed U ∧
      (∀ t, s < t → U ⊆ φ '' {p | p.2.val ∈ square t}) ∧
      (∀ x : A, x.val ∉ U → (e x).val = x.val) ∧
      ∀ (x : A) (p : Rim k q × angle R), x.val = φ (incl (fun _ h => h.1) p) →
        (e x).val = φ (p.1,⟨(f p.2).val,(f p.2).property.1⟩) := by
  have subA : angle R ⊆ square R := fun _ h => h.1
  have subK : rounded g R ⊆ square R := fun _ h => h.1
  obtain ⟨a,ha,ea,ra⟩ := restrictSquare hφ (show IsEmbedding (Subtype.val : A → X) from .subtypeVal) subA
    (by rw [Subtype.range_val];exact hA)
  obtain ⟨b,hb,eb,rb⟩ := restrictSquare hφ (show IsEmbedding (Subtype.val : K → X) from .subtypeVal) subK
    (by rw [Subtype.range_val];exact hK)
  obtain ⟨U,hu,sm,big⟩ := squareClosed hφ.continuous hs
  let E := (Homeomorph.refl (Rim k q)).prodCongr f
  have re (y : K) : y ∈ range (b ∘ E) ↔ y.val ∈ range φ := by
    rw [range_comp,E.surjective.range_eq,image_univ];exact rb y
  have out (x : X) (hx : x ∉ range φ) :
      x ∈ range (Subtype.val : A → X) ↔ x ∈ range (Subtype.val : K → X) := by
    rw [Subtype.range_val,Subtype.range_val]
    refine ⟨@hsub x,fun h => Classical.byContradiction fun hn => hx ?_⟩
    exact image_subset_range _ _ (hnew ⟨h,hn⟩)
  have agree (p : Rim k q × angle R) (h : (a p).val ∉ U) :
      (b (E p)).val = (a p).val := by
    rw [ea,eb]
    have hn : p.2.val ∉ square s := fun hz => h (sm ⟨incl subA p,hz,(ea p).symm⟩)
    exact congrArg φ (Prod.ext rfl (Subtype.ext (hf p.2 hn)))
  have back (p : Rim k q × angle R) (h : (b (E p)).val ∉ U) :
      (a p).val = (b (E p)).val := by
    have hm : (b (E p)).val ∈ A :=
      Classical.byContradiction fun hn => h (sm (hnew ⟨(b (E p)).property,hn⟩))
    rw [eb] at hm
    let z : angle R := ⟨(f p.2).val,(hA _).mp hm⟩
    have hz : z.val ∉ square s := fun hz => h (sm ⟨incl subK (E p),hz,(eb _).symm⟩)
    have he : z = p.2 := f.injective (Subtype.ext (hf z hz))
    rw [ea,eb]
    exact congrArg φ (Prod.ext rfl (Subtype.ext (congrArg (Subtype.val : angle R → _) he.symm)))
  obtain ⟨e,he,ef⟩ := SmoothHandle.Gluing.glue
    (show IsEmbedding (Subtype.val : A → X) from .subtypeVal) (show IsEmbedding (Subtype.val : K → X) from .subtypeVal) ha
    (hb.comp E.isOpenEmbedding) hu ((big R hs).trans (image_subset_range _ _))
    ra re out agree back
  refine ⟨e,U,hu,big,ef,?_⟩
  intro x p hx
  rw [show x = a p from Subtype.ext (hx.trans (ea p).symm),he]
  exact eb (E p)
end Shell


namespace Shell
open Corners
variable {n k q : ℕ} {W Y : Body.{u} (n+1)} {K : Set Y.X}
  {i : W.X → Y.X} {j : Handle k q → Y.X} {a : Wall k q → W.X}

def inducedPlots (Y : Body.{u} n) (K : Set Y.X) : Plots K :=
  fun s f x => charts Y.smooth s (Subtype.val ∘ f) x

/-- The collar compression must also preserve the inverse plot test. -/
def Absorption (Y : Body.{u} n) (K B : Set Y.X) :=
  ∃ e : K ≃ₜ Y.X, Preserves (inducedPlots Y K) (charts Y.smooth) e ∧
    ∀ x : K, x.val ∈ B → e x = x.val

theorem squareProduct {Z : Type*} [TopologicalSpace Z] {P : Plots Z} {l : Z → Y.X}
    {R : ℝ} {φ : Rim k q × square R → Y.X}
    (hφ : openProduct (seamPlots k q (square R)) (charts Y.smooth) φ)
    (hl : IsEmbedding l) (pl : Preserves P (charts Y.smooth) l)
    {D : Set HandleData.Plane} (sub : D ⊆ square R)
    (test : ∀ p, φ p ∈ range l ↔ p.2.val ∈ D) :
    ∃ b : Rim k q × D → Z, openProduct (seamPlots k q D) P b ∧
      ∀ p, l (b p) = φ (incl sub p) := by
  obtain ⟨b,hb,eb,_⟩ := restrictSquare hφ.1 hl sub test
  refine ⟨b,⟨hb,?_⟩,eb⟩
  intro _ m s g t _
  refine Iff.trans ?_ (pl _ m s (b ∘ g) t rfl).symm
  rw [← Function.comp_assoc,show l ∘ b = φ ∘ incl sub from funext eb]
  exact hφ.2 _ m s (incl sub ∘ g) t rfl

/-- Local signed collars before any modification, inside any specified open
neighborhood of an interior wall point. -/
def WallWindows (W Y : Body.{u} (n+1)) (a : Wall k q → W.X)
    (i : W.X → Y.X) (j : Handle k q → Y.X) : Prop :=
  ∀ z : Wall k q, ‖z.2.val‖ < 1 → ∀ N : Set Y.X, IsOpen N → i (a z) ∈ N →
  ∃ (U : Set (Wall k q)) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
    U ⊆ {p | ‖p.2.val‖ < 1} ∧
    ∃ (b : HandleData.Band U r → Y.X)
      (l : U × Ico (0 : ℝ) r → W.X) (h : U × Ico (0 : ℝ) r → Handle k q),
      openProduct (bandPlots U r) (charts Y.smooth) b ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (charts W.smooth) l ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (handlePlots k q) h ∧
      range b ⊆ N ∩ (range i ∪ range j) ∧
      (∀ p, p.2.val = 0 → l p = a p.1.val ∧ h p = wall p.1.val) ∧
      ∀ p t, p.2.val = t.val → b (p.1,t) = i (l p) ∧
        ∀ s, s.val = -t.val → b (p.1,s) = j (h p)

theorem transferWindow (win : WallWindows W Y a i j)
    (P : Pushout W Y a) (e : K ≃ₜ Y.X)
    (pe : Preserves (inducedPlots Y K) (charts Y.smooth) e)
    (N : Set Y.X) (ho : IsOpen N) (sub : range i ∪ range j ⊆ K)
    (ei : ∀ x, i x ∈ N → P.old x = e ⟨i x,sub (.inl (mem_range_self x))⟩)
    (ej : ∀ x, j x ∈ N → P.block x = e ⟨j x,sub (.inr (mem_range_self x))⟩)
    (z : Wall k q) (hz : ‖z.2.val‖ < 1) (hn : i (a z) ∈ N) : signedPatch P z := by
  obtain ⟨U,r,hu,hz,hr,hs,b,l,h,hb,hl,hh,hn,h0,eq⟩ := win z hz N ho hn
  let c : HandleData.Band U r → K := fun p => ⟨b p,sub (hn (mem_range_self p)).2⟩
  have oc : IsOpenEmbedding c := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hb.1.isEmbedding,?_⟩
    rw [show range c = Subtype.val ⁻¹' range b by
      ext x
      exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩]
    exact hb.1.isOpen_range.preimage continuous_subtype_val
  refine ⟨U,r,hu,hz,hr,hs,e ∘ c,l,h,⟨e.isOpenEmbedding.comp oc,Preserves.comp pe hb.2⟩,
    hl,hh,h0,?_⟩
  intro p t ht
  obtain ⟨el,eh⟩ := eq p t ht
  constructor
  · rw [ei _ (el ▸ (hn (mem_range_self (p.1,t))).1)]
    exact congrArg e (Subtype.ext el)
  intro s hst
  have es := eh s hst
  rw [ej _ (es ▸ (hn (mem_range_self (p.1,s))).1)]
  exact congrArg e (Subtype.ext es)

theorem unchanged {X : Type*} [TopologicalSpace X] {P : Plots X}
    {l m : X → Y.X} (hl : IsEmbedding l) (hm : IsEmbedding m)
    (pl : Preserves P (charts Y.smooth) l) (e : K ≃ₜ Y.X)
    (pe : Preserves (inducedPlots Y K) (charts Y.smooth) e)
    {N : Set Y.X} (ho : IsOpen N) (sub : ∀ x, l x ∈ K)
    (eq : ∀ x, l x ∈ N → m x = e ⟨l x,sub x⟩)
    (x : X) (hx : l x ∈ N) : matchesAt P (charts Y.smooth) m x := by
  intro _ s f t ht
  let u := fun z => (e.symm (m (f z))).val
  have he (h : ContinuousAt f t) : l ∘ f =ᶠ[𝓝 t] u := by
    filter_upwards [(hl.continuous.continuousAt.comp h).preimage_mem_nhds
      (ho.mem_nhds (show l (f t) ∈ N by rwa [ht]))] with z hz
    simp only [u,eq _ hz,Homeomorph.symm_apply_apply,Function.comp_apply]
  have hp : charts Y.smooth s u t ↔ charts Y.smooth s (m ∘ f) t :=
    (pe.inv _ _ s (m ∘ f) t rfl).symm
  refine (pl _ _ s f t rfl).trans ?_
  constructor
  · exact fun h => hp.mp ((DGlue.chartsCongr _ (he (hl.isInducing.continuousAt_iff.mpr h.1))).mp h)
  exact fun h => (DGlue.chartsCongr _ (he (hm.isInducing.continuousAt_iff.mpr h.1))).mpr (hp.mpr h)

set_option maxHeartbeats 800000 in
theorem assemble (cw : CompactSpace W.X) (foot : framed W a)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (pi : Preserves (charts W.smooth) (charts Y.smooth) i)
    (pj : Preserves (handlePlots k q) (charts Y.smooth) j)
    (meet : ∀ x p, i x = j p ↔ ∃ z, a z = x ∧ wall z = p)
    (win : WallWindows W Y a i j)
    {B : Set W.X} (absorb : Absorption Y K (i '' B))
    {R s : ℝ} {g : ℝ → ℝ} (hs : 0 < s) (hr : s < R) (hg : ContDiff ℝ ∞ g)
    {f : angle R ≃ₜ rounded g R} {φ : Rim k q × square R → Y.X}
    (hf : ∀ p, p.val ∉ square s → (f p).val = p.val)
    (hφ : openProduct (seamPlots k q (square R)) (charts Y.smooth) φ)
    (sub : range i ∪ range j ⊆ K)
    (diff : K \ (range i ∪ range j) ⊆ φ '' {p | p.2.val ∈ square s})
    (test : ∀ p, (φ p ∈ range i ↔ 0 ≤ p.2.val.1) ∧
          (φ p ∈ range j ↔ p.2.val.1 ≤ 0 ∧ 0 ≤ p.2.val.2) ∧
          (φ p ∈ K ↔ p.2.val ∈ rounded g R) ∧
          (p.2.val = (0,0) → φ p = j (wall (rim p.1))) ∧
          (∀ z, φ p = j z → (z ∈ freeFace k q ↔ p.2.val.2 = 0)) ∧
          (∀ x, φ p = i x → (x ∈ boundary W.smooth ↔ p.2.val.1 = 0)) ∧
          φ p ∉ i '' B) :
    ∃ T : Attachment W Y a, Disjoint (T.old '' B) T.rounding.zone ∧ i '' B = T.old '' B := by
  have := Y.smooth.topologicalManifold.hausdorff
  let A := range i ∪ range j
  have ha (p) : φ p ∈ A ↔ p.2.val ∈ angle R := by
    rw [show A = range i ∪ range j from rfl,mem_union,(test p).1,(test p).2.1]
    refine ⟨fun h => ⟨p.2.property,h.imp_right And.right⟩,?_⟩
    rintro ⟨_,h|h⟩
    · exact .inl h
    exact (le_total 0 p.2.val.1).imp_right fun h' => ⟨h',h⟩
  have hk (p) := (test p).2.2.1
  obtain ⟨e,U,hU,small,fixed,onChart⟩ := globalChange hφ.1 ha hk sub diff hr f hf
  obtain ⟨t,hst,htr⟩ := exists_between hr
  obtain ⟨b,pb,fb⟩ := absorb
  obtain ⟨P,ep,eq⟩ := pushSharp (W := W) (Y := Y) cw hi hj meet (e.trans b)
  have sl : leftHalf R ⊆ square R := fun _ h => h.1
  have sr : quadrant R ⊆ square R := fun _ h => h.1
  have sk : rounded g R ⊆ square R := fun _ h => h.1
  obtain ⟨l,hl,el⟩ := squareProduct hφ hi pi sl (fun p =>
    (test p).1.trans (and_iff_right p.2.property).symm)
  obtain ⟨r,hrr,er⟩ := squareProduct hφ hj pj sr (fun p =>
    (test p).2.1.trans (and_iff_right p.2.property).symm)
  have pv : Preserves (inducedPlots Y K) (charts Y.smooth) Subtype.val :=
    fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨c,hc,ec⟩ := squareProduct hφ IsEmbedding.subtypeVal pv sk
    (by rw [Subtype.range_val];exact hk)
  have matchChart (x : A) (p : Rim k q × angle R)
      (hx : x.val = φ (incl (fun _ h => h.1) p)) :
      (e.trans b) x = b (c (p.1,f p.2)) :=
    congrArg b (Subtype.ext ((onChart x p hx).trans (ec (p.1,f p.2)).symm))
  let D : Rounding P := {
    radius := R
    support := t
    pos := hs.trans hst
    small := htr
    graph := g
    smooth := hg
    domain := rounded g R
    shape := rfl
    change := f
    fixed := fun p hp => hf p (fun h => hp ⟨h.1.trans hst,h.2.trans hst⟩)
    chart := b ∘ c
    product := product_comp ⟨b.isOpenEmbedding,pb⟩ hc
    left := l
    right := r
    leftProduct := hl
    rightProduct := hrr
    leftFace := fun p => (test _).2.2.2.2.2.1 _ (el p).symm
    rightWall := by
      intro p
      have hw : r p ∈ range wall ↔ j (r p) ∈ range i := by
        constructor
        · rintro ⟨z,hz⟩
          exact ⟨_,(meet _ _).mpr ⟨z,rfl,hz⟩⟩
        rintro ⟨x,hx⟩
        obtain ⟨z,_,hz⟩ := (meet _ _).mp hx
        exact ⟨z,hz⟩
      rw [hw,er,(test _).1]
      exact ⟨fun h => le_antisymm p.2.property.2.1 h,fun h => h.ge⟩
    rightFree := fun p => (test _).2.2.2.2.1 _ (er p).symm
    center := fun p hp => hj.injective ((er p).trans ((test _).2.2.2.1 hp))
    oldChart := fun p => (ep _).trans (matchChart _
      (p.1,⟨_,p.2.property.1,Or.inl p.2.property.2⟩) (el p))
    blockChart := fun p => (eq _).trans (matchChart _
      (p.1,⟨_,p.2.property.1,Or.inr p.2.property.2.2⟩) (er p)) }
  have zone (x : A) (hx : x.val ∈ φ '' {p | p.2.val ∈ square t}) :
      (e.trans b) x ∈ D.zone := by
    obtain ⟨p,hp,hy⟩ := hx
    let v : angle R := ⟨_,(ha p).mp (hy.symm ▸ x.property)⟩
    refine ⟨(p.1,f v),?_,(matchChart x (p.1,v) hy.symm).symm⟩
    change (f.symm (f v)).val ∈ square t
    rw [Homeomorph.symm_apply_apply];exact hp
  have outside (x : A) (hx : (e.trans b) x ∉ D.zone) : x.val ∉ U :=
    fun h => hx (zone x (small t hst h))
  have ei (x) (h : i x ∈ Uᶜ) : P.old x = b ⟨i x,sub (.inl (mem_range_self x))⟩ :=
    (ep x).trans (congrArg b (Subtype.ext (fixed _ h)))
  have ej (x) (h : j x ∈ Uᶜ) : P.block x = b ⟨j x,sub (.inr (mem_range_self x))⟩ :=
    (eq x).trans (congrArg b (Subtype.ext (fixed _ h)))
  have keep (x) (hx : x ∈ B) : P.old x = i x := by
    have hn : i x ∈ Uᶜ := by
      intro h
      obtain ⟨p,_,hy⟩ := small t hst h
      exact (test p).2.2.2.2.2.2 ⟨x,hx,hy.symm⟩
    exact (ei x hn).trans (fb _ ⟨x,hx,rfl⟩)
  have prot : Disjoint (P.old '' B) D.zone := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨p,_,hp⟩
    have hy : b (c p) = P.old x := hp
    let y : K := ⟨i x,sub (.inl (mem_range_self x))⟩
    have he : c p = y := b.injective ((hy.trans (keep x hx)).trans (fb y ⟨x,hx,rfl⟩).symm)
    exact (test (incl sk p)).2.2.2.2.2.2 ⟨x,hx,(congrArg Subtype.val he.symm).trans (ec p)⟩
  refine ⟨⟨P,foot,D,?_,?_,?_⟩,prot,Set.EqOn.image_eq (show EqOn i P.old B from
    fun x hx => (keep x hx).symm)⟩
  · intro x hx _
    rw [ep] at hx
    exact unchanged hi P.oldEmb pi b pb hU.isOpen_compl
      (fun z => sub (.inl (mem_range_self z))) ei x (outside _ hx)
  · intro x hx _
    rw [eq] at hx
    exact unchanged hj P.blockEmb pj b pb hU.isOpen_compl
      (fun z => sub (.inr (mem_range_self z))) ej x (outside _ hx)
  · intro z hz
    rw [ep] at hz
    apply transferWindow win P b pb _ hU.isOpen_compl sub ei ej z _ (outside _ hz)
    apply lt_of_le_of_ne z.2.property
    intro h
    let u : Rim k q := (z.1,⟨_,h⟩)
    let p : Rim k q × square R := (u,⟨(0,0),by
      constructor <;> simp [hs.trans hr]⟩)
    apply hz
    apply zone
    refine ⟨p,?_,((test p).2.2.2.1 rfl).trans ((meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
    constructor <;> simp [p,hs.trans hst]
end Shell

namespace Shell
variable {k q d : ℕ} {r w : ℝ} {U : Set (Wall k q)} {L M : Closed.{u} d}
  {W Y : Body.{u} (d+1)}

abbrev HalfBand (U : Set (Wall k q)) (r : ℝ) := U × Ico (0:ℝ) r

def halfPlots (U : Set (Wall k q)) (r : ℝ) : Plots (HalfBand U r) :=
  ambient (fun p => (p.1.val.1.val,p.1.val.2.val,p.2.val))

def sideBand (σ : ℝ) (hσ : σ^2 = 1) (p : HalfBand U r) : HandleData.Band U r :=
  (p.1,⟨σ*p.2.val,by
    rcases sq_eq_one_iff.mp hσ with h|h <;> rw [h] <;>
      constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

theorem halfProduct {X : Type*} [TopologicalSpace X] {P : Plots X}
    {i : X → Y.X} {b : HandleData.Band U r → Y.X}
    (hi : IsEmbedding i) (pi : Preserves P (charts Y.smooth) i)
    (hb : openProduct (bandPlots U r) (charts Y.smooth) b)
    (σ : ℝ) (hσ : σ^2 = 1)
    (test : ∀ p, b p ∈ range i ↔ 0 ≤ σ*p.2.val) :
    ∃ l : HalfBand U r → X, openProduct (halfPlots U r) P l ∧
      ∀ p, i (l p) = b (sideBand σ hσ p) := by
  have cancel (v : ℝ) : σ*(σ*v) = v := by rw [← mul_assoc,← sq,hσ,one_mul]
  have ex (p : HalfBand U r) : b (sideBand σ hσ p) ∈ range i := by
    apply (test _).mpr
    change 0 ≤ σ*(σ*p.2.val)
    rw [cancel];exact p.2.property.1
  choose l el using ex
  have eq : i ∘ l = b ∘ sideBand σ hσ := funext el
  refine ⟨l,⟨⟨hi.of_comp_iff.mp ?_,?_⟩,?_⟩,el⟩
  · rw [eq]
    apply hb.1.isEmbedding.comp
    let undo := fun p : HandleData.Band U r => (p.1,σ*p.2.val)
    apply IsEmbedding.of_comp (show Continuous (sideBand (U := U) (r := r) σ hσ) by
      unfold sideBand;fun_prop) (show Continuous undo by unfold undo;fun_prop)
    rw [show undo ∘ sideBand σ hσ = Prod.map id Subtype.val by
      funext p;exact Prod.ext rfl (cancel p.2.val)]
    exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  · have ra : range l = i ⁻¹' range b := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨_,(el p).symm⟩
      rintro ⟨p,hp⟩
      have ht := (test p).mp ⟨x,hp.symm⟩
      have hu : σ*p.2.val < r := by
        rcases sq_eq_one_iff.mp hσ with h|h <;> rw [h] <;>
          linarith [p.2.property.1,p.2.property.2]
      let z : HalfBand U r := (p.1,⟨_,ht,hu⟩)
      have ez : sideBand σ hσ z = p := Prod.ext rfl (Subtype.ext (cancel p.2.val))
      exact ⟨z,hi.injective ((el z).trans ((congrArg b ez).trans hp))⟩
    rw [ra];exact hb.1.isOpen_range.preimage hi.continuous
  intro p n s g x _
  refine Iff.trans ?_ (pi _ n s (l ∘ g) x rfl).symm
  rw [← Function.comp_assoc,eq]
  refine Iff.trans ?_ (hb.2 _ n s (sideBand σ hσ ∘ g) x rfl)
  let F := fun z : V k × V q × ℝ => (z.1,z.2.1,σ*z.2.2)
  have cf : ContDiff ℝ ∞ F := by unfold F;fun_prop
  let v := fun t => ((g t).1.val.1.val,(g t).1.val.2.val,(g t).2.val)
  change Germ v x ↔ Germ (fun t => F (v t)) x
  exact ⟨fun h => h.map cf,fun h => (h.map cf).congr (Eventually.of_forall fun t =>
    Prod.ext rfl (Prod.ext rfl (cancel (g t).2.val)))⟩

theorem bandProduct (A : Framing L k q) (hu : IsOpen U)
    (hs : U ⊆ {p | ‖p.2.val‖ < 1}) (hr : r < w) :
    ∃ b : HandleData.Band U r → L.X × Ioo (-w) w,
      openProduct (bandPlots U r) (pair (charts L.smooth) (ambient Subtype.val)) b ∧
      ∀ p, (b p).1 = A.a p.1.val ∧ (b p).2.val = -p.2.val := by
  let l := A.a ∘ (Subtype.val : U → Wall k q)
  have ol : IsOpenEmbedding l := by
    refine ⟨A.emb.comp IsEmbedding.subtypeVal,?_⟩
    obtain ⟨V,hV,eV⟩ := A.emb.isInducing.isOpen_iff.mp hu
    rw [show range l = V ∩ A.a '' {p | ‖p.2.val‖ < 1} by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨show p.val ∈ A.a ⁻¹' V from eV.symm ▸ p.property,⟨_,hs p.property,rfl⟩⟩
      rintro ⟨hx,p,_,rfl⟩
      exact ⟨⟨p,by rw [← eV];exact hx⟩,rfl⟩]
    exact hV.inter (openImage A)
  let m : Ioo (-r) r → Ioo (-w) w := fun t =>
    ⟨-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have om : IsOpenEmbedding m := by
    constructor
    · apply IsEmbedding.of_comp (show Continuous m by unfold m;fun_prop)
        (show Continuous (fun z : Ioo (-w) w => -z.val) by fun_prop)
      rw [show (fun z : Ioo (-w) w => -z.val) ∘ m = Subtype.val by funext t;exact neg_neg _]
      exact IsEmbedding.subtypeVal
    rw [show range m = Subtype.val ⁻¹' Ioo (-r) r by
      ext t
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨by change -r < -v.val;linarith [v.property.2],
          by change -v.val < r;linarith [v.property.1]⟩
      intro h
      change t.val ∈ Ioo (-r) r at h
      exact ⟨⟨-t.val,by constructor <;> linarith [h.1,h.2]⟩,Subtype.ext (neg_neg _)⟩]
    exact isOpen_Ioo.preimage continuous_subtype_val
  refine ⟨Prod.map l m,⟨ol.prodMap om,?_⟩,fun _ => ⟨rfl,rfl⟩⟩
  intro p n s g x _
  let v := fun t => (g t).1.val
  have h := A.smooth _ n s v x rfl
  constructor
  · intro H
    have hg : Germ (fun t => ((g t).1.val.1.val,(g t).1.val.2.val,(g t).2.val)) x := H
    exact ⟨h.mp (hg.map (G := fun z => (z.1,z.2.1)) (by fun_prop)),
      hg.map (G := fun z => -z.2.2) (by fun_prop)⟩
  rintro ⟨hl,hm⟩
  have h1 : Germ (fun t => ((v t).1.val,(v t).2.val)) x := h.mpr hl
  have h2 : Germ (fun t => -(g t).2.val) x := hm
  apply ((h1.pair h2).map (G := fun z => (z.1.1,z.1.2,-z.2)) (by fun_prop)).congr
  exact Eventually.of_forall fun t => Prod.ext rfl (Prod.ext rfl (neg_neg _))

theorem findBand (A : Framing L k q) (hw : 0 < w)
    (z : Wall k q) (hz : ‖z.2.val‖ < 1) {O : Set (L.X × Ioo (-w) w)}
    (ho : IsOpen O) (hm : (A.a z,⟨0,neg_neg_of_pos hw,hw⟩) ∈ O) :
    ∃ (U : Set (Wall k q)) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
      U ⊆ {p | ‖p.2.val‖ < 1} ∧
      ∃ b : HandleData.Band U r → L.X × Ioo (-w) w,
        openProduct (bandPlots U r) (pair (charts L.smooth) (ambient Subtype.val)) b ∧
        ∀ p, (b p).1 = A.a p.1.val ∧ (b p).2.val = -p.2.val ∧ b p ∈ O := by
  obtain ⟨V,T,hV,hv,hT,ht,h⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hm)
  obtain ⟨S,hS,es⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hT
  have h0 : (0:ℝ) ∈ S := by rw [← es] at ht;exact ht
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds h0)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hw hδ)
  let U := A.a ⁻¹' V ∩ {p | ‖p.2.val‖ < 1}
  have hu : IsOpen U := (hV.preimage A.emb.continuous).inter
    (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨b,hb,eb⟩ := bandProduct A hu inter_subset_right (lt_min_iff.mp hr').1
  refine ⟨U,r,hu,⟨hv,hz⟩,hr,inter_subset_right,b,hb,fun p => ⟨(eb p).1,(eb p).2,h ?_⟩⟩
  refine ⟨(eb p).1.symm ▸ p.1.property.1,?_⟩
  rw [← es]
  apply hd
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,(eb p).2,abs_neg]
  exact (abs_lt.mpr p.2.property).trans (lt_min_iff.mp hr').2

variable {a : Framing L k q} {b c : ℝ} {C : Cobordism L M}
  {F : Face W L} {D : Collared C} {i : W.X → Y.X} {j : C.W.X → Y.X}

theorem wallWindows (G : Gluing a b C)
    (J : Joined (Y := Y) F D i j) (hD : D.left = incomingCollar G)
    (hc : 0 < c) (hc1 : c < 1) (hcb : c < b) (E : W.X ≃ₜ W.X)
    (pi : Preserves (charts W.smooth) (charts Y.smooth) (i ∘ E))
    (pj : Preserves (handlePlots k q) (charts Y.smooth)
      (j ∘ G.inside ∘ smallBlock hc hc1 hcb))
    (meet : ∀ x p, i (E x) = j (G.inside (smallBlock hc hc1 hcb p)) ↔
      ∃ z, F.map (a.a z) = x ∧ wall z = p) :
    WallWindows W Y (F.map ∘ a.a) (i ∘ E) (j ∘ G.inside ∘ smallBlock hc hc1 hcb) := by
  let block := j ∘ G.inside ∘ smallBlock hc hc1 hcb
  have emb := J.2.1.comp (small_embedding G hc hc1 hcb).1
  have old := J.1.comp E.isEmbedding
  obtain ⟨A,_,_,ha,_,_⟩ := small_attachment G hc hc1 hcb
  obtain ⟨U,w,hw,_,e,he,_,_,ee,tests⟩ := join_tests G J hD hc hc1 hcb
  obtain ⟨P,_⟩ := rounded_profile hc hc1 hcb zero_lt_one
  let zero : Ioo (-w) w := ⟨0,neg_neg_of_pos hw,hw⟩
  have baseEq (p : Wall k q) : e ((A 1).a p,zero) = block (wall p) := by
    let v : ShortDepth := ⟨0,le_rfl,by norm_num⟩
    have h : enter G ((A 1).a p,v) = C.incoming.map ((A 1).a p) := (incomingCollar G).base _
    exact (ee ((A 1).a p,v) hw).trans (congrArg j (h.trans (ha p).symm))
  let l := fun x : L.X × Ioo (-w) w => line c (invariant G (C.incoming.map x.1))
  have cl : Continuous l := by
    have h := (inv_cont G).comp ((collarBaseEmbedding G.ends.left).continuous.comp
      (continuous_fst (Y := Ioo (-w) w)))
    exact continuous_const.sub (h.div_const _)
  intro z hz N ho hn
  let O := e ⁻¹' N ∩ {p | -1+2*p.2.val < l p}
  have op : IsOpen O := (ho.preimage he.1.continuous).inter (isOpen_lt (by fun_prop) cl)
  have hm : ((A 1).a z,zero) ∈ O := by
    constructor
    · change e _ ∈ N
      rw [baseEq]
      exact Set.mem_of_eq_of_mem (show block (wall z) = _ from ((meet _ _).mpr ⟨z,rfl,rfl⟩).symm) hn
    change -1+2*(0:ℝ) < line c (invariant G (C.incoming.map ((A 1).a z)))
    rw [← ha, mul_zero, add_zero]
    let y := G.inside (smallBlock hc hc1 hcb (wall z))
    have hy : G.height y = -1 := by unfold y;rw [ha,low_height]
    have heq : G.height y ≠ line c (invariant G y) :=
      fun e => hz.ne ((free_test G hc hc1 hcb (wall z)).mpr e)
    exact hy ▸ lt_of_le_of_ne ((block_test G hc hc1 hcb y).mp (mem_range_self (wall z))) heq
  obtain ⟨V,r,hv,hz,hr,hs,b',hb,eb⟩ := findBand (A 1) hw z hz op hm
  let g := e ∘ b'
  have hg := product_comp he hb
  have ti (p) : g p ∈ range (i ∘ E) ↔ 0 ≤ 1*p.2.val := by
    rw [range_comp,E.surjective.range_eq,image_univ,one_mul]
    exact (tests P (b' p)).1.trans (by rw [(eb p).2.1,neg_nonpos])
  have tj (p) : g p ∈ range block ↔ 0 ≤ (-1)*p.2.val := by
    refine (tests P (b' p)).2.1.trans ?_
    have hl : -1+2*(b' p).2.val ≤ l (b' p) := (show -1+2*(b' p).2.val < l _ from
      (eb p).2.2.2).le
    rw [and_iff_left hl,(eb p).2.1,neg_one_mul]
  obtain ⟨left,hl,el⟩ := halfProduct old pi hg 1 (by norm_num) ti
  obtain ⟨right,hr',er⟩ := halfProduct emb pj hg (-1) (by norm_num) tj
  refine ⟨V,r,hv,hz,hr,hs,g,left,right,hg,hl,hr',?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    refine ⟨(eb p).2.2.1,?_⟩
    rcases le_total 0 p.2.val with h|h
    · exact .inl ((ti p).mpr (by simpa))
    exact .inr ((tj p).mpr (by simpa))
  · intro p hp
    have h0 (t : Ioo (-r) r) (h : t.val = 0) : g (p.1,t) = block (wall p.1.val) := by
      have e0 : b' (p.1,t) = ((A 1).a p.1.val,zero) :=
        Prod.ext (eb _).1 (Subtype.ext ((eb _).2.1.trans (by simp [h,zero])))
      exact (congrArg e e0).trans (baseEq _)
    refine ⟨old.injective (((el p).trans (h0 _ ?_)).trans
      ((meet _ _).mpr ⟨p.1.val,rfl,rfl⟩).symm),emb.injective ((er p).trans (h0 _ ?_))⟩ <;>
      simp [hp]
  intro p t ht
  constructor
  · refine Eq.trans ?_ (el p).symm
    exact congrArg g (Prod.ext rfl (Subtype.ext (by change t.val = 1*p.2.val;linarith)))
  intro s h
  refine Eq.trans ?_ (er p).symm
  exact congrArg g (Prod.ext rfl (Subtype.ext (by change s.val = -1*p.2.val;linarith)))

end Shell

open JointTopology.TraceMorse.Shell

theorem fit_of_absorption
    (absorb : ∀ {d k q : ℕ} {W Y : Body.{u} (d+1)} {L M : Closed.{u} d}
      {F : Face W L} {a : Framing L k q} {b : ℝ} {C : Cobordism L M} (G : Gluing a b C)
      {D : Collared C} {i : W.X → Y.X} {j : C.W.X → Y.X},
      CompactSpace W.X → Joined (Y := Y) F D i j → D.left = incomingCollar G →
      Preserves (charts C.W.smooth) (charts Y.smooth) j → ∀ P : Profile b,
      Absorption Y (range i ∪ j '' lower G P) (i '' (boundary W.smooth \ range F.map))) :
    FitContracts.fitType.{u} := by
  intro d k q W L cw F A
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hc1 : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨Y,M,C,G,D,i,j,E,_,hd,hh,J,foot,hE,fix,hi,hj,pi,pj,pc,meet⟩ :=
    fitPieces cw F A hc hc1 hc1
  have win := wallWindows G J hd hc hc1 hc1 E pi pj meet
  obtain ⟨P,R,s,g,hs,hr,hg,f,φ,hf,hφ,sub,diff,test⟩ := cornerChart G J hd hc hc1 hc1
  let B := boundary W.smooth \ range F.map
  have eq : (i ∘ E) '' B = i '' B := Set.EqOn.image_eq fix
  have er : range (i ∘ E) = range i := by rw [range_comp,E.surjective.range_eq,image_univ]
  have ab := absorb G cw J hd pc P
  rw [← eq] at ab
  obtain ⟨T,dis,et⟩ := assemble cw foot hi hj pi pj meet win ab hs hr hg hf hφ
    (by rw [er];exact sub) (by rw [er];exact diff) (by
      intro p
      rw [er,eq]
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := test p
      exact ⟨h1,h2,h3,h4,h5,fun x hx => (hE x).symm.trans (h6 _ hx),h7⟩)
  exact ⟨Y,T,M,C,D,_,i,j,dis,hh,J,eq.symm.trans et⟩

namespace Shell
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {a : Framing L k q} {b : ℝ} {C : Cobordism L M}
  {i : W.X → Y.X} {j : C.W.X → Y.X} {G : Gluing a b C} {P : Profile b}

structure Bridge (F : Face W L) (G : Gluing a b C) (P : Profile b)
    (Y : Body.{u} (d+1)) (i : W.X → Y.X) (j : C.W.X → Y.X) where
  D : Collared C
  join : Joined (Y := Y) F D i j
  plots : Preserves (charts C.W.smooth) (charts Y.smooth) j
  compact : CompactSpace W.X
  w : ℝ
  δ : ℝ
  pos : 0 < δ
  width : 2*δ < w
  axis : 2*δ < P.val 0
  e : L.X × Ioo (-w) w → Y.X
  prod : openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Y.smooth) e
  plus : ∀ p, 0 ≤ p.2.val → ∃ v : ShortDepth, v.val = p.2.val ∧ e p = j (enter G (p.1,v))
  neg : ∀ p, p.2.val < 0 → e p ∈ range i ∧ e p ∉ range j
  safe : ∀ p, e p ∉ i '' (boundary W.smooth \ range F.map)

namespace Bridge
variable (B : Bridge F G P Y i j)
local notation "Panel" => L.X × Ioo (-B.w) B.w

theorem wide : 0 < B.w := by linarith [B.pos,B.width]

theorem zero (x : L.X) :
    B.e (x,⟨0,neg_neg_of_pos B.wide,B.wide⟩) = j (C.incoming.map x) := by
  obtain ⟨v,hv,he⟩ := B.plus (x,⟨0,neg_neg_of_pos B.wide,B.wide⟩) le_rfl
  rw [he,show v = ⟨0,le_rfl,by norm_num⟩ from Subtype.ext hv]
  exact congrArg j ((incomingCollar G).base _)

def signedRead (p : Panel) :=
  (-1+2*p.2.val - base G P (C.incoming.map p.1)) / (1-base G P (C.incoming.map p.1))

theorem signed_cont : Continuous B.signedRead := by
  have hc := (base_cont G P).comp ((collarBaseEmbedding G.ends.left).continuous.comp
    (continuous_fst (Y := Ioo (-B.w) B.w)))
  exact ((continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))).sub hc).div (continuous_const.sub hc)
    (fun p => (sub_pos.mpr (base_bounds G P _).2).ne')

theorem entered_read (p : Panel) (v : ShortDepth) (hv : v.val = p.2.val) :
    read G P (enter G (p.1,v)) = B.signedRead p := by
  rw [read,(enter_spec G _).1,base,(enter_spec G _).2.1]
  simp only [signedRead,base,hv]

open Classical in
def coord (y : Y.X) : ℝ :=
  if h : y ∈ range j then max (-2*B.δ) (read G P h.choose)
  else if h : y ∈ range B.e then max (-2*B.δ) (B.signedRead h.choose)
  else -2*B.δ

theorem coord_j (x : C.W.X) : B.coord (j x) = max (-2*B.δ) (read G P x) := by
  have h : j x ∈ range j := mem_range_self x
  rw [coord,dite_eq_left h,B.join.2.1.injective h.choose_spec]

theorem coord_e (p : Panel) : B.coord (B.e p) = max (-2*B.δ) (B.signedRead p) := by
  rcases lt_or_ge p.2.val 0 with h|h
  · have he : B.e p ∈ range B.e := mem_range_self p
    rw [coord,dite_eq_right (B.neg p h).2,dite_eq_left he,B.prod.1.injective he.choose_spec]
  obtain ⟨v,hv,he⟩ := B.plus p h
  rw [he,B.coord_j,B.entered_read p v hv]

theorem chart_cases (y : Y.X) :
    (y ∈ range j ∧ y ∉ range i) ∨ y ∈ range B.e ∨ (y ∉ range j ∧ y ∉ range B.e) := by
  by_cases he : y ∈ range B.e
  · exact .inr (.inl he)
  by_cases hj : y ∈ range j
  · refine .inl ⟨hj,?_⟩
    rintro ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := hj
    obtain ⟨u,_,hu⟩ := (B.join.2.2.2.1 _ _).mp hz.symm
    exact he ⟨_,(B.zero u).trans ((congrArg j hu).trans hz)⟩
  exact .inr (.inr ⟨hj,he⟩)

include B in theorem j_nhds {x : Y.X} (h : x ∉ range i) : range j ∈ 𝓝 x := by
  have := B.compact
  have := Y.smooth.topologicalManifold.hausdorff
  filter_upwards [(isCompact_range B.join.1.continuous).isClosed.isOpen_compl.mem_nhds h] with y hy
  exact (show y ∈ range i ∪ range j from B.join.2.2.1.symm ▸ mem_univ _).resolve_left hy

theorem coord_cont : Continuous B.coord := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases B.chart_cases y with ⟨⟨x,rfl⟩,h⟩|⟨p,rfl⟩|⟨hj,he⟩
  · apply (B.join.2.1.isInducing.continuousAt_iff' (B.j_nhds h)).mp
    rw [show B.coord ∘ j = _ from funext B.coord_j]
    exact (continuous_const.max (read_cont G P)).continuousAt
  · apply B.prod.1.continuousAt_iff.mp
    rw [show B.coord ∘ B.e = _ from funext B.coord_e]
    exact (continuous_const.max B.signed_cont).continuousAt
  have := Y.smooth.topologicalManifold.hausdorff
  have := L.closed.1
  have := C.compact
  let u : L.X × Icc (-2*B.δ) 0 → Panel := fun p =>
    (p.1,⟨p.2.val,by linarith [p.2.property.1,B.width],by linarith [p.2.property.2,B.wide]⟩)
  have cu : Continuous (B.e ∘ u) := B.prod.1.continuous.comp (by unfold u;fun_prop)
  have hn : y ∉ range (B.e ∘ u) := fun ⟨p,hp⟩ => he ⟨_,hp⟩
  apply (continuousAt_const (y := -2*B.δ)).congr
  filter_upwards [(isCompact_range cu).isClosed.isOpen_compl.mem_nhds hn,
    (isCompact_range B.join.2.1.continuous).isClosed.isOpen_compl.mem_nhds hj] with z hz hj'
  by_cases hm : z ∈ range B.e
  · obtain ⟨p,rfl⟩ := hm
    have ht : p.2.val < 0 := lt_of_not_ge fun h => by
      obtain ⟨v,_,h⟩ := B.plus p h
      exact hj' ⟨_,h.symm⟩
    have hh : p.2.val < -2*B.δ := lt_of_not_ge fun h => hz ⟨(p.1,⟨_,h,ht.le⟩),rfl⟩
    rw [B.coord_e]
    symm
    apply max_eq_left
    rw [signedRead,div_le_iff₀ (sub_pos.mpr (base_bounds G P _).2)]
    nlinarith [(base_bounds G P (C.incoming.map p.1)).1,B.pos]
  rw [coord,dite_eq_right hj',dite_eq_right hm]


def strip := slab B.coord (-B.δ) 1
def upper (G : Gluing a b C) (x : C.W.X) := travel G x finish

open Classical in
def landing (y : Y.X) : C.W.X :=
  if h : y ∈ range j then upper G h.choose
  else if h : y ∈ range B.e then upper G (C.incoming.map h.choose.1)
  else G.inside G.critical.choose

theorem land_j (x : C.W.X) : B.landing (j x) = upper G x := by
  have h : j x ∈ range j := mem_range_self x
  rw [landing,dite_eq_left h,B.join.2.1.injective h.choose_spec]

theorem active_j {x : C.W.X} (hx : j x ∈ B.strip) :
    B.coord (j x) = read G P x ∧ Can (invariant G x) (G.height x) finish.val := by
  have hl : -B.δ ≤ B.coord (j x) := hx.1
  rw [B.coord_j] at hl ⊢
  have h := (le_max_iff.mp hl).resolve_left (by linarith [B.pos])
  refine ⟨max_eq_right (by linarith [B.pos]),?_⟩
  rcases (inv_bounds G x).1.eq_or_lt with hz|hz
  · rw [read,le_div_iff₀ (sub_pos.mpr (base_bounds G P _).2),base,← hz] at h
    exact .inr ⟨true,show 0 < G.height x by nlinarith [B.axis,B.pos,P.axis],
      show (0:ℝ) < 1 by norm_num⟩
  exact .inl hz

theorem active_e {p : Panel} (hp : B.e p ∈ B.strip) :
    B.coord (B.e p) = B.signedRead p ∧ 0 < invariant G (C.incoming.map p.1) := by
  have hl : -B.δ ≤ B.coord (B.e p) := hp.1
  rw [B.coord_e] at hl ⊢
  have h := (le_max_iff.mp hl).resolve_left (by linarith [B.pos])
  refine ⟨max_eq_right (by linarith [B.pos]),?_⟩
  rcases (inv_bounds G (C.incoming.map p.1)).1.eq_or_lt with hz|hz
  · have ht : -1+2*p.2.val < 0 := by
      rcases lt_or_ge p.2.val 0 with h|h
      · linarith
      obtain ⟨v,hv,_⟩ := B.plus p h
      linarith [v.property.2]
    rw [signedRead,le_div_iff₀ (sub_pos.mpr (base_bounds G P _).2),base,← hz] at h
    nlinarith [B.axis,B.pos,P.axis]
  exact hz

theorem land_e {p : Panel} (hp : B.e p ∈ B.strip) :
    B.landing (B.e p) = upper G (C.incoming.map p.1) := by
  rcases lt_or_ge p.2.val 0 with h|h
  · have he : B.e p ∈ range B.e := mem_range_self p
    rw [landing,dite_eq_right (B.neg p h).2,dite_eq_left he,B.prod.1.injective he.choose_spec]
  obtain ⟨v,hv,he⟩ := B.plus p h
  have h0 := (B.active_e hp).2
  rw [he,B.land_j]
  exact (travel_laws G _ (lowTime v) (.inl h0)).2.2.1 _ (.inl h0)

theorem cases_strip {y : Y.X} (h : y ∈ B.strip) :
    (∃ x, j x = y ∧ y ∉ range i) ∨ ∃ p, B.e p = y := by
  rcases B.chart_cases y with ⟨⟨x,hx⟩,hn⟩|he|⟨hj,he⟩
  · exact .inl ⟨x,hx,hn⟩
  · exact .inr he
  have hh : -B.δ ≤ B.coord y := h.1
  rw [coord,dite_eq_right hj,dite_eq_right he] at hh
  linarith [B.pos]

theorem upper_props (x : C.W.X) (h : Can (invariant G x) (G.height x) finish.val) :
    G.height (upper G x) = 1 ∧ base G P (upper G x) = base G P x ∧
    travel G (upper G x) ⟨_,quadratic_bounds G x⟩ = x := by
  obtain ⟨hh,hi,ht,hs⟩ := travel_laws G x finish h
  refine ⟨hh,congrArg P.val hi,(ht _ ?_).trans (hs _ rfl)⟩
  exact h.imp_right fun ⟨u,hx,_⟩ => ⟨u,hx,hx⟩

theorem landing_high {y : Y.X} (hy : y ∈ B.strip) : G.height (B.landing y) = 1 := by
  rcases B.cases_strip hy with ⟨x,rfl,_⟩|⟨p,rfl⟩
  · rw [B.land_j]; exact (upper_props (P := P) x (B.active_j hy).2).1
  rw [B.land_e hy]
  exact (upper_props (P := P) _ (.inl (B.active_e hy).2)).1

def raw (y : Y.X) := write G P (B.landing y) (B.coord y)

theorem raw_j {x : C.W.X} (hx : j x ∈ B.strip) : B.raw (j x) = G.height x := by
  obtain ⟨he,hc⟩ := B.active_j hx
  rw [raw,write,B.land_j,(upper_props (P := P) x hc).2.1,he,read,
    div_mul_cancel₀ _ (sub_pos.mpr (base_bounds G P _).2).ne',add_sub_cancel]

theorem raw_e {p : Panel} (hp : B.e p ∈ B.strip) : B.raw (B.e p) = -1+2*p.2.val := by
  obtain ⟨he,hc⟩ := B.active_e hp
  rw [raw,write,B.land_e hp,(upper_props (P := P) _ (.inl hc)).2.1,he,signedRead,
    div_mul_cancel₀ _ (sub_pos.mpr (base_bounds G P _).2).ne',add_sub_cancel]

theorem upper_continuous {x : C.W.X} (h : Can (invariant G x) (G.height x) finish.val) :
    ContinuousAt (upper G) x := by
  have hh := h
  obtain ⟨c,hc,h⟩ := C.W.smooth.smoothStructure.property.1.1 x
  have ht := c.map_source h
  have hy : charts C.W.smooth _ c.symm (c x) := by
    apply (DGlue.testChart C.W.smooth hc _ _ _ (c.map_target ht)).mpr
    exact ⟨c.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      (c.open_target.eventually_mem ht).mono fun _ hu => congrArg Subtype.val (c.right_inv hu).symm⟩
  have H : Can (invariant G (c.symm (c x))) (G.height (c.symm (c x))) finish.val := by
    rw [c.left_inv h]
    exact hh
  have hct := (travel_plot G (l := fun _ => finish) hy (germ_const _) H).1.comp (c.continuousAt h)
  apply hct.congr
  filter_upwards [c.open_source.eventually_mem h] with w hw
  exact congrArg (fun u => travel G u finish) (c.left_inv hw)


theorem liftAt {X Z T : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace T]
    {f : X → Z} (hf : IsEmbedding f) {g : T → Z} {t : T} (hg : ContinuousAt g t)
    (hr : range f ∈ 𝓝 (g t)) :
    ∃ v : T → X, ContinuousAt v t ∧ f ∘ v =ᶠ[𝓝 t] g := by
  classical
  have h : ∀ᶠ u in 𝓝 t, g u ∈ range f := hg.preimage_mem_nhds hr
  let v u := if e : g u ∈ range f then e.choose else h.self_of_nhds.choose
  have e : f ∘ v =ᶠ[𝓝 t] g := by
    filter_upwards [h] with u hu
    exact (congrArg f (show v u = hu.choose from dite_eq_left hu)).trans hu.choose_spec
  exact ⟨v,hf.isInducing.continuousAt_iff.mpr (hg.congr e.symm),e⟩

theorem landing_cont : Continuous (B.landing ∘ (Subtype.val : B.strip → Y.X)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hy : ContinuousAt (Subtype.val : B.strip → Y.X) y := continuousAt_subtype_val
  rcases B.cases_strip y.property with ⟨x,hx,h⟩|he
  · obtain ⟨v,hv,ev⟩ := liftAt B.join.2.1 hy (B.j_nhds h)
    have hm : j (v y) ∈ B.strip := Set.mem_of_eq_of_mem ev.eq_of_nhds y.property
    apply ((upper_continuous (B.active_j hm).2).comp hv).congr
    filter_upwards [ev] with z hz
    exact (B.land_j _).symm.trans (congrArg B.landing hz)
  obtain ⟨v,hv,ev⟩ := liftAt B.prod.1.isEmbedding hy (B.prod.1.isOpen_range.mem_nhds he)
  have hm (z : B.strip) (h : B.e (v z) = z.val) : B.e (v z) ∈ B.strip := h.symm ▸ z.property
  have hp := (B.active_e (hm y ev.eq_of_nhds)).2
  apply ((upper_continuous (G := G) (.inl hp)).comp (f := fun z => C.incoming.map (v z).1)
    ((collarBaseEmbedding G.ends.left).continuous.continuousAt.comp (f := fun z => (v z).1) hv.fst)).congr
  filter_upwards [ev] with z hz
  exact (B.land_e (hm z hz)).symm.trans (congrArg B.landing hz)

theorem raw_back {y : Y.X} (hy : y ∈ B.strip) (h : -1 ≤ B.raw y) :
    ∃ x, j x = y ∧ G.height x = B.raw y := by
  rcases B.cases_strip hy with ⟨x,rfl,_⟩|⟨p,rfl⟩
  · exact ⟨x,rfl,(B.raw_j hy).symm⟩
  obtain ⟨v,hv,he⟩ := B.plus p (by linarith [B.raw_e hy])
  exact ⟨_,he.symm,by rw [(enter_spec G _).1,B.raw_e hy];dsimp;rw [hv]⟩

theorem recover_j {x : C.W.X} (hx : j x ∈ B.strip) :
    travel G (B.landing (j x)) ⟨_,quadratic_bounds G x⟩ = x := by
  rw [B.land_j]
  exact (upper_props (P := P) _ (B.active_j hx).2).2.2

theorem recover_e {p : Panel} (hp : B.e p ∈ B.strip) :
    travel G (B.landing (B.e p)) Quadratic.start = C.incoming.map p.1 := by
  rw [B.land_e hp]
  have h : Quadratic.start = (⟨_,quadratic_bounds G (C.incoming.map p.1)⟩ : Time) :=
    Subtype.ext (low_height G _).symm
  rw [h]
  exact (upper_props (P := P) _ (.inl (B.active_e hp).2)).2.2

theorem unique {y z : Y.X} (hy : y ∈ B.strip) (hz : z ∈ B.strip)
    (hu : B.landing y = B.landing z) (ht : B.coord y = B.coord z) : y = z := by
  have eq : B.raw y = B.raw z := by rw [raw,hu,ht];rfl
  rcases le_or_gt (-1) (B.raw y) with h|h
  · obtain ⟨x,rfl,hx⟩ := B.raw_back hy h
    obtain ⟨v,rfl,hv⟩ := B.raw_back hz (h.trans_eq eq)
    have hm : (⟨_,quadratic_bounds G x⟩ : Time) = ⟨_,quadratic_bounds G v⟩ :=
      Subtype.ext (hx.trans (eq.trans hv.symm))
    have e := B.recover_j hy
    rw [hu,hm,B.recover_j hz] at e
    exact congrArg j e.symm
  rcases B.cases_strip hy with ⟨x,rfl,_⟩|⟨p,rfl⟩
  · exact (h.not_ge ((quadratic_bounds G x).1.trans_eq (B.raw_j hy).symm)).elim
  rcases B.cases_strip hz with ⟨x,rfl,_⟩|⟨q,rfl⟩
  · exact (h.not_ge ((quadratic_bounds G x).1.trans_eq ((B.raw_j hz).symm.trans eq.symm))).elim
  have e := B.recover_e hy
  rw [hu,B.recover_e hz] at e
  exact congrArg B.e (Prod.ext ((collarBaseEmbedding G.ends.left).injective e.symm)
    (Subtype.ext (by linarith [B.raw_e hy,B.raw_e hz])))

theorem onto (x : C.W.X) (hx : G.height x = 1) (t : Icc (-B.δ) 1) :
    ∃ y ∈ B.strip, B.landing y = x ∧ B.coord y = t.val := by
  let h := write G P x t.val
  have lo := (base_bounds G P x).1
  have hi := (base_bounds G P x).2
  have dh : -1-2*B.δ ≤ h := by
    unfold h write
    nlinarith [B.pos,t.property.1]
  have uh : h ≤ 1 := by unfold h write; nlinarith [t.property.2]
  have he : (h-base G P x)/(1-base G P x) = t.val := by
    unfold h write
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ (sub_pos.mpr hi).ne']
  have mx : max (-2*B.δ) t.val = t.val := max_eq_right (by linarith [B.pos,t.property.1])
  have axis : invariant G x = 0 → 0 < h := by
    intro h0
    unfold h write
    have ha : base G P x = P.val 0 := by rw [base,h0]
    nlinarith [B.axis,t.property.1,B.pos,P.axis]
  have hc : Can (invariant G x) (G.height x) finish.val :=
    .inr ⟨true,show 0 < G.height x by rw [hx];norm_num,show (0:ℝ) < 1 by norm_num⟩
  have undo (m : Time) (hm : Can (invariant G x) (G.height x) m.val) :
      upper G (travel G x m) = x := by
    obtain ⟨_,_,ht,hs⟩ := travel_laws G x m hm
    exact (ht _ hc).trans (hs _ hx)
  rcases le_or_gt (-1) h with hh|hh
  · let m : Time := ⟨h,hh,uh⟩
    have hm : Can (invariant G x) (G.height x) m.val := by
      rcases (inv_bounds G x).1.eq_or_lt with e|e
      · exact .inr ⟨true,show 0 < G.height x by rw [hx];norm_num,axis e.symm⟩
      exact .inl e
    obtain ⟨hf,hi',_⟩ := travel_laws G x m hm
    have eq : B.coord (j (travel G x m)) = t.val := by
      have hb : base G P (travel G x m) = base G P x := congrArg P.val hi'
      rw [B.coord_j,read,hb,hf]
      exact (congrArg (max (-2*B.δ)) he).trans mx
    exact ⟨_,show j (travel G x m) ∈ B.strip by
      change B.coord _ ∈ Icc _ _
      rw [eq];exact t.property,(B.land_j _).trans (undo m hm),eq⟩
  have hin : 0 < invariant G x :=
    lt_of_le_of_ne (inv_bounds G x).1 (fun he => by linarith [axis he.symm])
  obtain ⟨hf,hi',_⟩ := travel_laws G x Quadratic.start (.inl hin)
  obtain ⟨z,hz⟩ := show travel G x Quadratic.start ∈ range C.incoming.map by
    rw [← quadratic_low G];exact hf
  let p : Panel := (z,⟨(h+1)/2,by constructor <;> linarith [B.pos,B.width]⟩)
  have hb : base G P (C.incoming.map z) = base G P x := by
    rw [hz];exact congrArg P.val hi'
  have eq : B.coord (B.e p) = t.val := by
    rw [B.coord_e,signedRead]
    simp only [p,hb,show -1+2*((h+1)/2) = h by ring,he,mx]
  have hm : B.e p ∈ B.strip := by
    change B.coord _ ∈ Icc _ _
    rw [eq];exact t.property
  refine ⟨_,hm,?_,eq⟩
  rw [B.land_e hm]
  change upper G (C.incoming.map z) = x
  rw [hz];exact undo _ (.inl hin)

variable {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {t : s}

theorem normalize_plot {x : s → C.W.X} {h : s → ℝ}
    (hx : charts C.W.smooth s x t) (hh : Germ h t) :
    Germ (fun u => (h u-base G P (x u))/(1-base G P (x u))) t := by
  let V := {p : ℝ × ℝ | p.2 < 1}
  have ho : IsOpen V := isOpen_lt continuous_snd continuous_const
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1-p.2)/(1-p.2)) V :=
    (contDiffOn_fst.sub contDiffOn_snd).div (contDiffOn_const.sub contDiffOn_snd)
      (fun _ h => (sub_pos.mpr h).ne')
  exact (hh.pair (base_plot G P hx)).comp ho (base_bounds G P _).2 hf

theorem strip_plots {y : s → Y.X} (hy : ∀ u, y u ∈ B.strip) (cy : ContinuousAt y t) :
    charts Y.smooth s y t ↔ charts C.W.smooth s (B.landing ∘ y) t ∧
      Germ (B.coord ∘ y) t := by
  have rawPlot (h : charts C.W.smooth s (B.landing ∘ y) t) (ht : Germ (B.coord ∘ y) t) :
      Germ (B.raw ∘ y) t :=
    ((base_plot G P h).pair ht).map (G := fun z => z.1+z.2*(1-z.1)) (by fun_prop)
  rcases B.cases_strip (hy t) with ⟨_,_,hn⟩|he
  · obtain ⟨v,_,ev⟩ := liftAt B.join.2.1 cy (B.j_nhds hn)
    have hv (u) (h : (j ∘ v) u = y u) : j (v u) ∈ B.strip := Set.mem_of_eq_of_mem h (hy u)
    have E : B.landing ∘ y =ᶠ[𝓝 t] upper G ∘ v :=
      ev.mono fun u h => (congrArg B.landing h.symm).trans (B.land_j _)
    have T : B.coord ∘ y =ᶠ[𝓝 t] read G P ∘ v :=
      ev.mono fun u h => (congrArg B.coord h.symm).trans (B.active_j (hv u h)).1
    have hvt := hv t ev.eq_of_nhds
    refine ((DGlue.chartsCongr _ ev).symm.trans (B.plots _ n s v t rfl).symm).trans ?_
    constructor
    · intro h
      exact ⟨(DGlue.chartsCongr _ E).mpr (travel_plot G (l := fun _ => finish) h (germ_const _)
        (B.active_j hvt).2),(read_plot G P h).congr T.symm⟩
    rintro ⟨h,ht⟩
    let m : s → Time := fun u => ⟨_,quadratic_bounds G (v u)⟩
    have hm : Germ (fun u => (m u).val) t :=
      (rawPlot h ht).congr (ev.mono fun u h => (congrArg B.raw h.symm).trans (B.raw_j (hv u h)))
    have hc : Can (invariant G (B.landing (y t))) (G.height (B.landing (y t))) (m t).val := by
      rw [show B.landing (y t) = upper G (v t) from E.eq_of_nhds]
      obtain ⟨hf,hr,_⟩ := travel_laws G _ finish (B.active_j hvt).2
      rw [upper,hr,hf]
      exact (B.active_j hvt).2.imp_right fun ⟨u,h1,h2⟩ => ⟨u,h2,h1⟩
    refine (DGlue.chartsCongr _ ?_).mp (travel_plot G (l := m) h hm hc)
    filter_upwards [ev] with u hu
    exact (congrArg (fun z => travel G (B.landing z) (m u)) hu.symm).trans (B.recover_j (hv u hu))
  obtain ⟨v,_,ev⟩ := liftAt B.prod.1.isEmbedding cy (B.prod.1.isOpen_range.mem_nhds he)
  let x := C.incoming.map ∘ Prod.fst ∘ v
  have hv (u) (h : (B.e ∘ v) u = y u) : B.e (v u) ∈ B.strip := Set.mem_of_eq_of_mem h (hy u)
  have E : B.landing ∘ y =ᶠ[𝓝 t] upper G ∘ x :=
    ev.mono fun u h => (congrArg B.landing h.symm).trans (B.land_e (hv u h))
  have T : B.coord ∘ y =ᶠ[𝓝 t] B.signedRead ∘ v :=
    ev.mono fun u h => (congrArg B.coord h.symm).trans (B.active_e (hv u h)).1
  have hvt := hv t ev.eq_of_nhds
  have h0 : 0 < invariant G (x t) := (B.active_e hvt).2
  have hbase : charts L.smooth s (Prod.fst ∘ v) t ↔ charts C.W.smooth s x t :=
    collar_plot G.ends.left _
  refine ((DGlue.chartsCongr _ ev).symm.trans (B.prod.2 _ n s v t rfl).symm).trans ?_
  constructor
  · rintro ⟨hl,ht⟩
    have hx := hbase.mp hl
    have hm : Germ (fun u => (v u).2.val) t := ht
    have hh := hm.map (G := fun z => -1+2*z) (by fun_prop)
    exact ⟨(DGlue.chartsCongr _ E).mpr
      (travel_plot G (l := fun _ => finish) hx (germ_const _) (.inl h0)),
      (normalize_plot (G := G) (P := P) hx hh).congr T.symm⟩
  rintro ⟨h,ht⟩
  have hi : 0 < invariant G (B.landing (y t)) := by
    rw [show B.landing (y t) = upper G (x t) from E.eq_of_nhds,
      upper,(travel_laws G (x t) finish (.inl h0)).2.1]
    exact h0
  refine ⟨hbase.mpr ?_,?_⟩
  · refine (DGlue.chartsCongr _ ?_).mp
      (travel_plot G (l := fun _ => Quadratic.start) h (germ_const _) (.inl hi))
    filter_upwards [ev] with u hu
    exact (congrArg (fun z => travel G (B.landing z) Quadratic.start) hu.symm).trans
      (B.recover_e (hv u hu))
  · change Germ (fun u => (v u).2.val) t
    apply ((rawPlot h ht).map (G := fun z => (z+1)/2) (by fun_prop)).congr
    filter_upwards [ev] with u hu
    have hh := (congrArg B.raw hu.symm).trans (B.raw_e (hv u hu))
    change (B.raw (y u)+1)/2 = _
    rw [hh];ring

theorem band : Nonempty (RegularSlab.Band Y.smooth B.coord (-B.δ) 1
    B.strip (range (j ∘ C.outgoing.map))) := by
  let T := range (j ∘ C.outgoing.map)
  have hm (y : B.strip) : j (B.landing y.val) ∈ T := by
    obtain ⟨z,hz⟩ := show B.landing y.val ∈ range C.outgoing.map by
      rw [← quadratic_high G]
      exact B.landing_high y.property
    exact ⟨z,congrArg j hz⟩
  let k : B.strip → T × Icc (-B.δ) 1 :=
    fun y => (⟨_,hm y⟩,⟨_,y.property⟩)
  have hk : Function.Bijective k := by
    constructor
    · intro y z h
      have h1 : j (B.landing y.val) = j (B.landing z.val) :=
        congrArg (fun p => p.1.val) h
      exact Subtype.ext (B.unique y.property z.property (B.join.2.1.injective h1)
        (congrArg (fun p => p.2.val) h))
    intro p
    obtain ⟨x,hx⟩ := p.1.property
    obtain ⟨y,hy,he,ht⟩ := B.onto _ (top_height G x) p.2
    exact ⟨⟨y,hy⟩,Prod.ext (Subtype.ext ((congrArg j he).trans hx)) (Subtype.ext ht)⟩
  have ck : Continuous k :=
    ((B.join.2.1.continuous.comp B.landing_cont).subtype_mk hm).prodMk
      ((B.coord_cont.comp continuous_subtype_val).subtype_mk _)
  have closed : IsClosed B.strip := isClosed_Icc.preimage B.coord_cont
  have := B.compact
  have := C.compact
  have cy : CompactSpace Y.X := isCompact_univ_iff.mp (B.join.2.2.1 ▸
    (isCompact_range B.join.1.continuous).union (isCompact_range B.join.2.1.continuous))
  have := Y.smooth.topologicalManifold.hausdorff
  have : CompactSpace B.strip := isCompact_iff_compactSpace.mp closed.isCompact
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hk) ck
  have inv (p : T × Icc (-B.δ) 1) : k (E.symm p) = p := E.apply_symm_apply p
  refine ⟨⟨closed,?_,E.symm,fun p => congrArg (fun v => v.2.val) (inv p),?_⟩⟩
  · intro p _ h
    filter_upwards [B.coord_cont.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact fun h' => ⟨hx.le,h'⟩
  intro _ n s g t _
  let y := (Subtype.val : B.strip → Y.X) ∘ E.symm ∘ g
  have eq : (j ∘ B.landing) ∘ y = fun z => (g z).1.val :=
    funext fun z => congrArg (fun p => p.1.val) (inv (g z))
  have et : B.coord ∘ y = fun z => (g z).2.val :=
    funext fun z => congrArg (fun p => p.2.val) (inv (g z))
  have test (h : ContinuousAt y t) :
      charts Y.smooth s y t ↔ charts Y.smooth s (fun z => (g z).1.val) t ∧
        Germ (fun z => (g z).2.val) t := by
    rw [← eq,← et,Function.comp_assoc]
    exact (B.strip_plots (fun z => (E.symm (g z)).property) h).trans
      (and_congr (B.plots _ n s (B.landing ∘ y) t rfl) Iff.rfl)
  constructor
  · rintro ⟨h1,h2⟩
    have c1 : ContinuousAt (Prod.fst ∘ g) t := IsInducing.subtypeVal.continuousAt_iff.mpr h1.1
    have c2 : ContinuousAt (Prod.snd ∘ g) t := ambientContinuous IsEmbedding.subtypeVal h2
    have cg : ContinuousAt g t := c1.prodMk_nhds c2
    exact (test (continuousAt_subtype_val.comp (E.symm.continuous.continuousAt.comp cg))).mpr
      ⟨h1,h2⟩
  intro h
  exact (test h.1).mp h

theorem j_le_zero (x : C.W.X) : B.coord (j x) ≤ 0 ↔ x ∈ lower G P := by
  rw [B.coord_j,max_le_iff,and_iff_right (by linarith [B.pos] : -2*B.δ ≤ 0),
    read,div_le_iff₀ (sub_pos.mpr (base_bounds G P _).2),zero_mul,sub_nonpos]
  rfl

theorem nonpos {y : Y.X} (h : y ∉ range j) : B.coord y ≤ 0 := by
  by_cases hm : y ∈ range B.e
  · obtain ⟨p,rfl⟩ := hm
    have ht : p.2.val < 0 := lt_of_not_ge fun h' => by
      obtain ⟨v,_,hv⟩ := B.plus p h'
      exact h ⟨_,hv.symm⟩
    rw [B.coord_e,max_le_iff,signedRead,div_le_iff₀ (sub_pos.mpr (base_bounds G P _).2)]
    constructor <;> linarith [B.pos,(base_bounds G P (C.incoming.map p.1)).1]
  rw [coord,dite_eq_right h,dite_eq_right hm];linarith [B.pos]

theorem low_set : sublevel B.coord 0 = range i ∪ j '' lower G P := by
  ext y
  change B.coord y ≤ 0 ↔ _
  by_cases h : y ∈ range j
  · obtain ⟨x,rfl⟩ := h
    rw [B.j_le_zero,mem_union,B.join.2.1.injective.mem_set_image]
    refine ⟨Or.inr,?_⟩
    rintro (⟨u,hu⟩|hx)
    · obtain ⟨v,_,hv⟩ := (B.join.2.2.2.1 _ _).mp hu
      change G.height x ≤ _
      rw [← hv,low_height]
      exact (base_bounds G P _).1
    exact hx
  exact iff_of_true (B.nonpos h)
    (Or.inl ((show y ∈ range i ∪ range j from B.join.2.2.1.symm ▸ mem_univ _).resolve_right h))

theorem bounded (y : Y.X) : B.coord y ≤ 1 := by
  by_cases h : y ∈ range j
  · obtain ⟨x,rfl⟩ := h
    rw [B.coord_j,max_le_iff,read,div_le_iff₀ (sub_pos.mpr (base_bounds G P _).2)]
    constructor <;> linarith [B.pos,(quadratic_bounds G x).2]
  exact (B.nonpos h).trans zero_le_one

include B in
theorem absorb : Absorption Y (range i ∪ j '' lower G P)
    (i '' (boundary W.smooth \ range F.map)) := by
  obtain ⟨D⟩ := B.band
  obtain ⟨e,fix,he⟩ := RegularSlab.absorbBand D (neg_lt_zero.mpr B.pos) zero_lt_one
    B.coord_cont (fun _ h => ⟨(neg_nonpos.mpr B.pos.le).trans h.1,h.2⟩)
  let all : sublevel B.coord 1 ≃ₜ Y.X :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y,B.bounded y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  rw [← B.low_set]
  refine ⟨e.trans all,he,?_⟩
  intro x hx
  apply fix
  intro hm
  rcases B.cases_strip hm with ⟨z,hz,_⟩|⟨p,hp⟩
  · exact disjoint_left.mp (joinedShell G F B.join P).2.2.1 hx ⟨z,hz⟩
  exact B.safe p (hp.symm ▸ hx)
end Bridge

theorem absorbJoined (G : Gluing a b C) {D : Collared C}
    (cw : CompactSpace W.X) (J : Joined (Y := Y) F D i j)
    (hD : D.left = incomingCollar G)
    (pj : Preserves (charts C.W.smooth) (charts Y.smooth) j) (P : Profile b) :
    Absorption Y (range i ∪ j '' lower G P) (i '' (boundary W.smooth \ range F.map)) := by
  rcases D with ⟨left,right⟩
  change left = incomingCollar G at hD
  subst left
  obtain ⟨U,w,hw,hr,e,he,hl,hj⟩ := J.2.2.2.2.2.2.2
  obtain ⟨δ,hδ,h⟩ := exists_between (half_pos (lt_min hw P.axis))
  have wδ : 2*δ < w := by linarith [min_le_left w (P.val 0)]
  have aδ : 2*δ < P.val 0 := by linarith [min_le_right w (P.val 0)]
  have neg (p : L.X × Ioo (-w) w) (h : p.2.val < 0) : e p ∈ range i ∧ e p ∉ range j := by
    rw [hl p h.le]
    refine ⟨mem_range_self _,?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,hz,_⟩ := (J.2.2.2.1 _ _).mp hx.symm
    have hm :
      U.j (p.1,⟨-p.2.val,neg_nonneg.mpr h.le,by
        linarith [p.2.property.1,(lt_min_iff.mp hr).1]⟩) ∈ boundary W.smooth := Set.mem_of_eq_of_mem hz.symm (F.incl z).property
    exact (neg_pos.mpr h).ne' ((U.inward _).mp hm)
  apply Bridge.absorb (F := F) (G := G) (P := P) (Y := Y) (i := i) (j := j)
    ⟨_,J,pj,cw,w,δ,hδ,wδ,aδ,e,he,?_,neg,?_⟩
  · intro p hp
    exact ⟨⟨p.2.val,hp,p.2.property.2.trans (lt_min_iff.mp hr).2⟩,rfl,hj p hp⟩
  intro p
  rcases lt_or_ge p.2.val 0 with h|h
  · rw [hl p h.le]
    rintro ⟨x,hx,hx'⟩
    have eq := J.1.injective hx'
    have hb := (U.inward _).mp (Set.mem_of_eq_of_mem eq.symm hx.1)
    exact (neg_pos.mpr h).ne' hb
  rw [hj p h]
  exact disjoint_left.mp (joinedShell G F J P).2.2.1.symm (mem_range_self _)

end Shell

theorem fit : FitContracts.fitType.{u} := by
  apply fit_of_absorption
  intro d k q W Y L M F a b C G D i j cw J hD pj P
  exact Shell.absorbJoined G cw J hD pj P

end JointTopology.TraceMorse
