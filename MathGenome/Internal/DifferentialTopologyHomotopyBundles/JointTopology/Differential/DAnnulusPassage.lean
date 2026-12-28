import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusPassage
import MathGenome.Internal.PointSetTopology.D10Topology.Ch17.BrouwerConvex
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace JointTopology.Bands.Annulus.Planar
open Set Topology Filter

/- A topological version of the planar flow argument. The coordinates
of a smooth flow in a topological plane chart need only be continuous. -/
abbrev unitSeg := Icc (0:ℝ) 1
abbrev lap := Icc (0:ℝ) 2

def clip (b t : ℝ) := max 0 (min b t)
theorem clip_mem {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : clip b t ∈ Icc 0 b :=
  ⟨le_max_left _ _,max_le hb (min_le_left _ _)⟩
theorem clip_id {b t : ℝ} (h : t ∈ Icc 0 b) : clip b t = t :=
  (max_eq_right (le_min (h.1.trans h.2) h.1)).trans (min_eq_right h.2)
@[fun_prop] theorem clip_cont (b : ℝ) : Continuous (clip b) := by unfold clip; fun_prop

theorem constant_exp (f : ℝ → ℂ) (c : Continuous f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, Complex.exp (f t) = Complex.exp (f 0)) : f b = f 0 := by
  let g : C(ℝ,ℂ) := ⟨fun _ => Complex.exp (f 0),continuous_const⟩
  let F : C(ℝ,ℂ) := ⟨f ∘ clip b,c.comp (clip_cont _)⟩
  let G : C(ℝ,ℂ) := ⟨fun _ => f 0,continuous_const⟩
  have e := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := 0) (e₀ := f 0) g rfl (fun _ => Complex.exp_ne_zero _)
  have eq : F = G := e.unique
    ⟨congrArg f (clip_id (left_mem_Icc.mpr hb)),funext fun t => h _ (clip_mem hb t)⟩
    ⟨rfl,rfl⟩
  exact (congrArg f (clip_id (right_mem_Icc.mpr hb))).symm.trans
    (congrArg (fun q : C(ℝ,ℂ) => q b) eq)

/-- A continuous logarithm returning to its initial value along the lap. -/
def Unwinds (f : ℝ → ℂ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ L 2 = L 0 ∧ ∀ x ∈ lap, Complex.exp (L x) = f x

theorem Unwinds.deform {f g : ℝ → ℂ} (hf : Unwinds f) (H : ℝ × ℝ → ℂ)
    (c : Continuous H) (n : ∀ s ∈ unitSeg, ∀ x ∈ lap, H (s,x) ≠ 0)
    (e : ∀ s ∈ unitSeg, H (s,2) = H (s,0))
    (a : ∀ x ∈ lap, H (0,x) = f x) (b : ∀ x ∈ lap, H (1,x) = g x) : Unwinds g := by
  let h : C(ℝ × ℝ,ℂ) := ⟨fun p => H (clip 1 p.1,clip 2 p.2),
    c.comp (((clip_cont _).comp continuous_fst).prodMk ((clip_cont _).comp continuous_snd))⟩
  have hn (p) : h p ≠ 0 := n _ (clip_mem zero_le_one _) _ (clip_mem (by norm_num) _)
  obtain ⟨L,_,E⟩ := (Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (a₀ := (0,0)) h (Complex.exp_log (hn _)) hn).exists
  have eq (s : ℝ) (hs : s ∈ unitSeg) (x : ℝ) (hx : x ∈ lap) :
      Complex.exp (L (s,x)) = H (s,x) := by
    refine (congrFun E (s,x)).trans ?_
    change H (clip 1 s,clip 2 x) = _
    rw [clip_id hs,clip_id hx]
  have s0 : (0:ℝ) ∈ unitSeg := ⟨le_rfl,zero_le_one⟩
  have s1 : (1:ℝ) ∈ unitSeg := ⟨zero_le_one,le_rfl⟩
  have x0 : (0:ℝ) ∈ lap := ⟨le_rfl,by norm_num⟩
  have x2 : (2:ℝ) ∈ lap := ⟨by norm_num,le_rfl⟩
  obtain ⟨M,cM,m,w⟩ := hf
  have k := constant_exp (fun x => L (0,x) - M x) (by fun_prop) (by norm_num : (0:ℝ) ≤ 2)
    (by
      intro x hx
      rw [Complex.exp_sub,Complex.exp_sub,eq 0 s0 x hx,eq 0 s0 0 x0,a _ hx,a _ x0,
        ← w x hx,← w 0 x0,div_self (Complex.exp_ne_zero _),div_self (Complex.exp_ne_zero _)])
  rw [m] at k
  have q := constant_exp (fun s => L (s,2) - L (s,0)) (by fun_prop) zero_le_one
    (by
      intro s hs
      rw [Complex.exp_sub,Complex.exp_sub,eq s hs 2 x2,eq s hs 0 x0,eq 0 s0 2 x2,
        eq 0 s0 0 x0,e s hs,e 0 s0,div_self (n _ hs _ x0),div_self (n _ s0 _ x0)])
  rw [sub_left_inj.mp k,sub_self] at q
  exact ⟨fun x => L (1,x),by fun_prop,sub_eq_zero.mp q,
    fun x hx => (eq 1 s1 x hx).trans (b _ hx)⟩

theorem antipodal {f : ℝ → ℂ} (a : ∀ x ∈ unitSeg, f (x+1) = -f x) :
    ¬ Unwinds f := by
  rintro ⟨L,c,h,e⟩
  have d (x : ℝ) (hx : x ∈ unitSeg) :
      Complex.exp (L (x+1) - L x) = -1 := by
    have k : x ∈ lap := ⟨hx.1,by linarith [hx.2]⟩
    have l : x+1 ∈ lap := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [Complex.exp_sub,e _ l,a x hx,← e x k,neg_div,div_self (Complex.exp_ne_zero _)]
  have q := constant_exp (fun x => L (x+1) - L x) (by fun_prop) zero_le_one
    (fun x hx => (d x hx).trans (d 0 ⟨le_rfl,zero_le_one⟩).symm)
  rw [zero_add,show (1:ℝ)+1 = 2 by norm_num,h] at q
  have t := d 0 ⟨le_rfl,zero_le_one⟩
  have z : L 1 - L 0 = 0 := by
    apply (mul_eq_zero.mp (show (2:ℂ) * (L 1 - L 0) = 0 by linear_combination -q)).resolve_left
    norm_num
  rw [zero_add,z,Complex.exp_zero] at t
  norm_num at t



/-- Local nonsingularity in the form provided by flow boxes. -/
def Regular (F : Action) : Prop :=
  ∀ z, ∃ U ∈ 𝓝 z, ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ U, ∀ t ∈ Ioo 0 ε, F t w ≠ w

variable {F : Action}

theorem short_time (r : Regular F) {K : Set ℂ} (k : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ d ∈ Ioo 0 a, ∀ z ∈ K, F d z ≠ z := by
  let V : Set (ℝ × ℂ) := {p | 0 < p.1 → F p.1 p.2 ≠ p.2}
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ interior V := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    obtain ⟨U,u,ε,h,b⟩ := r z
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (prod_mem_nhds (gt_mem_nhds h) u) (fun p hp h' => b _ hp.2 _ ⟨h',hp.1⟩))
  obtain ⟨U,W,u,_,m,n,l⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior sub
  obtain ⟨d,h,hU⟩ := (Filter.nonempty_of_mem (inter_mem
    (Ioo_mem_nhdsGT ha) (mem_nhdsWithin_of_mem_nhds
      (u.mem_nhds (m (mem_singleton (0:ℝ)))))))
  exact ⟨d,h,fun z hz => (show (d,z) ∈ V from interior_subset (l ⟨hU,n hz⟩)) h.1⟩

/-- A closed path cannot move forward in a nonsingular plane flow if
each short forward chord can also be continued forward without collision. -/
theorem chord_obstruction (r : Regular F) {a : ℝ} (ha : 0 < a) (γ : ℝ → ℂ)
    (c : Continuous γ) (per : ∀ x ∈ unitSeg, γ (x+2) = γ x)
    (forward : ∀ x ∈ lap, ∀ u ∈ unitSeg, ∀ d ∈ Ioo 0 a,
      F (d * (1-u)) (γ (x+u)) ≠ γ x) : False := by
  let disk : ℝ × ℝ → ℂ := fun p => p.1 • γ p.2
  have cd : Continuous disk := continuous_fst.smul (c.comp continuous_snd)
  obtain ⟨d,hd,free⟩ := short_time r
    ((show IsCompact (unitSeg ×ˢ lap) from isCompact_Icc.prod isCompact_Icc).image cd) ha
  have p0 : γ 2 = γ 0 := by simpa using per 0 ⟨le_rfl,zero_le_one⟩
  have z : F d 0 - 0 ≠ 0 := sub_ne_zero.mpr (free 0
    ⟨(0,0),⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,by norm_num⟩⟩,zero_smul _ _⟩)
  have init : Unwinds (fun _ => F d 0 - 0) :=
    ⟨fun _ => Complex.log (F d 0 - 0),continuous_const,rfl,fun _ _ => Complex.exp_log z⟩
  have step : Unwinds (fun x => F d (γ x) - γ x) := by
    apply init.deform (fun p => F d (disk p) - disk p) ((F.continuous continuous_const cd).sub cd)
    · exact fun s hs x hx => sub_ne_zero.mpr (free _ ⟨(s,x),⟨hs,hx⟩,rfl⟩)
    · intro s _; simp [disk,p0]
    · intro x _; simp [disk]
    · intro x _; simp [disk]
  apply antipodal (f := fun x => γ (x+1) - γ x) (fun x hx => by
    rw [add_assoc,show (1:ℝ)+1 = 2 by norm_num,per x hx,neg_sub])
  apply step.deform (fun p => F (d*(1-p.1)) (γ (p.2+p.1)) - γ p.2) (by fun_prop)
  · exact fun u hu x hx => sub_ne_zero.mpr (forward x hx u hu d hd)
  · intro u hu
    dsimp
    rw [add_comm (2:ℝ) u,per u hu,zero_add,p0]
  · intro x _; simp
  · intro x _; simp


/-- A path-connected set which returns after a positive time cannot
have a first positive return. Shear the initial point along a path in
the section during the first half of the journey. -/
theorem no_first_return (r : Regular F) {S : Set ℂ} (c : IsPathConnected S)
    {P : ℝ} (hp : 0 < P) {z : ℂ} (hz : z ∈ S) (he : F P z ∈ S)
    (first : ∀ y ∈ S, ∀ t ∈ Ioo 0 P, F t y ∉ S) : False := by
  obtain ⟨p,inside⟩ := c.joinedIn _ he _ hz
  have mem (t : ℝ) : p.extend t ∈ S := by
    have m : p.extend t ∈ range p := p.extend_range ▸ mem_range_self t
    exact range_subset_iff.mpr inside m
  let G : ℝ → ℂ := fun t => F (P/2*t) (p.extend t)
  have cg : Continuous G := F.continuous (by fun_prop) p.continuous_extend
  have seam : G 2 = G 0 := by
    unfold G
    rw [p.extend_of_one_le (by norm_num : (1:ℝ) ≤ 2),p.extend_zero,div_mul_cancel₀ _ (by norm_num),
      mul_zero,F.map_zero_apply]
  let γ : ℝ → ℂ := fun t => if t ≤ 2 then G t else G (t-2)
  have cγ : Continuous γ := cg.if_le (cg.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (fun t ht => by
      change t = 2 at ht
      subst t; simpa using seam)
  have left (t : ℝ) (h : t ≤ 2) : γ t = G t := by unfold γ; rw [ite_eq_left h]
  have right (t : ℝ) (h : 2 ≤ t) : γ t = G (t-2) := by
    rcases h.eq_or_lt with e|l
    · subst t; rw [left _ le_rfl,sub_self,seam]
    · unfold γ; rw [ite_eq_right l.not_ge]
  apply chord_obstruction r hp γ cγ
  · intro x hx
    rw [right _ (by linarith [hx.1]),left x (by linarith [hx.2]),add_sub_cancel_right]
  intro x hx u hu d hd
  let D := d*(1-u) + P/2*u
  have hD : D ∈ Ioo 0 P := by
    have a := mul_nonneg hd.1.le (sub_nonneg.mpr hu.2)
    have b := mul_nonneg (sub_nonneg.mpr hd.2.le) (sub_nonneg.mpr hu.2)
    unfold D
    rcases hu.1.eq_or_lt with e|l
    · rw [← e]; simpa using hd
    · have k := mul_pos hp l
      constructor <;> nlinarith
  have skip (t : ℝ) (w : ℂ) (hw : w ∈ S) (v : ℝ) (ht : t+u = v) :
      F (d*(1-u)) (G v) ≠ F (P/2*t) w := by
    intro e
    unfold G at e
    rw [← F.map_add,show d*(1-u) + P/2*v = P/2*t + D by unfold D; rw [← ht]; ring,
      F.map_add] at e
    have l : F D (p.extend v) = w := (F.toHomeomorph (P/2*t)).injective e
    exact first _ (mem v) D hD (l.symm ▸ hw)
  rw [left x hx.2]
  rcases le_total (x+u) 2 with l|l
  · rw [left _ l]
    exact skip x _ (mem x) _ rfl
  · rw [right _ l]
    have g : G x = F (P/2*(x-2)) (F P z) := by
      unfold G
      rw [p.extend_of_one_le (by linarith [hu.2] : 1 ≤ x),← F.map_add]
      ring_nf
    rw [g]
    exact skip (x-2) _ he _ (by ring)

/-- No positive return to a compact connected transverse segment,
even if the plane coordinates are merely topological. -/
theorem no_return (r : Regular F) {S : Set ℂ} (c : IsPathConnected S) (k : IsCompact S)
    {a : ℝ} (ha : 0 < a) (short : ∀ z ∈ S, ∀ t ∈ Ioo 0 a, F t z ∉ S)
    (z : ℂ) (hz : z ∈ S) (t : ℝ) (ht : 0 < t) : F t z ∉ S := by
  intro m
  have l : a ≤ t := le_of_not_gt (fun h => short z hz t ⟨ht,h⟩ m)
  let K := (Icc a t ×ˢ S) ∩ (Function.uncurry F) ⁻¹' S
  have hK : IsCompact K := (isCompact_Icc.prod k).inter_right (k.isClosed.preimage F.cont')
  obtain ⟨⟨P,y⟩,⟨⟨hP,hy⟩,h⟩,least⟩ := hK.exists_isMinOn
    ⟨(t,z),⟨⟨l,le_rfl⟩,hz⟩,m⟩ continuous_fst.continuousOn
  refine no_first_return r c (ha.trans_le hP.1) hy h ?_
  intro w hw u hu e
  have b : a ≤ u := le_of_not_gt (fun g => short w hw u ⟨hu.1,g⟩ e)
  exact hu.2.not_ge (least (show (u,w) ∈ K from ⟨⟨⟨b,hu.2.le.trans hP.2⟩,hw⟩,e⟩))

theorem Boxes.regular (b : Boxes F) : Regular F := by
  intro z
  obtain ⟨S,a,p,_,_,h,u⟩ := b z
  refine ⟨_,u,a,p,?_⟩
  rintro w ⟨s,_,hs⟩ t ht e
  apply h _ hs t ht
  rwa [← F.map_add,add_comm,F.map_add,e]

theorem time_unique (r : Regular F) {S : Set ℂ} (c : IsPathConnected S) (k : IsCompact S)
    {a : ℝ} (ha : 0 < a) (short : ∀ z ∈ S, ∀ t ∈ Ioo 0 a, F t z ∉ S)
    {z : ℂ} {t u : ℝ} (ht : F t z ∈ S) (hu : F u z ∈ S) : t = u := by
  have bound {s v : ℝ} (hs : F s z ∈ S) (hv : F v z ∈ S) : v ≤ s := by
    by_contra! h
    apply no_return r c k ha short _ hs (v-s) (sub_pos.mpr h)
    rwa [← F.map_add,sub_add_cancel]
  exact le_antisymm (bound hu ht) (bound ht hu)

/-- Each trajectory is proper. This only uses continuity of the flow
in the plane coordinates, so it survives a topological conjugacy. -/
theorem Boxes.escape (b : Boxes F) (z : ℂ) {K : Set ℂ} (k : IsCompact K) :
    ∃ R : ℝ, ∀ t, F t z ∈ K → |t| ≤ R := by
  apply k.induction_on (p := fun A => ∃ R : ℝ, ∀ t, F t z ∈ A → |t| ≤ R)
  · exact ⟨0,fun _ h => h.elim⟩
  · rintro _ _ sub ⟨R,h⟩
    exact ⟨R,fun t m => h t (sub m)⟩
  · rintro _ _ ⟨R,h⟩ ⟨Q,g⟩
    exact ⟨max R Q,fun t m => m.elim (fun a => le_max_of_le_left (h t a))
      (fun a => le_max_of_le_right (g t a))⟩
  · intro x _
    obtain ⟨S,a,p,c,h,s,m⟩ := b x
    refine ⟨_,mem_nhdsWithin_of_mem_nhds m,?_⟩
    by_cases e : ∃ t, F t z ∈ S
    · obtain ⟨t,ht⟩ := e
      refine ⟨|t|+a,?_⟩
      rintro u ⟨v,hv,g⟩
      rw [← F.map_add] at g
      have l := time_unique b.regular h c p s ht g
      calc
        |u| = |t - v| := by rw [l,add_sub_cancel_left]
        _ ≤ |t| + |v| := abs_sub _ _
        _ ≤ |t| + a := by gcongr
    · refine ⟨0,?_⟩
      rintro u ⟨v,_,g⟩
      exact (e ⟨v+u,by rwa [F.map_add]⟩).elim

theorem clip_fixed {x d : ℝ} (_hx : x ∈ unitSeg) (h : clip 1 (x+d) = x)
    (l : x = 0 → 0 ≤ d) (r : x = 1 → d ≤ 0) : d = 0 := by
  unfold clip at h
  rcases le_total 1 (x+d) with a|a
  · rw [min_eq_left a,max_eq_right zero_le_one] at h
    linarith [r h.symm]
  rw [min_eq_right a] at h
  rcases le_total (x+d) 0 with m|m
  · rw [max_eq_left m] at h
    linarith [l h.symm]
  rw [max_eq_right m] at h
  linarith

/-- The horizontal and vertical crossings can wiggle freely. Only the
relative positions at their ends matter. -/
theorem crossing {g h : ℝ → ℂ} (cg : Continuous g) (ch : Continuous h)
    (l : ∀ s ∈ unitSeg, (g 0).re ≤ (h s).re)
    (r : ∀ s ∈ unitSeg, (h s).re ≤ (g 1).re)
    (lo : ∀ s ∈ unitSeg, (h 0).im ≤ (g s).im)
    (hi : ∀ s ∈ unitSeg, (g s).im ≤ (h 1).im) :
    ∃ t ∈ unitSeg, ∃ s ∈ unitSeg, g t = h s := by
  let A := unitSeg ×ˢ unitSeg
  let f : A → A := fun p =>
    ⟨(clip 1 (p.val.1+((h p.val.2).re-(g p.val.1).re)),
      clip 1 (p.val.2+((g p.val.1).im-(h p.val.2).im))),
      clip_mem zero_le_one _,clip_mem zero_le_one _⟩
  have k : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have c : Convex ℝ A := (convex_Icc _ _).prod (convex_Icc _ _)
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨⟨t,s⟩,ht,hs⟩,e⟩ := D10Topology.Ch17.brouwer_finiteDimensional (ℝ × ℝ) A
    ⟨(0,0),⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩ k c f cf
  change t ∈ unitSeg at ht
  change s ∈ unitSeg at hs
  refine ⟨t,ht,s,hs,Complex.ext ?_ ?_⟩
  · exact (sub_eq_zero.mp (clip_fixed (d := (h s).re-(g t).re) ht
      (congrArg (fun x : A => x.val.1) e)
      (fun a => by rw [a]; exact sub_nonneg.mpr (l _ hs))
      (fun a => by rw [a]; exact sub_nonpos.mpr (r _ hs)))).symm
  · exact sub_eq_zero.mp (clip_fixed (d := (g t).im-(h s).im) hs
      (congrArg (fun x : A => x.val.2) e)
      (fun a => by rw [a]; exact sub_nonneg.mpr (lo _ ht))
      (fun a => by rw [a]; exact sub_nonpos.mpr (hi _ ht)))

/-- If an orbit misses every translate of a spanning path, then
segments starting at z and contained in the strip have bounded duration. -/
private theorem duration (b : Boxes F) (z : ℂ) (h : ℝ → ℂ) (c : Continuous h)
    (a : (h 0).im = 0) (e : (h 1).im = 1)
    (miss : ∀ (t s : ℝ) (n : ℤ), F t z ≠ h s + ((n : ℝ) : ℂ)) :
    ∃ R : ℝ, ∀ T : ℝ, (∀ s ∈ unitSeg, (F (s*T) z).im ∈ unitSeg) → |T| ≤ R := by
  obtain ⟨u,_,hu⟩ := (show IsCompact unitSeg from isCompact_Icc).exists_isMaxOn
    ⟨0,le_rfl,zero_le_one⟩ (show Continuous (fun s => |(h s).re|) by fun_prop).continuousOn
  let M := |(h u).re|
  have bound (s : ℝ) (hs : s ∈ unitSeg) : -M ≤ (h s).re ∧ (h s).re ≤ M :=
    abs_le.mp (hu hs)
  obtain ⟨n,hn⟩ := exists_int_gt (|z.re| + M)
  obtain ⟨R,r⟩ := b.escape z (isCompact_closedBall (0 : ℂ) ((n : ℝ) + M + 1))
  refine ⟨R,fun T inside => r T ?_⟩
  have avoid (g : ℝ → ℝ) (cg : Continuous g)
      (path : ∀ s ∈ unitSeg, (F (g s) z).im ∈ unitSeg) (k : ℤ)
      (left : ∀ s ∈ unitSeg, (F (g 0) z).re ≤ (h s).re + (k : ℝ))
      (right : ∀ s ∈ unitSeg, (h s).re + (k : ℝ) ≤ (F (g 1) z).re) : False := by
    obtain ⟨t,_,s,_,eq⟩ := crossing (g := fun t => F (g t) z)
      (h := fun s => h s + ((k : ℝ) : ℂ)) (by fun_prop) (by fun_prop)
      (by simpa only [Complex.add_re,Complex.ofReal_re] using left)
      (by simpa only [Complex.add_re,Complex.ofReal_re] using right)
      (by intro s hs; simpa [a] using (path s hs).1)
      (by intro s hs; simpa [e] using (path s hs).2)
    exact miss _ _ k eq
  have re : |(F T z).re| ≤ (n : ℝ) + M := by
    rw [abs_le]
    constructor
    · by_contra! bad
      apply avoid (fun s => (1-s)*T) (by fun_prop)
        (fun s hs => inside _ ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩) (-n)
      · intro s hs
        simp only [sub_zero,one_mul,Int.cast_neg]
        linarith [(bound s hs).1]
      · intro s hs
        simp only [sub_self,zero_mul,F.map_zero_apply,Int.cast_neg]
        linarith [(bound s hs).2,neg_le_abs z.re]
    · by_contra! bad
      apply avoid (fun s => s*T) (by fun_prop) inside n
      · intro s hs
        simp only [zero_mul,F.map_zero_apply]
        linarith [(bound s hs).1,le_abs_self z.re]
      · intro s hs
        rw [one_mul]
        linarith [(bound s hs).2]
  have im := inside 1 ⟨zero_le_one,le_rfl⟩
  rw [one_mul] at im
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add re (by rw [abs_of_nonneg im.1]; exact im.2))

private theorem height (ends : Ends F) (w : ℂ) (t : ℝ)
    (h : (w.im ≤ 1/16 ∧ w.im + t ≤ 1/16) ∨
         (15/16 ≤ w.im ∧ 15/16 ≤ w.im + t)) :
    (F t w).im = w.im + t := by
  rw [ends w t h]
  simp

theorem passage : ∀ F : Action, Boxes F → Deck F → Ends F → Bridge F → Passes F := by
  intro F b deck ends bridge z low high
  -- An exterior point flows vertically back to time zero if its
  -- time has the wrong sign.
  have above (t : ℝ) (ht : 1 < (F t z).im) : 0 < t := by
    by_contra! h
    have q := height ends (F t z) (-t) (Or.inr ⟨by linarith,by linarith⟩)
    rw [← F.map_add,neg_add_cancel,F.map_zero_apply] at q
    linarith
  have below (t : ℝ) (ht : (F t z).im < 0) : t < 0 := by
    by_contra! h
    have q := height ends (F t z) (-t) (Or.inl ⟨by linarith,by linarith⟩)
    rw [← F.map_add,neg_add_cancel,F.map_zero_apply] at q
    linarith
  obtain ⟨x,P,_,hp⟩ := bridge
  let h : ℝ → ℂ := fun s => F (s*P) (x : ℂ)
  have a : (h 0).im = 0 := by simp [h]
  have e : (h 1).im = 1 := by simpa [h] using hp
  by_cases meet : ∃ (t s : ℝ) (n : ℤ), F t z = h s + ((n : ℝ) : ℂ)
  · obtain ⟨t,s,n,eq⟩ := meet
    have along (u : ℝ) : (F ((u*P-s*P)+t) z).im = (h u).im := by
      rw [F.map_add,eq,Complex.ofReal_intCast,deck]
      unfold h
      rw [← F.map_add,sub_add_cancel,← Complex.ofReal_intCast]
      simp
    have up := along 1
    have dn := along 0
    rw [e] at up
    rw [a] at dn
    have out (v : ℝ) (hv : (F v z).im = 1) : 1 < (F (1+v) z).im := by
      rw [F.map_add,height ends _ _ (Or.inr ⟨by linarith,by linarith⟩)]
      linarith
    have back (v : ℝ) (hv : (F v z).im = 0) : (F (-1+v) z).im < 0 := by
      rw [F.map_add,height ends _ _ (Or.inl ⟨by linarith,by linarith⟩)]
      linarith
    exact ⟨⟨_,above _ (out _ up),out _ up⟩,⟨_,below _ (back _ dn),back _ dn⟩⟩
  push Not at meet
  obtain ⟨R,r⟩ := duration b z h (by unfold h; fun_prop) a e meet
  obtain ⟨T,hT⟩ := exists_gt (max R 0)
  have pos := (le_max_right _ _).trans_lt hT
  have far := (le_max_left _ _).trans_lt hT
  constructor
  · by_contra! no
    apply far.not_ge
    rw [← abs_of_pos pos]
    apply r
    intro s hs
    have ht := mul_nonneg hs.1 pos.le
    exact ⟨le_of_not_gt (fun l => (below _ l).not_ge ht),
      le_of_not_gt (fun l => l.not_ge (no _ (above _ l)))⟩
  · by_contra! no
    apply far.not_ge
    rw [← abs_of_pos pos,← abs_neg T]
    apply r
    intro s hs
    have ht := mul_nonpos_of_nonneg_of_nonpos hs.1 (neg_nonpos.mpr pos.le)
    exact ⟨le_of_not_gt (fun l => l.not_ge (no _ (below _ l))),
      le_of_not_gt (fun l => (above _ l).not_ge ht)⟩

end JointTopology.Bands.Annulus.Planar
