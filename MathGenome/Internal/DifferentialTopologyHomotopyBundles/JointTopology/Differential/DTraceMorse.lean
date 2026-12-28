import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceEnds
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceFit

/-! Off the two spheres the identification uses the same pair of directions
and normalized radius on both faces. At the rim both endpoint maps are
restrictions of one signed product chart of the quadratic gluing. -/

noncomputable section
namespace JointTopology.TraceMorse
open HandleData SurgeryData QuadraticData Set DualData QuadraticTransport
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}

theorem norm_ray (v : Sphere k) (s : Ioc (0:ℝ) 1) : ‖(ray v s).val‖ = s.val := by
  simp [ray, norm_smul, v.property, Real.norm_eq_abs, abs_of_pos s.property.1]

private theorem polar {p : Disk q} (hp : p.val ≠ 0) :
    ∃ (w : Sphere q) (s : Ioc (0:ℝ) 1), ray w s = p := by
  have h := norm_pos_iff.mpr hp
  refine ⟨⟨‖p.val‖⁻¹ • p.val, ?_⟩, ⟨‖p.val‖, h, p.property⟩, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  · exact Subtype.ext (smul_inv_smul₀ h.ne' p.val)

private theorem ray_inj {v w : Sphere k} {s t : Ioc (0:ℝ) 1}
    (h : ray v s = ray w t) : v = w ∧ s = t := by
  have e : s = t := Subtype.ext (by rw [← norm_ray v s, h, norm_ray])
  subst t
  have hh : s.val • v.val = s.val • w.val := congrArg Subtype.val h
  refine ⟨Subtype.ext ?_, rfl⟩
  simpa only [inv_smul_smul₀ s.property.1.ne'] using congrArg (fun z : V k => s.val⁻¹ • z) hh

private theorem rim_agree (z : complement a) (v : Sphere k) (w : Sphere q)
    (s : Ioc (0:ℝ) 1) (e : a.a (v,ray w s) = z.val) :
    R.keep z = R.insert (w,ray v s) := by
  have hs : s.val = 1 := s.property.2.eq_or_lt.resolve_right fun h =>
    z.property ⟨(v,ray w s), (norm_ray w s).trans_lt h, e⟩
  apply (R.meet _ _).mpr
  refine ⟨(v,w), e.symm.trans (congrArg a.a ?_), ?_⟩
  · exact Prod.ext rfl (Subtype.ext (by simp [ray, rim, hs]))
  · exact Prod.ext rfl (Subtype.ext (by simp [ray, rim, hs]))

private theorem single {x : L.X} {y y' : M.X} (h : Across R x y) (g : Across R x y') :
    y = y' := by
  rcases h with ⟨z,rfl,rfl⟩ | ⟨v,w,s,rfl,rfl⟩
  · rcases g with ⟨u,e,rfl⟩ | ⟨v,w,s,e,rfl⟩
    · exact congrArg R.keep (Subtype.ext e.symm)
    · exact rim_agree z v w s e
  · rcases g with ⟨u,e,rfl⟩ | ⟨v',w',t,e,rfl⟩
    · exact (rim_agree u v w s e.symm).symm
    · obtain ⟨rfl,h⟩ := Prod.mk.inj (a.emb.injective e)
      obtain ⟨rfl,rfl⟩ := ray_inj h
      rfl

private theorem avoids {x : L.X} {y : M.X} (h : Across R x y) : x ∉ attaching a := by
  rintro ⟨p,hp,e⟩
  change p.2.val = 0 at hp
  rcases h with ⟨z,rfl,_⟩ | ⟨v,w,s,rfl,_⟩
  · exact z.property ⟨p, by simp [hp], e⟩
  · rw [a.emb.injective e] at hp
    exact s.property.1.ne (by rw [← norm_ray w s, show (ray w s).val = 0 from hp, norm_zero])

private theorem forward (R : Replacement a M) (x : L.X) :
    x ∉ attaching a ↔ ∃! y, Across R x y := by
  constructor
  · intro h
    suffices ∃ y, Across R x y by
      obtain ⟨y,hy⟩ := this
      exact ⟨y,hy,fun _ g => single g hy⟩
    by_cases hx : x ∈ complement a
    · exact ⟨_, Or.inl ⟨⟨x,hx⟩,rfl,rfl⟩⟩
    obtain ⟨⟨v,p⟩,_,rfl⟩ := not_not.mp (show ¬ x ∉ a.a '' {p | ‖p.2.val‖ < 1} from hx)
    obtain ⟨w,s,rfl⟩ := polar (p := p) (fun e => h ⟨(v,p),e,rfl⟩)
    exact ⟨_,Or.inr ⟨v,w,s,rfl,rfl⟩⟩
  · rintro ⟨_,h,_⟩
    exact avoids h

private theorem flip_across {S : Replacement (exchanged R) L} (hs : Restores R S)
    (x : L.X) (y : M.X) : Across R x y ↔ Across S y x := by
  constructor
  · rintro (⟨z,rfl,rfl⟩ | ⟨v,w,s,rfl,rfl⟩)
    · obtain ⟨h,e⟩ := hs.2 z
      exact Or.inl ⟨⟨_,h⟩,rfl,e⟩
    · exact Or.inr ⟨w,v,s,rfl,congrFun hs.1 _⟩
  · rintro (⟨z,rfl,rfl⟩ | ⟨w,v,s,rfl,rfl⟩)
    · obtain ⟨p,hp⟩ := Surgery.keep_surj R z
      obtain ⟨h,e⟩ := hs.2 p
      exact Or.inl ⟨p,e.symm.trans (congrArg S.keep (Subtype.ext hp)),hp⟩
    · exact Or.inr ⟨v,w,s,(congrFun hs.1 _).symm,rfl⟩

theorem belt_eq (R : Replacement a M) : beltSphere R = attaching (exchanged R) := by
  unfold beltSphere attaching
  change R.insert '' _ = R.insert '' _
  congr 1
  ext p
  exact ⟨fun h => h.1, fun h => ⟨h,p.1.property⟩⟩

theorem bijection : bijectionType.{u} := by
  intro d k q L M a R
  obtain ⟨S,hS⟩ := Surgery.reverseReplacement R
  refine ⟨forward R,fun y => ?_, fun x y h => ⟨avoids h,?_⟩⟩
  · simp_rw [belt_eq, flip_across hS]
    exact forward S y
  · rw [belt_eq]
    exact avoids ((flip_across hS x y).mp h)

private theorem empty_sphere (v : Sphere 0) : False := by
  have h := v.property
  rw [Subsingleton.elim v.val 0, norm_zero] at h
  exact zero_ne_one h

theorem extremes : extremesType.{u} := by
  intro d k q L M a R he n s g h H t
  have out (i : s) : ∃ z : complement a, z.val = g i ∧ R.keep z = h i := by
    rcases H i with e | ⟨v,w,_⟩
    · exact e
    rcases he with rfl | rfl
    · exact (empty_sphere v).elim
    · exact (empty_sphere w).elim
  choose z hz hw using out
  rw [← show Subtype.val ∘ z = g from funext hz, ← show R.keep ∘ z = h from funext hw]
  exact R.keepSmooth _ n s z t rfl

open Quadratic Filter Topology SmoothManifolds.ModelData
open scoped ContDiff
variable {n : ℕ} {s : Set (Euclidean n)} {t : s} {g : s → L.X} {h : s → M.X}

private theorem local_pair {Z : Type*} (i : Z → L.X) (j : Z → M.X)
    (test : ∀ p : s → Z, charts L.smooth s (i ∘ p) t ↔ charts M.smooth s (j ∘ p) t)
    (ev : ContinuousAt g t ∨ ContinuousAt h t →
      ∀ᶠ u in 𝓝 t, ∃ z, i z = g u ∧ j z = h u) :
    charts L.smooth s g t ↔ charts M.smooth s h t := by
  by_cases c : ContinuousAt g t ∨ ContinuousAt h t
  · classical
    have e := ev c
    let p (u : s) := if H : ∃ z, i z = g u ∧ j z = h u then H.choose else e.self_of_nhds.choose
    have ep : ∀ᶠ u in 𝓝 t, i (p u) = g u ∧ j (p u) = h u := by
      filter_upwards [e] with u hu
      simp only [p, dite_eq_left hu]
      exact hu.choose_spec
    exact (DGlue.chartsCongr _ (show i ∘ p =ᶠ[𝓝 t] g from ep.mono fun _ hu => hu.1)).symm.trans
      ((test p).trans (DGlue.chartsCongr _ (show j ∘ p =ᶠ[𝓝 t] h from ep.mono fun _ hu => hu.2)))
  exact ⟨fun hg => (c (.inl hg.1)).elim,fun hh => (c (.inr hh.1)).elim⟩

abbrev Rays (k q : ℕ) := Rim k q × Ioc (0:ℝ) 1
def src (z : Rays k q) : Wall k q := (z.1.1,ray z.1.2 z.2)
def dst (z : Rays k q) : Wall q k := (z.1.2,ray z.1.1 z.2)
def exchange (z : QuadraticData.Plane k q) : QuadraticData.Plane q k :=
  (‖z.2‖⁻¹ • z.2, ‖z.2‖ • z.1)

private theorem exchange_plot (p : s → Rays k q)
    (hp : wallPlots k q s (src ∘ p) t) : wallPlots q k s (dst ∘ p) t := by
  let U := {z : QuadraticData.Plane k q | z.2 ≠ 0}
  have o : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have H : ContDiffOn ℝ ∞ (@exchange k q) U := by
    have a : ContDiffOn ℝ ∞ (@Prod.snd (V k) (V q)) U := contDiff_snd.contDiffOn
    have b := a.norm ℝ (fun _ h => h)
    exact ((b.inv fun _ h => norm_ne_zero_iff.mpr h).smul a).prodMk
      (b.smul contDiff_fst.contDiffOn)
  change ambient (fun z : Rays k q => (z.1.1.val,(ray z.1.2 z.2).val)) s p t at hp
  change ambient (fun z : Rays k q => (z.1.2.val,(ray z.1.1 z.2).val)) s p t
  refine ambientMap hp o ?_ H ?_
  · exact norm_pos_iff.mp (by rw [norm_ray]; exact (p t).2.property.1)
  · intro z
    simp only [exchange,norm_ray]
    exact Prod.ext (inv_smul_smul₀ z.2.property.1.ne' _) rfl

private theorem inner_test (R : Replacement a M) (p : s → Rays k q) :
    charts L.smooth s ((a.a ∘ src) ∘ p) t ↔
      charts M.smooth s ((R.insert ∘ dst) ∘ p) t := by
  refine (a.smooth _ n s (src ∘ p) t rfl).symm.trans
    (Iff.trans ?_ (R.insertSmooth _ n s (dst ∘ p) t rfl))
  exact ⟨exchange_plot p,exchange_plot (fun u => ((p u).1.swap,(p u).2))⟩

private theorem away_test (H : ∀ u, Across R (g u) (h u))
    (hm : ¬ ((∃ z : complement a, z.val = g t ∧ R.keep z = h t) ∧
      (∃ z : Rays k q, a.a (src z) = g t ∧ R.insert (dst z) = h t)))
    (uniq : ∀ x y z, Across R x z → Across R y z → x = y) :
    charts L.smooth s g t ↔ charts M.smooth s h t := by
  have := L.smooth.topologicalManifold.hausdorff
  have := M.smooth.topologicalManifold.hausdorff
  have := sphereCompact k
  have := sphereCompact q
  have := diskCompact k
  have := diskCompact q
  rcases H t with ho | ⟨v,w,r,ha,hb⟩
  · obtain ⟨z,hz,he⟩ := ho
    have hn : g t ∉ range a.a := by
      rintro ⟨p,hp⟩
      obtain ⟨w,r,er⟩ := polar (p := p.2) (fun e =>
        avoids (H t) ⟨p,e,hp⟩)
      have e : a.a (src ((p.1,w),r)) = g t := by simpa [src,er] using hp
      exact hm ⟨⟨z,hz,he⟩,_,e,single (.inr ⟨_,_,_,e,rfl⟩) (H t)⟩
    have hn' : h t ∉ range R.insert := by
      rintro ⟨p,hp⟩
      obtain ⟨u,hu,_⟩ := (R.meet z p).mp (he.trans hp.symm)
      exact hn ⟨_,hu.symm.trans hz⟩
    apply local_pair (Subtype.val : complement a → L.X) R.keep
      (fun p => R.keepSmooth _ n s p t rfl)
    rintro (c|c)
    · filter_upwards [c.eventually ((isCompact_range a.emb.continuous).isClosed.isOpen_compl.eventually_mem hn)] with u hu
      exact (H u).resolve_right (by rintro ⟨_,_,_,e,_⟩; exact hu ⟨_,e⟩)
    · filter_upwards [c.eventually ((isCompact_range R.inserted.continuous).isClosed.isOpen_compl.eventually_mem hn')] with u hu
      exact (H u).resolve_right (by rintro ⟨_,_,_,_,e⟩; exact hu ⟨_,e⟩)
  · have no : ¬ ∃ z : complement a, z.val = g t ∧ R.keep z = h t :=
      fun e => hm ⟨e,((v,w),r),ha,hb⟩
    have hn : g t ∉ complement a := fun e =>
      no ⟨⟨_,e⟩,rfl,single (.inl ⟨⟨_,e⟩,rfl,rfl⟩) (H t)⟩
    have hn' : h t ∉ range R.keep := by
      rintro ⟨z,hz⟩
      exact no ⟨z,uniq _ _ _ (.inl ⟨z,rfl,hz⟩) (H t),hz⟩
    apply local_pair (a.a ∘ src) (R.insert ∘ dst) (inner_test R)
    intro cont
    have ev : ∀ᶠ u in 𝓝 t, ¬ ∃ z : complement a, z.val = g u ∧ R.keep z = h u := by
      rcases cont with c|c
      · filter_upwards [c.eventually ((openImage a).isClosed_compl.isOpen_compl.eventually_mem hn)] with u hu
        rintro ⟨z,e,_⟩
        exact hu (e ▸ z.property : g u ∈ complement a)
      · filter_upwards [c.eventually ((isCompact_range R.kept.continuous).isClosed.isOpen_compl.eventually_mem hn')] with u hu
        rintro ⟨z,_,e⟩
        exact hu ⟨z,e⟩
    filter_upwards [ev] with u hu
    obtain ⟨v,w,r,e,f⟩ := (H u).resolve_left hu
    exact ⟨((v,w),r),e,f⟩

variable {b : ℝ} {C : Cobordism L M}
abbrev Strip (k q : ℕ) (w : ℝ) := Rim k q × Ioo (-w) w
def atTime {w : ℝ} (l : Time) (p : Strip k q w) : Side k q w := (p.1,l,p.2)

private theorem lower_formula (hb : 0 < b) (p : Rim k q) {l : ℝ} (hl : 0 < b+l)
    (r : Ioc (0:ℝ) 1) (e : r.val = scale b l) :
    bottom b (src (p,r)) = recover (dirs p,-1,b+l) := by
  rw [← rim_bottom hl]
  have eq : radius (-1) b • (ray p.2 r).val = radius (-1) (b+l) • p.2.val := by
    simp only [ray,e,scale,smul_smul,mul_div_cancel₀ _ (radius_pos (-1) hb).ne']
  simp only [bottom,src,eq,rim]

variable (G : Gluing a b C)

/-- In the physical coordinates of the block, each normalized radius gives
the same positive invariant on the two walls. The directions stay fixed
while the height changes from −1 to 1. -/
theorem ray_endpoints (v : Rim k q) (s : Ioc (0:ℝ) 1) :
    let p := b + shift b s.val
    p ∈ Ioc (0:ℝ) b ∧ ∃ z w : block k q b,
      G.inside z = C.incoming.map (a.a (src (v,s))) ∧
      G.inside w = C.outgoing.map (G.replacement.insert (dst (v,s))) ∧
      z.val = recover (dirs v,-1,p) ∧ w.val = recover (dirs v,1,p) := by
  have hb := G.small.1.trans G.small.2
  have pos : 0 < b + shift b s.val := by
    have := radius_pos (-1) hb
    have := s.property.1
    unfold shift
    rw [add_sub_cancel]
    positivity
  have le := (shift_mono hb).monotoneOn s.property.1.le
    (show (0:ℝ) ≤ 1 from zero_le_one) s.property.2
  rw [shift_one hb] at le
  obtain ⟨z,hz,ez⟩ := G.low (src (v,s))
  obtain ⟨w,hw,ew⟩ := G.high (src (v.swap,s))
  have eq := (scale_shift hb s.val s.property.1).symm
  refine ⟨⟨pos,add_le_of_nonpos_right le⟩,z,w,ez,ew,
    hz.trans (lower_formula hb v pos s eq),?_⟩
  rw [hw,lower_formula hb v.swap pos s eq]
  simp [recover,dirs]

private theorem seam_pair (p : Strip k q G.width) :
    ∃ x y, Across G.replacement x y ∧
      C.incoming.map x = G.seam (atTime Quadratic.start p) ∧
      C.outgoing.map y = G.seam (atTime finish p) := by
  rcases le_total 0 p.2.val with hp|hp
  · let z := G.collar (p.1,⟨p.2.val,hp,p.2.property.2⟩)
    exact ⟨_,_,.inl ⟨z,rfl,rfl⟩,(G.left z).symm.trans (G.plus (atTime Quadratic.start p) hp).symm,
      (G.right z).symm.trans (G.plus (atTime finish p) hp).symm⟩
  have hb := G.small.1.trans G.small.2
  have hl : 0 < b + p.2.val := by linarith [p.2.property.1, G.small.2]
  have le : scale b p.2.val ≤ 1 := by
    rcases hp.eq_or_lt with h|h
    · rw [h,scale_zero hb]
    exact (scale_strict hb hl h).le.trans_eq (scale_zero hb)
  let r : Ioc (0:ℝ) 1 := ⟨_,scale_pos hb _ hl,le⟩
  obtain ⟨_,z,w,ez,ew,hz,hw⟩ := ray_endpoints G p.1 r
  have eq : shift b r.val = p.2.val := shift_scale hb _ hl
  rw [eq] at hz hw
  refine ⟨_,_,.inr ⟨p.1.1,p.1.2,r,rfl,rfl⟩,?_,?_⟩
  · obtain ⟨u,hu,eu⟩ := G.minus (atTime Quadratic.start p) hp
    exact ez.symm.trans ((congrArg G.inside (Subtype.ext (hz.trans eu.symm))).trans hu)
  · obtain ⟨u,hu,eu⟩ := G.minus (atTime finish p) hp
    exact ew.symm.trans ((congrArg G.inside (Subtype.ext (hw.trans eu.symm))).trans hu)

private theorem seam_height (p : Side k q G.width) : G.height (G.seam p) = p.2.1.val := by
  rcases le_total 0 p.2.2.val with h|h
  · rw [G.plus p h,G.onCylinder]
  obtain ⟨z,hz,ez⟩ := G.minus p h
  rw [← hz,G.onBlock,ez]
  have hp : 0 < b+p.2.2.val := by linarith [G.small.2,p.2.2.property.1]
  exact congrArg (fun z : QuadraticData.Plane k q × ℝ × ℝ => z.2.1)
    (coords_recover p.1 p.2.1.val _ hp)

private theorem strip_plot (p : s → Strip k q G.width) (l : Time) :
    charts C.W.smooth s (G.seam ∘ atTime l ∘ p) t ↔
      ambient (fun z : Strip k q G.width => (dirs z.1,z.2.val)) s p t := by
  refine (G.smooth.2 _ n s (atTime l ∘ p) t rfl).symm.trans ?_
  change ambient (fun z : Strip k q G.width => (dirs z.1,l.val,z.2.val)) s p t ↔ _
  rw [ambientPair,ambientPair,ambientPair,ambientPair,ambientPair]
  exact and_congr_right fun _ => ⟨fun h => h.2,fun h =>
    ⟨⟨univ,isOpen_univ,mem_univ _,fun _ => l.val,contDiffOn_const,.rfl⟩,h⟩⟩

private theorem strip_near {A : Closed.{u} d} {i : A.X → C.W.X}
    (c : Collar A.smooth C.W i) (l : Time) (hl : ∀ x, G.height (i x) = l.val)
    (j : Strip k q G.width → A.X) (hj : ∀ p, i (j p) = G.seam (atTime l p))
    {x : s → A.X} (cx : ContinuousAt x t) (hx : i (x t) ∈ range G.seam) :
    ∀ᶠ u in 𝓝 t, ∃ p, j p = x u := by
  let z : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  have eq : i = c.j ∘ fun y => (y,z) := funext fun y => (c.base y).symm
  have hi : Continuous i := eq.symm ▸ (show Continuous (c.j ∘ fun y => (y,z)) from
    c.product.1.continuous.comp (continuous_id.prodMk continuous_const))
  have inj : Function.Injective i := by
    intro x y h
    rw [eq] at h
    exact congrArg Prod.fst (c.product.1.injective h)
  filter_upwards [(hi.continuousAt.comp cx).eventually (G.smooth.1.isOpen_range.eventually_mem hx)] with u hu
  obtain ⟨⟨v,m,r⟩,e⟩ := hu
  change G.seam (v,m,r) = i (x u) at e
  have em : m = l := Subtype.ext ((seam_height G (v,m,r)).symm.trans
    ((congrArg G.height e).trans (hl _)))
  subst m
  exact ⟨(v,r),inj ((hj _).trans e)⟩

theorem product : productType.{u} := by
  intro d k q L M a C b G n s g h H t
  obtain ⟨S,hS⟩ := Surgery.reverseReplacement G.replacement
  have uniq (x y z) (hx : Across G.replacement x z) (hy : Across G.replacement y z) : x = y :=
    single ((flip_across hS _ _).mp hx) ((flip_across hS _ _).mp hy)
  by_cases hm : (∃ z : complement a, z.val = g t ∧ G.replacement.keep z = h t) ∧
      (∃ z : Rays k q, a.a (src z) = g t ∧ G.replacement.insert (dst z) = h t)
  · obtain ⟨⟨z,hz,he⟩,p,_,ep⟩ := hm
    obtain ⟨u,hu,eu⟩ := (G.replacement.meet _ _).mp (he.trans ep.symm)
    let r : Ioo (-G.width) G.width := ⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩
    have low : C.incoming.map (g t) ∈ range G.seam := by
      obtain ⟨w,hw,ew⟩ := G.minus (u,Quadratic.start,r) le_rfl
      obtain ⟨v,hv,ev⟩ := G.low (rim u)
      refine ⟨_,hw.symm.trans ((congrArg G.inside (show w = v from ?_)).trans
        (ev.trans (congrArg C.incoming.map (hu.symm.trans hz))))⟩
      apply Subtype.ext
      rw [ew,hv,rim_bottom (G.small.1.trans G.small.2)]
      simp [r,Quadratic.start]
    have high : C.outgoing.map (h t) ∈ range G.seam := by
      obtain ⟨w,hw,ew⟩ := G.minus (u,finish,r) le_rfl
      obtain ⟨v,hv,ev⟩ := G.high (rim u.swap)
      rw [← ep,eu]
      refine ⟨_,hw.symm.trans ((congrArg G.inside (show w = v from ?_)).trans ev)⟩
      apply Subtype.ext
      rw [ew,hv,rim_bottom (G.small.1.trans G.small.2)]
      simp [r,finish,recover,dirs]
    choose i j hij hi hj using seam_pair G
    apply local_pair i j
    · intro p
      refine (collar_plot G.ends.left (i ∘ p)).trans (Iff.trans ?_
        (collar_plot G.ends.right (j ∘ p)).symm)
      rw [show C.incoming.map ∘ i ∘ p = G.seam ∘ atTime Quadratic.start ∘ p from funext fun x => hi _,
          show C.outgoing.map ∘ j ∘ p = G.seam ∘ atTime finish ∘ p from funext fun x => hj _]
      exact (strip_plot G p Quadratic.start).trans (strip_plot G p finish).symm
    · rintro (cg|ch)
      · have hl (x) : G.height (C.incoming.map x) = Quadratic.start.val := by
          rw [← G.ends.left.base x,G.incoming]; simp [Quadratic.start]
        filter_upwards [strip_near G G.ends.left Quadratic.start hl i hi cg low] with x hx
        obtain ⟨p,e⟩ := hx
        exact ⟨p,e,single (hij p) (e.symm ▸ H x)⟩
      · have hl (x) : G.height (C.outgoing.map x) = finish.val := by
          rw [← G.ends.right.base x,G.outgoing]; simp [finish]
        filter_upwards [strip_near G G.ends.right finish hl j hj ch high] with x hx
        obtain ⟨p,e⟩ := hx
        exact ⟨p,uniq _ _ _ (hij p) (e.symm ▸ H x),e⟩
  exact away_test H hm uniq

/-! The protected set of incoming components is enough information to carry
through a presentation. Each stage uses the actual body and marking of that
presentation, so subsequent handles retain their given attaching maps. -/

section Presentation
open SmoothManifolds

private theorem stage_layer {W Y : Body.{u} (d+1)} {B : Set W.X} {ks : List ℕ}
    (step : Layer W Y L) (st : Stage W B ks)
    (away : Disjoint B (range (Subtype.val ∘ step.foot))) :
    Stage Y (step.old '' B) ks := by
  let : CompactSpace W.X := st.1
  obtain ⟨e, he, fix⟩ := TraceLayer.absorb step
  have agree : EqOn e step.old B := fun x hx =>
    fix x (st.2.1 hx) (disjoint_left.mp away hx)
  rw [← agree.image_eq]
  exact TraceMorse.rename st he

private theorem stage_attach
    {W Y : Body.{u} (d+1)} {B : Set W.X} {ks : List ℕ} {a : Wall k q → W.X}
    (step : Attachment W Y a) (st : Stage W B ks)
    (away : Disjoint B (range a)) (fixed : Disjoint (step.old '' B) step.rounding.zone) :
    Stage Y (step.old '' B) (ks ++ [k]) := by
  obtain ⟨N, F, face, A, foot⟩ := outgoing st step.foot away
  subst a
  have bottom : boundary W.smooth \ range F.map = B := by
    rw [face, sdiff_sdiff_cancel_left st.2.1]
  obtain ⟨Z, T, M, C, D, h, i, j, modelFixed, ht, seam, marking⟩ := fit st.1 F A
  rw [bottom] at modelFixed marking
  have joined := TraceMorse.join seam st face ht
  rw [marking] at joined
  obtain ⟨e, he, image⟩ :=
    TraceCompare.compareAttachments st.1 B st.2.1 st.2.2.1 T step away modelFixed fixed
  rw [← image]
  exact TraceMorse.rename joined he

private theorem stage_presentation {I : Type u} {bottom : Set I}
    {W X : Body.{u} (d+1)} {i : I → W.X} {j : I → X.X} {ks : List ℕ}
    (P : Presentation bottom W i ks X j) :
    Stage W (i '' bottom) [] → Stage X (j '' bottom) ks := by
  induction P with
  | start => exact id
  | rename prev f hf ih =>
    rw [image_comp]
    exact fun st => TraceMorse.rename (ih st) hf
  | collar prev step away ih =>
    rw [image_comp]
    exact fun st => stage_layer step (ih st) away
  | attach prev step away fixed ih =>
    rw [image_comp] at fixed ⊢
    exact fun st => stage_attach step (ih st) away fixed

/-- Absorb the final regular layer and identify the marked bottom at time
zero. End normalization then uses both of the prescribed collar germs. -/
theorem height : heightType.{u} := by
  intro d L M C D ks presentation
  obtain ⟨W, X, i, j, last, hi, ⟨P⟩, away, _, r, δ, _, hδ, _, _, left⟩ := presentation
  have st := stage_presentation P (TraceMorse.start hi)
  have full := stage_layer last st away
  have base (x : L.X) : last.old (j (x, 0)) = C.incoming.map x :=
    (left x 0 ⟨0, le_rfl, D.left.pos⟩ hδ.le (by simp)).trans (D.left.base x)
  have marked : last.old '' (j '' {p | p.2 = 0}) = range C.incoming.map := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨x,t⟩, ht, rfl⟩, rfl⟩
      change t = 0 at ht
      subst t
      exact ⟨x, (base x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨(x, 0), rfl, rfl⟩, base x⟩
  rw [marked] at full
  exact realize D full

end Presentation

end JointTopology.TraceMorse
