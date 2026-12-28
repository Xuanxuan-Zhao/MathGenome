import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderLocalTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderPatchSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace

noncomputable section
namespace JointTopology.Reorder.Sort
open HandleData SurgeryData Set Filter Topology SmoothManifolds C3_1
universe u
variable {d k q : ℕ} {A B L M : Closed.{u} d}
namespace Padding
open Surgery TraceCharts RimData Surgery.Radial
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
set_option maxHeartbeats 600000

variable {r R : ℝ} {T : Set ℝ}
def ray (h : ∀ t ∈ T, 0 < 1 + t ∧ 1 + t ≤ R) (p : HandleData.Sphere k × T) : Ball k R :=
  ⟨(1+p.2.val) • p.1.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (h _ p.2.property).1,p.1.property,mul_one]
    exact (h _ p.2.property).2⟩

variable (h : ∀ t ∈ T, 0 < 1 + t ∧ 1 + t ≤ R)

lemma ray_norm (p : HandleData.Sphere k × T) : ‖(ray h p).val‖ = 1+p.2.val := by
  rw [ray]; simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (h _ p.2.property).1,
    p.1.property,mul_one]

lemma ray_inj : Function.Injective (ray (k := k) h) := by
  intro p w e
  have et : p.2 = w.2 := by
    have t := congrArg (fun v : Ball k R => ‖v.val‖) e
    simp only [ray_norm,add_right_inj] at t
    exact Subtype.ext t
  have v : (1+p.2.val) • p.1.val = (1+w.2.val) • w.1.val := congrArg Subtype.val e
  rw [et] at v
  exact Prod.ext (Subtype.ext (smul_right_injective _ (h _ w.2.property).1.ne' v)) et

lemma ray_rep (v : Ball k R) (hv : ‖v.val‖ - 1 ∈ T) :
    ∃ p : HandleData.Sphere k × T, ray h p = v := by
  have pos := (h _ hv).1
  rw [add_sub_cancel] at pos
  have hn := norm_pos_iff.mp pos
  refine ⟨(⟨normalizeV v.val,normalizeV_norm hn⟩,⟨_,hv⟩),Subtype.ext ?_⟩
  simp only [ray,add_sub_cancel,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

lemma goodRay {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}
    (f : s → HandleData.Sphere k × T) :
    Good x (fun y => (ray h (f y)).val) ↔
      Good x (fun y => (f y).1.val) ∧ Good x (fun y => (f y).2.val) := by
  constructor
  · intro g
    have nz : (ray h (f x)).val ≠ 0 :=
      norm_pos_iff.mp ((ray_norm h (f x)).symm ▸ (h _ (f x).2.property).1)
    have eq (y : s) : normalizeV (ray h (f y)).val = (f y).1.val := by
      rw [normalizeV,ray_norm]
      exact inv_smul_smul₀ (h _ (f y).2.property).1.ne' _
    exact ⟨by simpa only [eq] using g.normalized nz,
      by simpa only [ray_norm,sub_add_cancel_left,neg_neg] using (g.norm nz).oneSub.neg⟩
  · intro g
    have gg := g.2.neg.oneSub
    simp only [sub_neg_eq_add] at gg
    exact gg.smul g.1

def radial (p : Rim k q × T) : Wide q k R := (p.1.2,ray h (p.1.1,p.2))

lemma radial_inj : Function.Injective (radial (k := k) (q := q) h) := by
  intro x y e
  have he : (x.1.1,x.2) = (y.1.1,y.2) := ray_inj h (congrArg Prod.snd e)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have h3 := congrArg Prod.fst e
  exact Prod.ext (Prod.ext h1 h3) h2

lemma radial_rep (v : Wide q k R) (hv : ‖v.2.val‖ - 1 ∈ T) :
    ∃ p, radial h p = v := by
  obtain ⟨p,hp⟩ := ray_rep h v.2 hv
  exact ⟨((p.1,v.1),p.2),Prod.ext rfl hp⟩

lemma radial_cont : Continuous (radial (k := k) (q := q) h) := by
  unfold radial ray
  fun_prop

abbrev coord {k q : ℕ} {R : ℝ} (v : Wide k q R) := (v.1.val,v.2.val)
abbrev edge {k q : ℕ} {T : Set ℝ} (p : Rim k q × T) := (p.1.1.val,p.1.2.val,p.2.val)

lemma radial_match (p : Rim k q × T) :
    matchesAt (ambient edge) (ambient coord) (radial h) p := by
  intro n s f x _
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) ↔
    Good x (fun y => ((f y).1.2.val,(ray h ((f y).1.1,(f y).2)).val))
  rw [goodPair,goodPair,goodPair,goodRay h (fun y => ((f y).1.1,(f y).2))]
  exact and_left_comm

def across (p : Rim k q × T) : Wide k q R := radial h (p.1.swap,p.2)

lemma across_match (p : Rim k q × T) :
    matchesAt (ambient edge) (ambient coord) (across h) p := by
  intro n s f x _
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) ↔
    Good x (fun y => ((f y).1.1.val,(ray h ((f y).1.2,(f y).2)).val))
  rw [goodPair,goodPair,goodPair,goodRay h (fun y => ((f y).1.2,(f y).2))]

lemma pasteEmb {I J X Y : Type*} [TopologicalSpace I] [TopologicalSpace J]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace I] [CompactSpace J]
    [CompactSpace X] [T2Space X] [T2Space Y] {i : I → X} {j : J → X}
    {f : I → Y} {g : J → Y} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hf : IsEmbedding f) (hg : IsEmbedding g) (cover : ∀ x, x ∈ range i ∨ x ∈ range j)
    (eq : ∀ a b, i a = j b ↔ f a = g b) :
    ∃ m : X → Y, IsEmbedding m ∧ (∀ a, m (i a) = f a) ∧ (∀ b, m (j b) = g b) := by
  let u := Sum.elim i j
  let v := Sum.elim f g
  have hu : Function.Surjective u := by
    intro x
    rcases cover x with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨.inl a,rfl⟩
    exact ⟨.inr b,rfl⟩
  have ev (a b) : u a = u b ↔ v a = v b := by
    rcases a with a|a <;> rcases b with b|b
    · exact hi.injective.eq_iff.trans hf.injective.eq_iff.symm
    · exact eq a b
    · exact eq_comm.trans ((eq b a).trans eq_comm)
    exact hj.injective.eq_iff.trans hg.injective.eq_iff.symm
  let m := v ∘ Function.surjInv hu
  have hm (a) : m (u a) = v a := (ev _ _).mp (Function.rightInverse_surjInv hu _)
  have inj : Function.Injective m := by
    intro a b h
    obtain ⟨a,rfl⟩ := hu a
    obtain ⟨b,rfl⟩ := hu b
    rw [hm,hm] at h
    exact (ev _ _).mpr h
  have cu : Continuous u := hi.continuous.sumElim hj.continuous
  have cm : Continuous m := by
    apply (cu.isClosedMap.isQuotientMap cu hu).continuous_iff.mpr
    rw [show m ∘ u = v from funext hm]
    exact hf.continuous.sumElim hg.continuous
  exact ⟨m,(cm.isClosedEmbedding inj).isEmbedding,fun a => hm (.inl a),fun b => hm (.inr b)⟩

variable {a : Framing L k q} {P : Joined (topFoot a)} (D : Prepared P)

abbrev Ann := Icc (0 : ℝ) D.r

lemma annBound : ∀ t ∈ Ann D, 0 < 1 + t ∧ 1 + t ≤ 1+D.r :=
  fun _ ht => ⟨by linarith [ht.1],add_le_add_right ht.2 _⟩

lemma lowerBound : ∀ t ∈ Ann D, 0 < 1 + t ∧ 1 + t ≤ D.R :=
  fun t ht => ⟨(annBound D t ht).1,(annBound D t ht).2.trans D.bound.le⟩

abbrev inner := includeWall (k := q) (q := k) (show 1 < 1+D.r from lt_add_of_pos_right _ D.pos)
abbrev outer := radial (k := k) (q := q) (annBound D)

def lower (p : Rim k q × Ann D) : complement a :=
  ⟨D.b (across (lowerBound D) p), (D.sides _).1.mpr (by
    change 1 ≤ ‖(ray (lowerBound D) (p.1.2,p.2)).val‖
    rw [ray_norm]; exact le_add_of_nonneg_right p.2.property.1)⟩

lemma lowerEmb : IsEmbedding (lower D) := by
  have := L.smooth.topologicalManifold.hausdorff
  have cont : Continuous (lower D) :=
    (D.full.1.continuous.comp ((radial_cont (lowerBound D)).comp
      (show Continuous (fun p : Rim k q × Ann D => (p.1.swap,p.2)) by fun_prop))).subtype_mk _
  apply (cont.isClosedEmbedding _).isEmbedding
  intro x y e
  have he := D.full.1.injective (congrArg (fun w : complement a => w.val) e)
  have hx : (x.1.swap,x.2) = (y.1.swap,y.2) := radial_inj (lowerBound D) he
  exact congrArg (fun p : Rim q k × Ann D => (p.1.swap,p.2)) hx

lemma overlap (B : Replacement a M) (x : Wall q k) (y : Rim k q × Ann D) :
    inner D x = outer D y ↔ B.insert x = B.keep (lower D y) := by
  have zero (hy : y.2.val = 0) : outer D y = inner D (rim y.1.swap) := by
    exact Prod.ext rfl (Subtype.ext (by simp [outer,radial,ray,inner,includeWall,rim,hy]))
  have base (hy : y.2.val = 0) : (lower D y).val = a.a (rim y.1) := by
    refine (congrArg D.b ?_).trans (D.agrees _)
    exact Prod.ext rfl (Subtype.ext (by simp [across,radial,ray,includeWall,rim,hy]))
  constructor
  · intro e
    have h : ‖x.2.val‖ = 1+y.2.val :=
      (congrArg (fun v : Wide q k (1+D.r) => ‖v.2.val‖) e).trans
        (ray_norm (annBound D) (y.1.1,y.2))
    have hy : y.2.val = 0 := by linarith [x.2.property,y.2.property.1]
    have ex := e.trans (zero hy)
    have hx : x = rim y.1.swap := Prod.ext (congrArg (fun v : Wide q k (1+D.r) => v.1) ex)
      (Subtype.ext (congrArg (fun z : Wide q k (1+D.r) => z.2.val) ex))
    exact ((B.meet _ _).mpr ⟨_,base hy,hx⟩).symm
  intro e
  obtain ⟨z,hz,hx⟩ := (B.meet _ _).mp e.symm
  have r := D.full.1.injective (hz.trans (D.agrees (rim z)).symm)
  have h : 1+y.2.val = 1 :=
    (ray_norm (lowerBound D) (y.1.2,y.2)).symm.trans
      ((congrArg (fun v : Wide k q D.R => ‖v.2.val‖) r).trans z.2.property)
  have hy : y.2.val = 0 := by linarith
  have ez : y.1 = z := by
    have e' := a.emb.injective ((base hy).symm.trans hz)
    exact Prod.ext (congrArg (fun v : Wall k q => v.1) e')
      (Subtype.ext (congrArg (fun w : Wall k q => w.2.val) e'))
  rw [zero hy,ez,hx]

lemma innerEmb : IsEmbedding (inner D) := by
  have c : Continuous (inner D) := by unfold inner includeWall; fun_prop
  apply (c.isClosedEmbedding _).isEmbedding
  intro x y h
  have e := congrArg Prod.fst h
  exact Prod.ext e (Subtype.ext (congrArg (fun z : Wide q k (1+D.r) => z.2.val) h))

lemma cover (v : Wide q k (1+D.r)) : v ∈ range (inner D) ∨ v ∈ range (outer D) := by
  rcases le_total ‖v.2.val‖ 1 with h|h
  · exact Or.inl ⟨(v.1,⟨_,h⟩),rfl⟩
  exact Or.inr (radial_rep (annBound D) v ⟨sub_nonneg.mpr h,by linarith [v.2.property]⟩)

lemma extend (B : Replacement a M) :
    ∃ m : Wide q k (1+D.r) → M.X, IsEmbedding m ∧
      (∀ x, m (inner D x) = B.insert x) ∧ (∀ y, m (outer D y) = B.keep (lower D y)) := by
  have := M.smooth.topologicalManifold.hausdorff
  exact pasteEmb (innerEmb D) (((radial_cont (annBound D)).isClosedEmbedding
    (radial_inj (annBound D))).isEmbedding) B.inserted (B.kept.comp (lowerEmb D))
    (cover D) (overlap D B)

lemma through {R : ℝ} {X : Type} [TopologicalSpace X] {Q : Plots X}
    {m : Wide q k R → M.X} (hm : IsEmbedding m) {i : X → Wide q k R}
    (h : ∀ p, matchesAt Q (ambient coord) i p)
    (h' : ∀ p, matchesAt Q (charts M.smooth) (m ∘ i) p)
    {z : Wide q k R} (hz : range i ∈ 𝓝 z) :
    matchesAt (ambient coord) (charts M.smooth) m z := by
  classical
  intro n s g x hx
  have hi : IsEmbedding (coord (k := q) (q := k) (R := R)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  by_cases cg : ContinuousAt g x
  · obtain ⟨p,hp⟩ := mem_of_mem_nhds hz
    have ex (t : s) : ∃ y, g t ∈ range i → i y = g t := by
      by_cases a : g t ∈ range i
      · exact ⟨a.choose,fun _ => a.choose_spec⟩
      exact ⟨p,fun ht => (a ht).elim⟩
    choose l hl using ex
    have e : i ∘ l =ᶠ[𝓝 x] g := (cg.eventually (show ∀ᶠ y in 𝓝 (g x), y ∈ range i by
      rw [hx]; exact hz)).mono hl
    exact (Quadratic.ambientCongr e).symm.trans ((h _ n s l x rfl).symm.trans
      ((h' _ n s l x rfl).trans (DGlue.chartsCongr M.smooth (e.fun_comp m))))
  exact iff_of_false (fun t => cg (Quadratic.ambientContinuous hi t))
    (fun t => cg (hm.isInducing.continuousAt_iff.mpr t.1))

lemma seamBound : ∀ t ∈ Both D.r, 0 < 1+t ∧ 1+t ≤ 1+D.r := by
  intro t ht
  constructor <;> linarith [ht.1,ht.2,D.small]

variable {T₀ : D.Atlas} (E : T₀.Ends)
lemma onSeam {m : Wide q k (1+D.r) → E.M.X}
    (hi : ∀ x, m (inner D x) = E.replacement.insert x)
    (ho : ∀ y, m (outer D y) = E.replacement.keep (lower D y))
    (p : Rim k q × Both D.r) :
    m (radial (seamBound D) p) = E.e (D.seam p) := by
  rcases le_total 0 p.2.val with h|h
  · let y : Rim k q × Ann D := (p.1,⟨p.2.val,h,p.2.property.2.le⟩)
    change m (outer D y) = _
    rw [ho]
    apply congrArg E.e
    obtain ⟨x,hx,hv,ex⟩ := D.keepSide p h
    apply Subtype.ext
    refine Eq.trans ?_ ex.symm
    apply congrArg P.old
    apply Prod.ext
    · apply congrArg D.b
      apply Prod.ext
      · exact congrArg (fun v : Rim k q => v.1) hx.symm
      apply Subtype.ext
      change (1+p.2.val) • p.1.2.val = (1-x.2.val.2) • x.1.2.val
      rw [hx,hv]
      simp
    · apply Subtype.ext
      change (1:ℝ) = 1-x.2.val.1
      rw [hv]; simp
  let y : Wall q k := (p.1.2,⟨(1+p.2.val) • p.1.1.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (seamBound D _ p.2.property).1,
      p.1.1.property,mul_one]; linarith⟩)
  change m (inner D y) = _
  rw [hi]
  apply congrArg E.e
  obtain ⟨x,hx,hv,ex⟩ := D.insertSide p h
  apply Subtype.ext
  refine Eq.trans ?_ ex.symm
  apply congrArg P.block
  apply Prod.ext
  · apply Subtype.ext
    change (1+p.2.val) • p.1.1.val = (1- -x.2.val.1) • x.1.1.val
    rw [hx,hv]; simp
  apply Subtype.ext
  change p.1.2.val = (1-x.2.val.2) • x.1.2.val
  rw [hx,hv]; simp

lemma smoothPad {m : Wide q k (1+D.r) → E.M.X} (hm : IsEmbedding m)
    (hi : ∀ x, m (inner D x) = E.replacement.insert x)
    (ho : ∀ y, m (outer D y) = E.replacement.keep (lower D y)) :
    Full E.M m := by
  refine ⟨hm,?_⟩
  intro z
  rcases lt_trichotomy ‖z.2.val‖ 1 with h|h|h
  · apply through (Q := wallPlots q k) hm (i := inner D) (fun _ _ _ _ _ _ => Iff.rfl)
    · rw [show m ∘ inner D = E.replacement.insert from funext hi]
      exact E.replacement.insertSmooth
    filter_upwards [(isOpen_lt (show Continuous (fun v : Wide q k (1+D.r) => ‖v.2.val‖)
      by fun_prop) continuous_const).mem_nhds h] with v hv
    exact ⟨(v.1,⟨_,le_of_lt hv⟩),rfl⟩
  · apply through hm (radial_match (seamBound D))
    · rw [show m ∘ radial (k := k) (q := q) (seamBound D) = E.e ∘ D.seam from
        funext (onSeam D E hi ho)]
      exact E.replacement.product.2
    have hz : ‖z.2.val‖ - 1 ∈ Both D.r := by
      rw [h,sub_self]; exact ⟨neg_lt_zero.mpr D.pos,D.pos⟩
    filter_upwards [(isOpen_Ioo.preimage
      (show Continuous (fun v : Wide q k (1+D.r) => ‖v.2.val‖ - 1) by fun_prop)).mem_nhds hz]
      with v hv
    exact radial_rep (seamBound D) v hv
  apply through hm (radial_match (annBound D))
  · rw [show m ∘ outer D = E.replacement.keep ∘ lower D from funext ho]
    intro y n s g x hx
    exact (across_match (lowerBound D) y n s g x hx).trans
      ((D.full.2 _ n s (across (lowerBound D) ∘ g) x rfl).trans
        (E.replacement.keepSmooth _ n s (lower D ∘ g) x rfl))
  filter_upwards [(isOpen_lt continuous_const
    (show Continuous (fun v : Wide q k (1+D.r) => ‖v.2.val‖) by fun_prop)).mem_nhds h]
    with v hv
  exact radial_rep (annBound D) v ⟨sub_nonneg.mpr (le_of_lt hv),by linarith [v.2.property]⟩

def scale (R : ℝ) (hr : 0 < R) (p : Wall q k) : Wide q k R :=
  (p.1,⟨R • p.2.val,by
                      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
                      exact mul_le_of_le_one_right hr.le p.2.property⟩)

lemma scaled (hr : 0 < R) {m : Wide q k R → M.X} (hm : Full M m) (hd : q+k=d+1) :
    ∃ z : Framing M q k, range z.a = range m := by
  have cont : Continuous (scale (q := q) (k := k) R hr) := by unfold scale; fun_prop
  have inj : Function.Injective (scale (q := q) (k := k) R hr) := by
    intro p w e
    have e' := congrArg Prod.fst e
    exact Prod.ext e' (Subtype.ext (smul_right_injective _ hr.ne'
      (congrArg (fun z : Wide q k R => z.2.val) e)))
  have surj : Function.Surjective (scale (q := q) (k := k) R hr) := by
    intro p
    let v : Disk k := ⟨R⁻¹ • p.2.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
      exact p.2.property⟩
    exact ⟨(p.1,v),Prod.ext rfl (Subtype.ext (smul_inv_smul₀ hr.ne' _))⟩
  refine ⟨⟨hd,m ∘ scale R hr,hm.1.comp (cont.isClosedEmbedding inj).isEmbedding,?_⟩,
    by change range (m ∘ scale R hr) = range m; rw [range_comp,surj.range_eq,image_univ]⟩
  intro p n s g x _
  refine Iff.trans ?_ (hm.2 _ n s (scale R hr ∘ g) x rfl)
  change Good x (fun t => ((g t).1.val,(g t).2.val)) ↔
    Good x (fun t => ((g t).1.val,R • (g t).2.val))
  rw [goodPair,goodPair]
  refine and_congr_right fun _ => ⟨fun u => Good.smul ?_ u,fun u => ?_⟩
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ => R,contDiffOn_const,EventuallyEq.rfl⟩
  have c : Good x (fun _ => R⁻¹) :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => R⁻¹,contDiffOn_const,EventuallyEq.rfl⟩
  simpa only [inv_smul_smul₀ hr.ne'] using c.smul u

def footprint : Set L.X := D.b '' {p | ‖p.2.val‖ ≤ 1 + D.r}

lemma footprint_compact : IsCompact (footprint D) :=
  (isClosed_le (show Continuous (fun p : Wide k q D.R => ‖p.2.val‖) by fun_prop)
    continuous_const).isCompact.image D.full.1.continuous

lemma foot_sub : range a.a ⊆ footprint D := by
  rintro _ ⟨p,rfl⟩
  refine ⟨includeWall D.large p,?_,D.agrees p⟩
  change ‖p.2.val‖ ≤ 1 + D.r
  exact p.2.property.trans (le_add_of_nonneg_right D.pos.le)

lemma rounding_sub (p : Rim k q × leftHalf D.r) :
    (left (L := L) D.small D.bound D.b p).1 ∈ footprint D := by
  refine ⟨stripPoint D.small D.bound p,?_,rfl⟩
  change ‖(stripPoint D.small D.bound p).2.val‖ ≤ 1 + D.r
  rw [leftNorm]
  have t := (abs_lt.mp p.2.property.1.2).1
  change 1 - p.2.val.2 ≤ _
  linarith

lemma annulus (x : complement a) (hx : x.val ∈ footprint D) : x ∈ range (lower D) := by
  obtain ⟨p,hp,e⟩ := hx
  have h := (D.sides p).1.mp (show D.b p ∈ complement a from e.symm ▸ x.property)
  have hi : ‖p.2.val‖ - 1 ∈ Ann D := by
    change ‖p.2.val‖ ≤ 1+D.r at hp
    exact ⟨sub_nonneg.mpr h,by linarith⟩
  obtain ⟨v,hv⟩ := ray_rep (lowerBound D) p.2 hi
  refine ⟨((p.1,v.1),v.2),Subtype.ext ((congrArg D.b ?_).trans e)⟩
  exact Prod.ext rfl hv

/-- Enclose the whole free face and the entire projection of the earlier
rounding chart in a single framed disk bundle on the upper level. -/
theorem padded :
    ∃ z : Framing E.M q k, range E.replacement.insert ⊆ range z.a ∧
      ∀ x : complement a, x.val ∈ footprint D → E.replacement.keep x ∈ range z.a := by
  obtain ⟨m,hm,hi,ho⟩ := extend D E.replacement
  obtain ⟨z,hz⟩ := scaled (show 0 < 1+D.r by linarith [D.pos])
    (smoothPad D E hm hi ho) ((Nat.add_comm _ _).trans a.dim)
  refine ⟨z,?_⟩
  rw [hz]
  constructor
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,hi p⟩
  intro x hx
  obtain ⟨p,rfl⟩ := annulus D x hx
  exact ⟨_,ho p⟩

end Padding

open Surgery TraceCharts RimData Patchwork Padding
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
set_option maxHeartbeats 800000
variable {a : Framing L k q} {P : Joined (topFoot a)}

/- Restrict the angle chart before rounding. On the compact preimage of F,
   the radial coordinate has minimum strictly greater than one. -/
lemma prepareAway (P : Joined (topFoot a)) (F : Set L.X) (c : IsCompact F)
    (dis : Disjoint (range a.a) F) :
    ∃ D : Prepared P, Disjoint (footprint D) F := by
  obtain ⟨C⟩ := corner P
  let := L.smooth.topologicalManifold.hausdorff
  let U := C.b ⁻¹' F
  have cp : IsCompact U := (c.isClosed.preimage C.full.1.continuous).isCompact
  obtain ⟨r,hp,hr,avoid⟩ : ∃ r : ℝ, 0 < r ∧ r < C.r ∧
      ∀ p ∈ U, 1+r < ‖p.2.val‖ := by
    by_cases h : U.Nonempty
    · obtain ⟨x,hx,hm⟩ := cp.exists_isMinOn h
        (show Continuous (fun p : Wide k q C.R => ‖p.2.val‖) by fun_prop).continuousOn
      have lt : 1 < ‖x.2.val‖ := lt_of_not_ge fun le =>
        disjoint_left.mp dis ((C.sides x).2.mpr le) hx
      obtain ⟨r,hr,ht⟩ := exists_between (lt_min C.pos (sub_pos.mpr lt))
      exact ⟨r,hr,(lt_min_iff.mp ht).1,fun p hp =>
        lt_of_lt_of_le (by linarith [(lt_min_iff.mp ht).2] : 1+r < ‖x.2.val‖) (hm hp)⟩
    exact ⟨_,half_pos C.pos,half_lt_self C.pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  let inc : angle r → angle C.r := fun x => ⟨x.val,
    ⟨x.property.1.1.trans hr,x.property.1.2.trans hr⟩,x.property.2⟩
  have hi : IsOpenEmbedding inc := by
    refine ⟨.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      (show IsEmbedding (Subtype.val ∘ inc) from IsEmbedding.subtypeVal),?_⟩
    have eq : range inc = {x : angle C.r | |x.val.1| < r ∧ |x.val.2| < r} :=
      Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact y.property.1,
        fun h => ⟨⟨x.val,h,x.property.2⟩,rfl⟩⟩
    rw [eq]
    exact (isOpen_lt (show Continuous (fun x : angle C.r => |x.val.1|) by fun_prop) continuous_const).inter (isOpen_lt (show Continuous (fun x : angle C.r => |x.val.2|) by fun_prop) continuous_const)
  let B : Corner P := ⟨C.R,r,C.large,hp,hr.trans C.small,by linarith [C.bound],
    C.b,C.full,C.agrees,C.opens,C.sides,C.j ∘ Prod.map id inc,
    C.patch.comp (IsOpenEmbedding.id.prodMap hi),
    fun x => C.old (x.1,⟨x.2.val,⟨x.2.property.1.1.trans hr,x.2.property.1.2.trans hr⟩,x.2.property.2⟩),
    fun x => C.block (x.1,⟨x.2.val,⟨x.2.property.1.1.trans hr,x.2.property.1.2.trans hr⟩,x.2.property.2⟩)⟩
  obtain ⟨s,hs,ht⟩ := exists_between B.pos
  obtain ⟨g,hg,ha,f,hf,he⟩ := seamRounding (half_pos hs) ((half_lt_self hs).trans ht)
  obtain ⟨j,hj,hj₁,hj₂⟩ := bandPatch P B.small (insideOpen (s/2)) (insideSub (half_pos hs))
  refine ⟨⟨B,s,hs,ht,g,hg,ha,f,hf,he,j,hj,hj₁,hj₂⟩,disjoint_left.mpr ?_⟩
  rintro _ ⟨p,hp,rfl⟩ h
  exact (avoid p h).not_ge hp


/- The rounding chart and the entire signed gluing band fit in this slab. -/
def support (D : Prepared P) : Set (L.X × unitInterval) :=
  footprint D ×ˢ {t | 1 - D.r ≤ t.val}

lemma offBottom (D : Prepared P) : Disjoint (support D) (range (Time.slice 0)) := by
  apply disjoint_left.mpr
  rintro _ h ⟨x,rfl⟩
  have e : 1 - D.r ≤ 0 := h.2
  linarith [D.small]


/- Use the same reversed collar for every framing. The omitted bottom
   slice is the only obstruction to an open product identification. -/
lemma fixedCollar (C : Cobordism A L) (W : ProductCylinder L) :
    ∃ i : L.X × unitInterval → C.W.X,
      Clean (Time.bulkBody W.S) C.W i (range (Time.slice 0)) ∧
      (∀ x, i (x,1) = C.outgoing.map x) ∧ Disjoint (range C.incoming.map) (range i) := by
  obtain ⟨I,J,_,w,dis⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  obtain ⟨H,hH,he⟩ := DCollar.scale (X := L.toBody) J 2 (1/2) (by norm_num)
    (by norm_num) (by rw [w]; norm_num)
  let t : unitInterval → Half H.width := fun x => ⟨1-x.val,sub_nonneg.mpr x.property.2,
    by rw [hH]; linarith [x.property.1]⟩
  let i := H.j ∘ Prod.map (id : L.X → L.X) t
  have ct : Continuous t := by unfold t; fun_prop
  have it : Function.Injective t := fun x y e =>
    by
      have h : 1-x.val = 1-y.val := congrArg Subtype.val e
      exact Subtype.ext (by linarith)
  have emb : IsEmbedding i := H.product.1.isEmbedding.comp
    (IsEmbedding.id.prodMap (ct.isClosedEmbedding it).isEmbedding)
  have top (x) : i (x,1) = C.outgoing.map x := by
    change H.j (x,t 1) = _
    rw [show t 1 = ⟨0,le_rfl,H.pos⟩ from Subtype.ext (sub_self 1),H.base]
  let := L.closed.1
  refine ⟨i,⟨emb,isCompact_range (continuous_id.prodMk continuous_const),?_,?_,?_⟩,top,?_⟩
  · let U := {p : L.X × Half H.width | p.2.val < 1}
    have eq : i '' (range (Time.slice 0))ᶜ = H.j '' U := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        have h : 0 < p.2.val := lt_of_le_of_ne p.2.property.1
          (fun e => hp ⟨p.1,Prod.ext rfl (Subtype.ext e)⟩)
        exact ⟨(p.1,t p.2),sub_lt_self _ h,rfl⟩
      rintro ⟨p,hp,rfl⟩
      change p.2.val < 1 at hp
      let x : unitInterval := ⟨1-p.2.val,(sub_pos.mpr hp).le,sub_le_self _ p.2.property.1⟩
      refine ⟨(p.1,x),?_,congrArg H.j (Prod.ext rfl (Subtype.ext (sub_sub_cancel _ _)))⟩
      rintro ⟨z,e⟩
      exact (sub_pos.mpr hp).ne (congrArg (fun p : L.X × unitInterval => p.2.val) e)
    erw [eq]
    exact H.product.1.isOpenMap U (isOpen_lt (by fun_prop) continuous_const)
  · intro p _ n s f x _
    refine (W.product s f x).symm.trans (Iff.trans ?_
      (H.product.2 _ n s (Prod.map id t ∘ f) x rfl))
    exact and_congr Iff.rfl (goodOneSub (f := fun y => (f y).2.val)).symm
  · intro p hp
    change H.j (p.1,t p.2) ∈ boundary C.W.smooth ↔ p ∈ boundary W.S
    erw [H.inward,W.bd,mem_union,or_iff_right hp]
    exact ⟨fun h => ⟨p.1,Prod.ext rfl (Subtype.ext (sub_eq_zero.mp h))⟩,
      by rintro ⟨x,rfl⟩; exact sub_self 1⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨p,e⟩
    obtain ⟨q,_,eq⟩ := he (p.1,t p.2)
    exact disjoint_left.mp dis ⟨_,I.base x⟩ ⟨_,eq.symm.trans e⟩

lemma supported (D : Prepared P) (T : D.Atlas) (W : ProductCylinder L) :
    Local (T.attach W) (support D) := by
  let := L.closed.1
  let := L.smooth.topologicalManifold.hausdorff
  let := P.sep
  have cp : IsCompact (support D) := (footprint_compact D).prod
    (isClosed_le continuous_const continuous_subtype_val).isCompact
  have hs : range (topFoot a) ⊆ support D := by
    rintro _ ⟨z,rfl⟩
    exact ⟨foot_sub D (mem_range_self _),sub_le_self _ D.pos.le⟩
  have hl (p : Rim k q × leftHalf D.r) : left (L := L) D.small D.bound D.b p ∈ support D :=
    ⟨rounding_sub D p,sub_le_sub_left (abs_lt.mp p.2.property.1.1).2.le _⟩
  have miss (x) (hx : x ∉ support D) : P.old x ∉ range P.block := by
    rintro ⟨p,e⟩
    obtain ⟨w,hw,_⟩ := (P.meet _ _).mp e.symm
    exact hx (hs ⟨w,hw⟩)
  refine ⟨⟨P.left,cp,?_,?_,?_⟩,hs,?_,?_⟩
  · change IsOpen (P.old '' (support D)ᶜ)
    have eq : P.old '' (support D)ᶜ = (P.old '' support D ∪ range P.block)ᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ (h|h)
        · exact hx (P.left.injective.mem_set_image.mp h)
        · exact miss x hx h
      · intro hy
        obtain ⟨x,rfl⟩ := P.quotient.surjective y
        cases x with
        | inl x => exact ⟨x,fun h => hy (.inl ⟨x,h,rfl⟩),rfl⟩
        | inr p => exact (hy (.inr ⟨p,rfl⟩)).elim
    rw [eq]
    exact ((cp.image P.left.continuous).union (isCompact_range P.right.continuous)).isClosed.isOpen_compl
  · intro x hx
    refine (T.attach W).original x ?_ (fun h => hx (hs h))
    intro h
    obtain ⟨p,e⟩ := D.zone_sub h
    rcases splitAngle p with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact hx (P.left.injective ((D.old v).symm.trans e) ▸ hl v)
    · exact miss x hx ⟨_,(D.block v).symm.trans e⟩
  · intro x hx
    change P.old x ∈ boundary T.S ↔ x ∈ boundary W.S
    erw [T.boundary_eq,W.bd,mem_union,oldEnd]
    constructor
    · rintro (⟨v,e⟩|h)
      · exact Or.inl ⟨v,P.left.injective e⟩
      exact Or.inr ⟨x.1,Prod.ext rfl h.1.symm⟩
    · rintro (⟨v,rfl⟩|⟨v,rfl⟩)
      · exact Or.inl ⟨v,rfl⟩
      refine Or.inr ⟨rfl,?_⟩
      rintro ⟨z,_,rfl⟩
      exact hx (hs (mem_range_self z))
  · rintro _ ⟨p,rfl⟩
    exact hl p
  · intro z hz
    have ht := insideSub (k := k) (q := q) (half_pos D.spos)
    have ho := insideOpen (k := k) (q := q) (D.s/2)
    refine ⟨_,D.r,ho,not_not.mp (fun h => hz (D.zone_foot z h)),D.pos,ht,
      D.band,cylinderBand a D.small,diskBand D.small,?_,⟨D.bandOpen,T.bandPlot⟩,
      W.transfer (cylinderBandProduct a D.small ho ht),diskBandProduct D.small ho,
      bandBase a D.small,?_⟩
    · exact fun p => ⟨foot_sub D (mem_range_self _),sub_le_sub_left p.2.property.2.le _⟩
    intro p t ht
    rw [show t = plus p.2 from Subtype.ext ht.symm]
    refine ⟨D.plusEq p,fun v hv => ?_⟩
    rw [show v = minus p.2 from Subtype.ext hv]
    exact D.minusEq p

lemma cleanParam {X Y : Body.{u} (d+1)} {j : X.X → Y.X} {K : Set X.X}
    (h : Clean X Y j K) (F : Face X L) (dis : Disjoint (range F.map) K) :
    Param L.smooth Y.smooth (j ∘ F.map) := by
  let := L.closed.1
  let := X.smooth.topologicalManifold.hausdorff
  have pf := faceParam F
  have ef : IsEmbedding F.map :=
    ((continuous_iff_continuousAt.mpr fun x => (pf.sm x).1).isClosedEmbedding pf.inj).isEmbedding
  obtain ⟨T,hT,_⟩ := DCollar.full Y
  let l : L.X → boundary Y.smooth := fun x => ⟨j (F.map x),
    (h.bd _ (disjoint_left.mp dis (mem_range_self x))).mpr (F.incl x).property⟩
  have el : IsEmbedding l := .of_comp ((h.emb.comp ef).continuous.subtype_mk _)
    continuous_subtype_val (h.emb.comp ef)
  have hm : ∀ z, matchesAt (charts L.smooth) (charts T) l z := by
    intro z n s f x _
    exact ((Prepared.paramPlots pf ef f x).trans (h.sm _
      (disjoint_left.mp dis (mem_range_self _)) n s (F.map ∘ f) x rfl)).trans
      (Prepared.paramPlots (boundaryParam (W := Y) hT) IsEmbedding.subtypeVal (l ∘ f) x).symm
  exact (paramEmb (DGlue.embeddingOfMatches el (DGlue.smoothOfMatches el.continuous hm) hm)).comp
    (boundaryParam (W := Y) hT)


lemma mapParts (C : Cobordism A L) :
    (∀ x y, C.incoming.map x ≠ C.outgoing.map y) ∧
    boundary C.W.smooth = range C.incoming.map ∪ range C.outgoing.map := by
  constructor
  · exact fun x y e => disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext e.symm⟩
  ext x
  constructor
  · intro hx
    have h : (⟨x,hx⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
      C.cover.symm ▸ mem_univ _
    rcases h with ⟨p,e⟩|⟨p,e⟩
    · exact .inl ⟨p,congrArg Subtype.val e⟩
    · exact .inr ⟨p,congrArg Subtype.val e⟩
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact (C.incoming.incl p).property
    · exact (C.outgoing.incl p).property

/- The square removes the trace bottom. Any surviving point of the old
   outgoing face already belongs to the new upper face. -/
lemma installEnds (C : Cobordism A L) (Y : Cobordism L M)
    {Z : Body.{u} (d+1)}
    {i : L.X × unitInterval → C.W.X} {j : L.X × unitInterval → Y.W.X}
    {f : Y.W.X → Z.X} {g : C.W.X → Z.X} {K : Set (L.X × unitInterval)}
    (ej : IsEmbedding j) (sq : UnionSquare j i f g)
    (cf : Clean Y.W Z f (j '' range (Time.slice 0)))
    (cg : Clean C.W Z g (i '' K))
    (bd : boundary Z.smooth = Edge Y.W f (j '' range (Time.slice 0)) ∪ Edge C.W g (i '' K))
    (bot : ∀ x, j (x,0) = Y.incoming.map x)
    (top : ∀ x, i (x,1) = C.outgoing.map x)
    (away : Disjoint (range C.incoming.map) (range i)) :
    ∃ (F : Face Z A) (G : Face Z M), F.map = g ∘ C.incoming.map ∧ G.map = f ∘ Y.outgoing.map ∧
      Disjoint (range F.incl) (range G.incl) ∧ range F.incl ∪ range G.incl = univ := by
  have eq : j '' range (Time.slice 0) = range Y.incoming.map := by
    rw [← range_comp,show j ∘ Time.slice 0 = Y.incoming.map from funext bot]
  have hd : Disjoint (range Y.outgoing.map) (j '' range (Time.slice 0)) := by
    rw [eq]
    apply disjoint_left.mpr
    rintro _ ⟨y,rfl⟩ ⟨x,e⟩
    exact (mapParts Y).1 x y e
  have hc := away.mono_right (image_subset_range i K)
  refine makeEnds Z _ _ (cleanParam cg C.incoming hc) (cleanParam cf Y.outgoing hd) ?_ ?_
  · intro x y e
    obtain ⟨p,_,hp⟩ := sq.meet _ _ e.symm
    exact disjoint_left.mp away (mem_range_self x) ⟨p,hp⟩
  rw [bd]
  ext z
  constructor
  · rintro (⟨y,⟨hy,hn⟩,rfl⟩|⟨y,⟨hy,hn⟩,rfl⟩)
    · rw [(mapParts Y).2] at hy
      rw [eq] at hn
      obtain ⟨v,rfl⟩ := hy.resolve_left hn
      exact .inr ⟨v,rfl⟩
    rw [(mapParts C).2] at hy
    rcases hy with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact .inl ⟨v,rfl⟩
    have hj : j (v,1) ∉ j '' range (Time.slice 0) := by
      rintro ⟨_,⟨x,rfl⟩,e⟩
      exact zero_ne_one (congrArg Prod.snd (ej.injective e))
    have hb : j (v,1) ∈ boundary Y.W.smooth := by
      have h : f (j (v,1)) ∈ boundary Z.smooth := by
        rw [sq.eq,top]
        exact (cg.bd _ hn).mpr (C.outgoing.incl v).property
      exact (cf.bd _ hj).mp h
    rw [(mapParts Y).2] at hb
    rw [eq] at hj
    obtain ⟨w,hw⟩ := hb.resolve_left hj
    exact .inr ⟨w,(congrArg f hw).trans ((sq.eq (v,1)).trans (congrArg g (top v)))⟩
  · rintro (⟨x,rfl⟩|⟨y,rfl⟩)
    · exact .inr ⟨_,⟨(C.incoming.incl x).property,disjoint_left.mp hc (mem_range_self x)⟩,rfl⟩
    exact .inl ⟨_,⟨(Y.outgoing.incl y).property,disjoint_left.mp hd (mem_range_self y)⟩,rfl⟩


lemma changeFoot {X Y : Body.{u} (d+1)} {v w : Wall k q → X.X} {K : Set X.X}
    {t : Attachment X Y v} (h : Local t K) (e : v = w) :
    ∃ s : Attachment X Y w, Local s K ∧ s.old = t.old ∧ s.block = t.block := by
  subst w
  exact ⟨t,h,rfl,rfl⟩

theorem localTrace : localTraceType.{u} := by
  intro d A L C
  obtain ⟨W⟩ := productCylinder L
  obtain ⟨i,ci,top,away⟩ := fixedCollar C W
  refine ⟨i,ci.emb,top,?_⟩
  intro k q _ _ a F cp dis
  obtain ⟨P⟩ := topologicalTrace a
  obtain ⟨D,hD⟩ := prepareAway P F cp dis
  obtain ⟨T⟩ := D.atlas
  obtain ⟨Y⟩ := T.ends
  obtain ⟨z,hz,keep⟩ := padded D Y
  let := L.closed.1
  let : CompactSpace (Time.bulkBody W.S).X := inferInstanceAs (CompactSpace (L.X × unitInterval))
  let : CompactSpace T.body.X := P.compact
  let := C.compact
  have ht := supported D T W
  obtain ⟨Z,f,g,cZ,sq,cf,cg,bd⟩ := Patchwork.build ht ci (offBottom D)
  obtain ⟨t,lt,ot,bt⟩ := ht.transport ci (offBottom D) sq cf cg
  obtain ⟨s,ls,os,bs⟩ := changeFoot lt
    (show i ∘ topFoot a = C.outgoing.map ∘ a.a from funext fun p => top _)
  obtain ⟨U,V,hu,hv,sep,cov⟩ := installEnds C Y.cob (T.attach W).oldEmb sq cf cg bd
    (fun x => (congrFun Y.first x).symm) top away
  let E : Cobordism A Y.M := ⟨Z,cZ,U,V,sep,cov⟩
  have ho := os.trans ot
  have hb := bs.trans bt
  have old (x : complement a) : V.map (Y.replacement.keep x) = s.old (C.outgoing.map x.val) := by
    rw [hv,ho,← top]
    exact (congrArg f (Y.last (P.keep x))).trans (sq.eq (x.val,1))
  have new (p : Wall q k) : V.map (Y.replacement.insert p) = s.block (free p) := by
    rw [hv,hb]
    exact congrArg f (Y.last (P.insert p))
  let step : Step C.outgoing E.outgoing a := ⟨s,Y.replacement,old,new⟩
  exact ⟨Y.M,E,step,z,footprint D,i '' support D,
    (congrArg (· ∘ C.incoming.map) ho).trans hu.symm,ls,
    away.mono_right (image_subset_range _ _),footprint_compact D,hD,
    image_mono (fun _ h => ⟨h.1,mem_univ _⟩),hz,keep⟩

end JointTopology.Reorder.Sort

