import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.TraceCompare
open HandleData SmoothManifolds Set Filter Topology Function
universe u v
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}

def projection (P : Pushout W Y a) := Sum.elim P.old P.block

theorem descend (P : Pushout W Y a) (Q : Pushout W Z a) :
    ∃ e : Y.X → Z.X, Continuous e ∧ e ∘ projection P = projection Q := by
  have h : Surjective (projection P) := P.quotientMap.surjective
  obtain ⟨g,hg⟩ := h.hasRightInverse
  have fiber : ∀ i j, projection P i = projection P j → projection Q i = projection Q j := by
    rintro (x|p) (y|r) H
    · exact congrArg Q.old (P.oldEmb.injective H)
    · exact (Q.meet x r).mpr ((P.meet x r).mp H)
    · exact ((Q.meet y p).mpr ((P.meet y p).mp H.symm)).symm
    · exact congrArg Q.block (P.blockEmb.injective H)
  have eq : (projection Q ∘ g) ∘ projection P = projection Q :=
    funext fun i => fiber _ _ (hg _)
  refine ⟨_,P.quotientMap.continuous_iff.mpr ?_,eq⟩
  rw [show Sum.elim P.old P.block = projection P from rfl, eq]
  exact Q.quotientMap.continuous

theorem identify (P : Pushout W Y a) (Q : Pushout W Z a) :
    ∃ e : Y.X ≃ₜ Z.X, (∀ x, e (P.old x) = Q.old x) ∧
      ∀ p, e (P.block p) = Q.block p := by
  obtain ⟨e,he,E⟩ := descend P Q
  obtain ⟨g,hg,G⟩ := descend Q P
  have ge : LeftInverse g e := by
    intro y
    obtain ⟨i,rfl⟩ := (show Surjective (projection P) from P.quotientMap.surjective) y
    exact (congrArg g (congrFun E i)).trans (congrFun G i)
  have eg : RightInverse g e := by
    intro y
    obtain ⟨i,rfl⟩ := (show Surjective (projection Q) from Q.quotientMap.surjective) y
    exact (congrArg e (congrFun G i)).trans (congrFun E i)
  exact ⟨⟨⟨e,g,ge,eg⟩,he,hg⟩,fun x => congrFun E (.inl x),fun p => congrFun E (.inr p)⟩

theorem smooth_of_tests (e : Y.X → Z.X) (he : Continuous e)
    (h : ∀ m (s : Set (ModelData.Euclidean m)) (f : s → Y.X) (x : s),
      charts Y.smooth s f x → charts Z.smooth s (e ∘ f) x) :
    IsSmooth Y.smooth Z.smooth e := by
  intro y
  refine ⟨he.continuousAt,?_⟩
  intro c hc b hb hy hz
  have hp := CollarComparison.chart_symm_identity_plot (R := Y.smooth) hc (c.map_source hy)
  obtain ⟨U,ho,hu,G,hG,eg⟩ := (h _ _ _ _ hp).2 b hb (by rwa [comp_apply,c.left_inv hy])
  refine ⟨U,ho,hu,G,hG,?_⟩
  filter_upwards [(c.continuousAt hy).eventually eg,c.open_source.mem_nhds hy] with z ez hz'
  change G (c z).val = (b (e (c.symm (c z)))).val at ez
  rwa [c.left_inv hz'] at ez

theorem transfer {X : Type v} {P : Plots X} {i : X → Y.X} {j : X → Z.X}
    {e : Y.X → Z.X} {p : X} (hi : Injective i) (hn : range i ∈ 𝓝 (i p))
    (hm : matchesAt P (charts Y.smooth) i p) (hj : matchesAt P (charts Z.smooth) j p)
    (he : ∀ z, e (i z) = j z)
    {m : ℕ} {s : Set (ModelData.Euclidean m)} {f : s → Y.X} {x : s}
    (hf : charts Y.smooth s f x) (hx : f x = i p) : charts Z.smooth s (e ∘ f) x := by
  let : Nonempty X := ⟨p⟩
  let g := invFun i ∘ f
  have gx : g x = p := by simp [g,hx,leftInverse_invFun hi p]
  have eq : i ∘ g =ᶠ[𝓝 x] f := by
    rw [← hx] at hn
    filter_upwards [hf.1.preimage_mem_nhds hn] with t ht
    exact invFun_eq ht
  have hp := (hm _ _ g x gx).mpr (CollarComparison.charts_congr hf eq.symm)
  apply CollarComparison.charts_congr ((hj _ _ g x gx).mp hp)
  filter_upwards [eq] with t ht
  exact (he (g t)).symm.trans (congrArg e ht)

theorem cover (P : Pushout W Y a) (y : Y.X) :
    y ∈ range P.old ∨ y ∈ range P.block := by
  obtain ⟨x|p,h⟩ := P.quotientMap.surjective y
  · exact .inl ⟨x,h⟩
  · exact .inr ⟨p,h⟩

theorem regular [CompactSpace W.X] (S : Attachment W Y a) (T : Attachment W Z a)
    (e : Y.X → Z.X) (ho : ∀ x, e (S.old x) = T.old x)
    (hb : ∀ p, e (S.block p) = T.block p)
    {m : ℕ} {s : Set (ModelData.Euclidean m)} {f : s → Y.X} {x : s}
    (hf : charts Y.smooth s f x) (hs : f x ∉ S.rounding.zone)
    (ht : e (f x) ∉ T.rounding.zone) (ha : f x ∉ range (S.old ∘ a)) :
    charts Z.smooth s (e ∘ f) x := by
  let := Y.smooth.topologicalManifold.hausdorff
  rcases cover S.toPushout (f x) with ⟨w,hw⟩ | ⟨p,hp⟩
  · have hw' : w ∉ range a := by
      rintro ⟨z,rfl⟩
      exact ha ⟨z,hw⟩
    have hn : S.old w ∉ range S.block := by
      rintro ⟨p,hp⟩
      obtain ⟨z,hz,_⟩ := (S.meet w p).mp hp.symm
      exact hw' ⟨z,hz⟩
    have diskCompact (l : ℕ) : CompactSpace (Disk l) :=
      isCompact_iff_compactSpace.mp (by
        simpa [Metric.closedBall] using! isCompact_closedBall (0 : V l) 1)
    let := diskCompact k
    let := diskCompact q
    have hn' : range S.old ∈ 𝓝 (S.old w) :=
      mem_of_superset ((isCompact_range S.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds hn)
        (fun y hy => (cover S.toPushout y).resolve_right hy)
    rw [← hw] at hs ht
    rw [ho] at ht
    exact transfer S.oldEmb.injective hn' (S.original w hs hw') (T.original w ht hw') ho hf hw.symm
  · have hn : S.block p ∉ range S.old := by
      rintro ⟨w,hw⟩
      obtain ⟨z,rfl,_⟩ := (S.meet w p).mp hw
      exact ha ⟨z,hw.trans hp⟩
    have hp' : p ∉ range wall := by
      rintro ⟨z,rfl⟩
      exact hn ⟨a z,(S.meet _ _).mpr ⟨z,rfl,rfl⟩⟩
    have hn' : range S.block ∈ 𝓝 (S.block p) :=
      mem_of_superset ((isCompact_range S.oldEmb.continuous).isClosed.isOpen_compl.mem_nhds hn)
        (fun y hy => (cover S.toPushout y).resolve_left hy)
    rw [← hp] at hs ht
    rw [hb] at ht
    exact transfer S.blockEmb.injective hn' (S.added p hs hp') (T.added p ht hp') hb hf hp.symm

theorem zone_empty [IsEmpty (Rim k q)] (S : Attachment W Y a) :
    S.rounding.zone = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro y ⟨p,_,_⟩
  exact isEmptyElim p.1

theorem birth_smooth [CompactSpace W.X] [IsEmpty (HandleData.Sphere k)]
    (S : Attachment W Y a) (T : Attachment W Z a)
    (e : Y.X ≃ₜ Z.X) (ho : ∀ x, e (S.old x) = T.old x)
    (hb : ∀ p, e (S.block p) = T.block p) :
    IsSmooth Y.smooth Z.smooth e := by
  apply smooth_of_tests e e.continuous
  intro m s f x hf
  apply regular S T e ho hb hf
  · rw [zone_empty]
    exact notMem_empty _
  · rw [zone_empty]
    exact notMem_empty _
  · rintro ⟨z,_⟩
    exact isEmptyElim z.1

theorem sphere_zero : IsEmpty (HandleData.Sphere 0) := by
  refine ⟨fun x => ?_⟩
  have h := x.property
  rw [Subsingleton.elim x.val 0, norm_zero] at h
  exact zero_ne_one h

theorem compareBirth [CompactSpace W.X] (B : Set W.X) (hk : k = 0)
    (S : Attachment W Y a) (T : Attachment W Z a) :
    ∃ e : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth e ∧
      e '' (S.old '' B) = T.old '' B := by
  subst k
  let _ := sphere_zero
  obtain ⟨e,ho,hb⟩ := identify S.toPushout T.toPushout
  have hi := birth_smooth T S e.symm
    (fun w => e.symm_apply_eq.mpr (ho w).symm)
    (fun p => e.symm_apply_eq.mpr (hb p).symm)
  refine ⟨e,⟨birth_smooth S T e ho hb,e.symm,hi,e.symm_apply_apply,e.apply_symm_apply⟩,?_⟩
  rw [image_image]
  exact congrArg (fun g => g '' B) (funext ho)

namespace Graph
variable {P : Pushout W Y a} (R : Rounding P)

def coreSet : Set (angle R.radius) :=
  {p | |p.val.1| ≤ R.support ∧ |p.val.2| ≤ R.support}

theorem compact_box {b r : ℝ} (hbr : b < r) :
    IsCompact {p : angle r | |p.val.1| ≤ b ∧ |p.val.2| ≤ b} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  let I := Icc (-b) b
  have eq : Subtype.val '' {p : angle r | |p.val.1| ≤ b ∧ |p.val.2| ≤ b} =
      (I ×ˢ I) ∩ ({p : Plane | 0 ≤ p.1} ∪ {p : Plane | 0 ≤ p.2}) := by
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨abs_le.mp ht.1,abs_le.mp ht.2⟩,t.property.2⟩
    · rintro ⟨⟨hu,hv⟩,hh⟩
      have hu' := abs_le.mpr hu
      have hv' := abs_le.mpr hv
      exact ⟨⟨p,⟨hu'.trans_lt hbr,hv'.trans_lt hbr⟩,hh⟩,⟨hu',hv'⟩,rfl⟩
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))

theorem compact_core : IsCompact (coreSet R) := compact_box R.small

def Exterior (r : ℝ) : Prop :=
  R.support < r ∧ r < R.radius ∧ ∀ p : R.domain, p.val ∉ square r →
    (R.change.symm p).val = p.val

theorem exterior_exists : ∃ r, Exterior R r := by
  let g : angle R.radius → ℝ := fun p =>
    max |(R.change p).val.1| |(R.change p).val.2|
  have cg : Continuous g := by
    unfold g
    fun_prop
  have hr := R.pos.trans R.small
  have ne : (coreSet R).Nonempty := by
    refine ⟨⟨(0,0),⟨?_,?_⟩,Or.inl le_rfl⟩,?_,?_⟩ <;> simp [hr,R.pos.le]
  obtain ⟨p,_,hp⟩ := (compact_core R).exists_isMaxOn ne cg.continuousOn
  have bound : g p < R.radius := by
    have hh : ∀ z : R.domain, z.val ∈ square R.radius := by
      intro z
      exact (show z.val ∈ {p | p ∈ square R.radius ∧ R.graph (p.1 - p.2) ≤ p.1 + p.2} from (le_of_eq R.shape : R.domain ⊆ _) z.property).1
    exact max_lt (hh (R.change p)).1 (hh (R.change p)).2
  obtain ⟨r,h₁,h₂⟩ := exists_between (max_lt R.small bound)
  obtain ⟨hs,hg⟩ := max_lt_iff.mp h₁
  refine ⟨r,hs,h₂,?_⟩
  intro y hy
  have hout : (R.change.symm y).val ∉ square R.support := by
    intro h
    have h' : g (R.change.symm y) < r :=
      lt_of_le_of_lt (hp (show R.change.symm y ∈ coreSet R from ⟨h.1.le,h.2.le⟩)) hg
    unfold g at h'
    rw [R.change.apply_symm_apply] at h'
    exact hy (max_lt_iff.mp h')
  exact (R.fixed _ hout).symm.trans (congrArg Subtype.val (R.change.apply_symm_apply y))

variable {R} {r : ℝ}

theorem exterior_shape (h : Exterior R r) (p : Plane)
    (hp : p ∈ square R.radius) (ho : p ∉ square r) :
    R.graph (p.1 - p.2) ≤ p.1 + p.2 ↔ 0 ≤ p.1 ∨ 0 ≤ p.2 := by
  constructor
  · intro he
    have hd : p ∈ R.domain := by rw [R.shape]; exact ⟨hp,he⟩
    let y : R.domain := ⟨p,hd⟩
    have ha : p ∈ angle R.radius := by
      rw [← show (R.change.symm y).val = p from h.2.2 y ho]
      exact (R.change.symm y).property
    exact ha.2
  · intro ha
    let x : angle R.radius := ⟨p,hp,ha⟩
    have hx : x.val ∉ square R.support :=
      fun H => ho ⟨H.1.trans h.1,H.2.trans h.1⟩
    have hd := (R.change x).property
    rw [R.fixed x hx,R.shape] at hd
    exact hd.2

theorem outer_line (h : Exterior R r) {w t : ℝ}
    (lo : 2*r ≤ |w| + |t|) (hi : |w| + |t| < 2*R.radius) :
    R.graph w ≤ t ↔ -|w| ≤ t := by
  let p : Plane := ((t+w)/2,(t-w)/2)
  have test (b : ℝ) : p ∈ square b ↔ |w| + |t| < 2*b := by
    change |(t+w)/2| < b ∧ |(t-w)/2| < b ↔ _
    rw [abs_lt,abs_lt]
    rcases le_total 0 w with hw|hw <;> rcases le_total 0 t with ht|ht <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hw,ht] <;> constructor <;> intro H <;>
      repeat' first | constructor | linarith
  have eq := exterior_shape h p ((test _).mpr hi) (fun H => lo.not_gt ((test _).mp H))
  rw [show p.1 - p.2 = w by dsimp [p]; ring, show p.1+p.2 = t by dsimp [p]; ring] at eq
  rw [eq]
  dsimp [p]
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw]
    exact ⟨fun H => H.elim (by intro; linarith) (by intro; linarith),
      fun H => .inl (by linarith)⟩
  · rw [abs_of_nonpos hw]
    exact ⟨fun H => H.elim (by intro; linarith) (by intro; linarith),
      fun H => .inr (by linarith)⟩

theorem tail (h : Exterior R r) {w : ℝ} (lo : r ≤ |w|) (hi : |w| < R.radius) :
    R.graph w = -|w| := by
  apply le_antisymm
  · exact (outer_line h (w := w) (t := -|w|)
      (by rw [abs_neg,abs_abs]; linarith) (by rw [abs_neg,abs_abs]; linarith)).mpr le_rfl
  by_contra! H
  obtain ⟨t,ht,hu⟩ := exists_between (max_lt H (show |w|-2*R.radius < -|w| by linarith))
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
  have et := abs_of_neg (show t < 0 by linarith [abs_nonneg w])
  exact hu.not_ge ((outer_line h (w := w) (t := t)
    (by rw [et]; linarith) (by rw [et]; linarith)).mp ht₁.le)

theorem central (h : Exterior R r) {w : ℝ} (hw : |w| ≤ r) :
    |w| + |R.graph w| ≤ 2*r := by
  have hr := R.pos.trans h.1
  have hb := h.2.1
  have hu := (outer_line h (w := w) (t := 2*r-|w|)
    (by rw [abs_of_nonneg (by linarith : 0 ≤ 2*r-|w|)]; linarith)
    (by rw [abs_of_nonneg (by linarith : 0 ≤ 2*r-|w|)]; linarith)).mpr (by linarith)
  rcases hw.eq_or_lt with he | hl
  · rw [tail h he.ge (hw.trans_lt hb),abs_neg,abs_abs]; linarith
  have hd := (outer_line h (w := w) (t := |w|-2*r)
    (by rw [abs_of_neg (by linarith : |w|-2*r < 0)]; linarith)
    (by rw [abs_of_neg (by linarith : |w|-2*r < 0)]; linarith)).not.mpr (by linarith)
  exact le_of_sub_nonneg (by
    have := abs_le.mpr (show -(2*r-|w|) ≤ R.graph w ∧ R.graph w ≤ 2*r-|w| from
      ⟨by linarith [not_le.mp hd],hu⟩)
    linarith)

open scoped ContDiff
open private JointTopology.RoundCompare.rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

/-- A fiberwise smooth change in sum coordinates. The difference coordinate is fixed. -/
def Moves (b : ℝ) (g h : ℝ → ℝ) : Prop :=
  ∃ F G : Plane → ℝ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    ∀ w, StrictMono (fun t => F (w,t)) ∧
      (∀ t, G (w,F (w,t)) = t) ∧ (∀ t, F (w,G (w,t)) = t) ∧
      (∀ t, 2*b ≤ |w| + |t| → F (w,t) = t) ∧ F (w,g w) = h w

variable {b c : ℝ} {g h j : ℝ → ℝ}

theorem Moves.trans (A : Moves b g h) (B : Moves b h j) : Moves b g j := by
  obtain ⟨F,G,hF,hG,H⟩ := A
  obtain ⟨U,V,hU,hV,K⟩ := B
  refine ⟨fun p => U (p.1,F p),fun p => G (p.1,V p),
    hU.comp (contDiff_fst.prodMk hF),hG.comp (contDiff_fst.prodMk hV),?_⟩
  intro w
  obtain ⟨mf,gf,fg,fo,fe⟩ := H w
  obtain ⟨mu,vu,uv,uo,ue⟩ := K w
  exact ⟨mu.comp mf,fun t => by dsimp only; rw [vu,gf],fun t => by dsimp only; rw [fg,uv],
    fun t ht => by dsimp only; rw [fo t ht,uo t ht],by dsimp only; rw [fe,ue]⟩

theorem invert {F : Plane → ℝ} (hf : ContDiff ℝ ∞ F)
    (hd : ∀ w t, 0 < deriv (fun s => F (w,s)) t)
    (off : ∀ w t, 2*b ≤ |w| + |t| → F (w,t) = t)
    (eq : ∀ w, F (w,g w) = h w) : Moves b g h := by
  let f := fun w t => F (w,t)
  have mono (w) : StrictMono (f w) := strictMono_of_deriv_pos (hd w)
  have onto (w) : Surjective (f w) := by
    intro y
    let m := max (2*b) |y|
    have hm : 2*b ≤ m := le_max_left _ _
    have hy : |y| ≤ m := le_max_right _ _
    have mp := (abs_nonneg y).trans hy
    have h₁ : f w (-m) = -m := off _ _ (by rw [abs_neg,abs_of_nonneg mp]; linarith [abs_nonneg w])
    have h₂ : f w m = m := off _ _ (by rw [abs_of_nonneg mp]; linarith [abs_nonneg w])
    have cf : Continuous (f w) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (neg_le_self mp) cf.continuousOn
      (show y ∈ _ by rw [h₁,h₂]; exact abs_le.mp hy)
    exact ⟨z,hz⟩
  let G : Plane → ℝ := fun p => invFun (f p.1) p.2
  have right (w t) : F (w,G (w,t)) = t := rightInverse_invFun (onto w) t
  refine ⟨F,G,hf,?_,fun w => ⟨mono w,leftInverse_invFun (mono w).injective,right w,off w,eq w⟩⟩
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let L := fun z : Plane × ℝ => F (z.1.1,z.2) - z.1.2
  have d := hd p.1 (G p)
  have diff : DifferentiableAt ℝ (f p.1) (G p) := by
    have hDF := hf.differentiable (by simp)
    unfold f; fun_prop
  refine JointTopology.RoundCompare.rootSmooth (L := L) isOpen_univ (mem_univ _) (sub_eq_zero.mpr (right _ _)) ?_ ?_ ?_
  · unfold L
    fun_prop
  · exact (show 0 < deriv (fun t => f p.1 t - p.2) (G p) by
      rw [(diff.hasDerivAt.sub_const p.2).deriv]; exact d)
  · exact Eventually.of_forall fun z y _ hy =>
      (mono z.1).injective ((right z.1 z.2).trans (sub_eq_zero.mp hy).symm)

structure Cutoff (δ c : ℝ) where
  η : ℝ → ℝ
  smooth : ContDiff ℝ ∞ η
  center : η 0 = 1
  off : ∀ t, δ ≤ |t| → η t = 0
  small : ∀ t, c * |deriv η t| < 1

theorem cutoff {δ : ℝ} (hd : 0 < δ) : ∃ c > 0, Nonempty (Cutoff δ c) := by
  let η : ContDiffBump (0:ℝ) := ⟨δ/2,δ,by linarith,by linarith⟩
  have hs : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  obtain ⟨M,hM⟩ := η.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  have hn : ∀ᶠ x : ℝ in 𝓝 0, x*M < 1 :=
    (show ContinuousAt (fun x : ℝ => x*M) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨c,hc,hm⟩ := (Eventually.and self_mem_nhdsWithin (hn.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0 ∧ x*M < 1).exists
  refine ⟨c,hc,⟨η,hs,η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le),
    fun t h => η.zero_of_le_dist (by simpa [Real.dist_eq,η]),fun t => ?_⟩⟩
  have ht := hM t
  rw [Real.norm_eq_abs] at ht
  exact (mul_le_mul_of_nonneg_left ht (le_of_lt hc)).trans_lt hm

def Fits (r : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ w, |w| ≤ r → |w| + |g w| ≤ 2*r

theorem step (K : Cutoff (2*b-2*r) c) (hg : Fits r g) (hh : Fits r h)
    (agree : ∀ w, r ≤ |w| → g w = h w)
    (small : ∀ w, |h w - g w| ≤ c) : Moves b g h := by
  let F := fun p : Plane => p.2 + (h p.1 - g p.1) * K.η (p.2 - g p.1)
  have G := hg.1
  have H := hh.1
  have D := K.smooth
  refine invert (F := F) (by unfold F; fun_prop) ?_ ?_ ?_
  · intro w t
    have hd := (D.differentiable (by simp) (t-g w)).hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (g w))
    have ht := ((hasDerivAt_id' t).add (hd.const_mul (h w - g w))).deriv
    change deriv (fun s => s + (h w - g w) * K.η (s - g w)) t =
      1 + (h w - g w) * (deriv K.η (t-g w) * 1) at ht
    unfold F
    dsimp only
    rw [ht,mul_one]
    have bound : |(h w-g w)*deriv K.η (t-g w)| < 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (small w) (abs_nonneg _)).trans_lt (K.small _)
    linarith [(abs_lt.mp bound).1]
  · intro w t ht
    rcases le_total r |w| with hw|hw
    · simp [F,agree w hw]
    have hd : 2*b-2*r ≤ |t-g w| := by
      linarith [hg.2 w hw,abs_sub_abs_le_abs_sub t (g w)]
    simp [F,K.off _ hd]
  · intro w
    simp [F,K.center]

theorem interpolate (K : Cutoff (2*b-2*r) c) (hc : 0 < c) (m : ℕ)
    (hg : Fits r g) (hh : Fits r h) (agree : ∀ w, r ≤ |w| → g w = h w)
    (small : ∀ w, |h w - g w| ≤ (m+1:ℝ)*c) : Moves b g h := by
  induction m generalizing g h with
  | zero => exact step K hg hh agree (by simpa using small)
  | succ m ih =>
    let j := fun w => (g w+h w)/2
    have hj : Fits r j := by
      have G := hg.1
      have H := hh.1
      refine ⟨by unfold j; fun_prop,fun w hw => ?_⟩
      unfold j
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_add_le (g w) (h w),hg.2 w hw,hh.2 w hw]
    have bound (w) : |(h w-g w)/2| ≤ (m+1:ℝ)*c := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have H := small w
      rw [Nat.cast_succ] at H
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hc.le]
    apply Moves.trans (ih hg hj (by intro w hw; unfold j; rw [agree w hw]; ring) ?_)
      (ih hj hh (by intro w hw; unfold j; rw [agree w hw]; ring) ?_)
    all_goals intro w; convert bound w using 2; unfold j; ring

theorem move_of_fits (hr : r < b) (hg : Fits r g) (hh : Fits r h)
    (agree : ∀ w, r ≤ |w| → g w = h w) : Moves b g h := by
  obtain ⟨c,hc,⟨K⟩⟩ := cutoff (show 0 < 2*b-2*r by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*r/c)
  have hm' := (div_lt_iff₀ hc).mp hm
  apply interpolate K hc m hg hh agree
  intro w
  rcases le_total r |w| with hw|hw
  · rw [agree w hw,sub_self,abs_zero]; positivity
  exact (abs_sub _ _).trans (by linarith [hg.2 w hw,hh.2 w hw,abs_nonneg w])

/-- Replace an arbitrary admissible graph by a small mollified concave profile.
Beyond the horizontal chart interval retain the original extension. -/
theorem normalize (H : Exterior R r) (hr : r < b)
    {ε : ℝ} (he : ε ≤ r/2) (Q : RoundCompare.Profile ε) :
    ∃ h, Moves b R.graph h ∧ (∀ w, |w| < R.radius → h w = -Q.f w) ∧
      ∀ w, R.radius ≤ |w| → h w = R.graph w := by
  have rp := R.pos.trans H.1
  let η : ContDiffBump (0:ℝ) := ⟨r,R.radius,rp,H.2.1⟩
  let h := fun w => R.graph w + η w * (-Q.f w - R.graph w)
  have outer (w) (hw : R.radius ≤ |w|) : h w = R.graph w := by
    have hz := η.zero_of_le_dist (x := w) (by simpa [η,Real.dist_eq])
    simp [h,hz]
  have inner (w) (hw : |w| < R.radius) : h w = -Q.f w := by
    rcases le_total |w| r with h₁|h₁
    · have hz : η w = 1 := η.one_of_mem_closedBall (by
        simpa [Metric.mem_closedBall,Real.dist_eq,η])
      unfold h
      rw [hz]; ring
    · unfold h
      rw [tail H h₁ hw,Q.tail w (by linarith)]
      ring
  refine ⟨h,move_of_fits hr ⟨R.smooth,fun _ => central H⟩ ⟨?_,?_⟩ ?_,inner,outer⟩
  · have G := R.smooth
    have D := Q.smooth
    have E : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
    unfold h
    fun_prop
  · intro w hw
    obtain ⟨hl,hu⟩ := Q.bounds w
    rw [inner w (hw.trans_lt H.2.1),abs_neg,abs_of_nonneg ((abs_nonneg w).trans hl)]
    rcases le_total ε |w| with ht|ht
    · rw [Q.tail w ht]; linarith
    · linarith
  · intro w hw
    rcases lt_or_ge |w| R.radius with ht|ht
    · rw [inner w ht,tail H hw ht,Q.tail w (by linarith)]
    · exact (outer w ht).symm

def liftLine (F : Plane → ℝ) (p : Plane) : Plane :=
  let w := p.1 - p.2
  let t := F (w,p.1 + p.2)
  ((t+w)/2,(t-w)/2)

theorem lift_smooth {F : Plane → ℝ} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (liftLine F) := by
  unfold liftLine
  fun_prop

theorem difference (F : Plane → ℝ) (p : Plane) :
    (liftLine F p).1 - (liftLine F p).2 = p.1 - p.2 := by
  unfold liftLine; dsimp; ring

theorem total (F : Plane → ℝ) (p : Plane) :
    (liftLine F p).1 + (liftLine F p).2 = F (p.1-p.2,p.1+p.2) := by
  unfold liftLine; dsimp; ring

theorem undo {F G : Plane → ℝ} (h : ∀ w t, G (w,F (w,t)) = t) :
    LeftInverse (liftLine G) (liftLine F) := by
  intro p
  rw [liftLine,difference,total,h]
  ext <;> dsimp <;> ring

theorem square_iff (p : Plane) (r : ℝ) :
    p ∈ square r ↔ |p.1-p.2| + |p.1+p.2| < 2*r := by
  change |p.1| < r ∧ |p.2| < r ↔ _
  rw [abs_lt,abs_lt]
  rcases le_total 0 (p.1-p.2) with hw|hw <;> rcases le_total 0 (p.1+p.2) with ht|ht <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hw,ht] <;> constructor <;> intro H <;>
    repeat' first | constructor | linarith

theorem far (H : Exterior R r) {p : Plane} (hp : p ∈ square R.radius)
    (hw : R.radius ≤ |p.1-p.2|) : R.graph (p.1-p.2) ≤ p.1+p.2 := by
  have hi := (square_iff _ _).mp hp
  let w := p.1-p.2
  have h₁ : |w| - 2*R.radius < p.1+p.2 := by
    unfold w
    linarith [neg_le_abs (p.1+p.2)]
  have h₂ : |w| - 2*R.radius < 0 := by
    unfold w
    linarith [abs_nonneg (p.1+p.2)]
  obtain ⟨t,ht,hu⟩ := exists_between
    (lt_min (lt_min h₁ h₂) (show |w|-2*R.radius < |w|-2*r by linarith [H.2.1]))
  obtain ⟨htu,htr⟩ := lt_min_iff.mp hu
  obtain ⟨htp,htn⟩ := lt_min_iff.mp htu
  have hd : -|w| ≤ t := by change R.radius ≤ |w| at hw; linarith
  exact ((outer_line H (w := w) (t := t) (by rw [abs_of_neg htn]; linarith)
    (by rw [abs_of_neg htn]; linarith)).mpr hd).trans htp.le

theorem smooth_normalization (H : Exterior R r) (hr : r < b) (hb : b < R.radius)
    {ε : ℝ} (he : ε ≤ r/2) (Q : RoundCompare.Profile ε) :
    ∃ e : Plane ≃ₜ Plane, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ p, p ∉ square b → e p = p) ∧
      ∀ p, p ∈ R.domain ↔ e p ∈ Corners.rounded (fun w => -Q.f w) R.radius := by
  obtain ⟨h,⟨F,G,hf,hg,A⟩,hi,ho⟩ := normalize H hr he Q
  let e : Plane ≃ₜ Plane :=
    ⟨⟨liftLine F,liftLine G,undo (fun w => (A w).2.1),undo (fun w => (A w).2.2.1)⟩,
      (lift_smooth hf).continuous,(lift_smooth hg).continuous⟩
  have fixed (p) (hp : p ∉ square b) : e p = p := by
    change liftLine F p = p
    rw [liftLine,(A _).2.2.2.1 _ (le_of_not_gt (mt (square_iff p b).mpr hp))]
    ext <;> dsimp <;> ring
  have outside (p) (hp : p ∉ square R.radius) : e p = p :=
    fixed p (fun h => hp ⟨h.1.trans hb,h.2.trans hb⟩)
  refine ⟨e,lift_smooth hf,lift_smooth hg,fixed,?_⟩
  intro p
  have sq : p ∈ square R.radius ↔ e p ∈ square R.radius := by
    constructor
    · intro hp
      by_contra hn
      exact hn ((e.injective (outside _ hn)).symm ▸ hp)
    · intro hp
      by_contra hn
      rw [outside _ hn] at hp; exact hn hp
  rw [R.shape]
  change (p ∈ square R.radius ∧ R.graph (p.1-p.2) ≤ p.1+p.2) ↔
    (e p ∈ square R.radius ∧ -Q.f ((e p).1-(e p).2) ≤ (e p).1+(e p).2)
  rw [sq]
  apply and_congr_right
  intro hp
  have eq : h ((e p).1-(e p).2) ≤ (e p).1+(e p).2 ↔
      -Q.f ((e p).1-(e p).2) ≤ (e p).1+(e p).2 := by
    rcases lt_or_ge |(e p).1-(e p).2| R.radius with hw|hw
    · rw [hi _ hw]
    · rw [ho _ hw]
      refine iff_of_true (far H hp hw) ?_
      have hh := (square_iff _ _).mp hp
      linarith [(Q.bounds ((e p).1-(e p).2)).1,neg_le_abs ((e p).1+(e p).2)]
  rw [← eq]
  change _ ↔ h ((liftLine F p).1-(liftLine F p).2) ≤ (liftLine F p).1+(liftLine F p).2
  rw [difference,total,← (A _).2.2.2.2]
  exact (A _).1.le_iff_le.symm


theorem arbitrarily_small (R : Rounding P) (δ : ℝ) (hd : 0 < δ) :
    ∃ ε b : ℝ, 0 < ε ∧ ε < δ ∧ R.support < b ∧ b < R.radius ∧
      ∃ (Q : RoundCompare.Profile ε) (e : Plane ≃ₜ Plane),
        ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
        (∀ p, p ∉ square b → e p = p) ∧
        ∀ p, p ∈ R.domain ↔ e p ∈ Corners.rounded (fun w => -Q.f w) R.radius := by
  obtain ⟨r,H⟩ := exterior_exists R
  obtain ⟨b,hr,hb⟩ := exists_between H.2.1
  have rp := R.pos.trans H.1
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min hd (show 0 < r/2 by linarith))
  obtain ⟨f,hs,_,hf,_⟩ := DRound.exists_rounding ε he
  let Q : RoundCompare.Profile ε :=
    ⟨f,hs,fun w => ⟨(hf w).1,(hf w).2.1⟩,fun w => (hf w).2.2.1,fun w => (hf w).2.2.2⟩
  exact ⟨ε,b,he,(lt_min_iff.mp he').1,H.1.trans hr,hb,Q,
    smooth_normalization H hr hb (lt_min_iff.mp he').2.le Q⟩

end Graph

theorem left_away (S : Attachment W Y a) {B : Set W.X}
    (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a)) (p : Rim k q × leftHalf S.rounding.radius) :
    S.rounding.left p ∉ B := by
  intro hp
  have hz := (S.rounding.leftFace p).mp (bd hp)
  let R := S.rounding
  have hr := R.pos.trans R.small
  let I := Ioo (-R.radius) R.radius
  let arg : I → Rim k q × leftHalf R.radius := fun t =>
    (p.1,⟨(0,t.val),⟨by change |(0:ℝ)| < _; rwa [abs_zero],abs_lt.mpr t.property⟩,le_rfl⟩)
  let f : I → boundary W.smooth :=
    fun t => ⟨R.left (arg t),(R.leftFace _).mpr rfl⟩
  have cf : Continuous f := by
    have ca : Continuous arg := by unfold arg; fun_prop
    exact (R.leftProduct.1.continuous.comp ca).subtype_mk _
  let y : I := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  have ey : arg y = p := Prod.ext rfl (Subtype.ext (Prod.ext hz.symm rfl))
  have H := cl.preimage cf
  have h : (f ⁻¹' ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B)) = univ := by
    let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    apply H.eq_univ
    exact ⟨y,show R.left (arg y) ∈ B by rw [ey]; exact hp⟩
  let t : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  have ht : R.left (arg t) ∈ B :=
    show t ∈ f ⁻¹' ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B) by rw [h]; trivial
  let z : Rim k q × quadrant R.radius :=
    (p.1,⟨(0,0),(arg t).2.property.1,le_rfl,le_rfl⟩)
  have meet : S.old (R.left (arg t)) = S.block (R.right z) :=
    (R.oldChart (arg t)).trans (R.blockChart z).symm
  obtain ⟨w,hw,_⟩ := (S.meet _ _).mp meet
  exact disjoint_left.mp ha ht ⟨w,hw⟩

theorem chart_away (S : Attachment W Y a) {B : Set W.X}
    (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a)) :
    Disjoint (S.old '' B) (range S.rounding.chart) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨⟨z,y⟩,hy⟩
  let R := S.rounding
  let p := R.change.symm y
  have eq : R.chart (z,R.change p) = S.old x := by
    unfold p
    rw [R.change.apply_symm_apply]
    exact hy
  by_cases hu : 0 ≤ p.val.1
  · let l : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,hu⟩)
    have el : R.left l = x := S.oldEmb.injective ((R.oldChart l).trans eq)
    exact left_away S bd cl ha l (el.symm ▸ hx)
  · let l : Rim k q × quadrant R.radius :=
      (z,⟨p.val,p.property.1,le_of_not_ge hu,p.property.2.resolve_left hu⟩)
    obtain ⟨w,hw,_⟩ := (S.meet x (R.right l)).mp ((R.blockChart l).trans eq).symm
    exact disjoint_left.mp ha hx ⟨w,hw⟩

section Extension
variable {X : Type v} {D : Type u} [TopologicalSpace X] [TopologicalSpace D]
  [T2Space D] {i : X → D} {K : Set X}

private theorem extend_map (hi : IsOpenEmbedding i) (hk : IsCompact K)
    (e : X ≃ₜ X) (fix : ∀ x, x ∉ K → e x = x) :
    ∃ F : D → D, Continuous F ∧ (∀ x, F (i x) = i (e x)) ∧
      ∀ y, y ∉ i '' K → F y = y := by
  classical
  let F := fun y => if h : y ∈ range i then i (e h.choose) else y
  have eq (x) : F (i x) = i (e x) := by
    have h : i x ∈ range i := mem_range_self x
    unfold F
    rw [dite_eq_left h,hi.injective h.choose_spec]
  have out (y) (hy : y ∉ i '' K) : F y = y := by
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      rw [eq,fix x (fun hx => hy ⟨x,hx,rfl⟩)]
    · exact dite_eq_right h
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,eq,out⟩
  intro y
  by_cases h : y ∈ range i
  · obtain ⟨x,rfl⟩ := h
    rw [← hi.continuousAt_iff,show F ∘ i = i ∘ e from funext eq]
    exact (hi.continuous.comp e.continuous).continuousAt
  · apply continuousAt_id.congr
    filter_upwards [(hk.image hi.continuous).isClosed.isOpen_compl.mem_nhds
      (show y ∉ i '' K from fun hy => h (image_subset_range _ _ hy))] with z hz
    exact (out z hz).symm

theorem extend_chart (hi : IsOpenEmbedding i) (hk : IsCompact K)
    (e : X ≃ₜ X) (fix : ∀ x, x ∉ K → e x = x) :
    ∃ F : D ≃ₜ D, (∀ x, F (i x) = i (e x)) ∧
      ∀ y, y ∉ i '' K → F y = y := by
  obtain ⟨f,hf,ef,of'⟩ := extend_map hi hk e fix
  obtain ⟨g,hg,eg,og⟩ := extend_map hi hk e.symm
    (fun x hx => e.symm_apply_eq.mpr (fix x hx).symm)
  refine ⟨⟨⟨f,g,?_,?_⟩,hf,hg⟩,ef,of'⟩
  · intro y
    by_cases h : y ∈ i '' K
    · obtain ⟨x,_,rfl⟩ := h
      rw [ef,eg,e.symm_apply_apply]
    · rw [of' y h,og y h]
  · intro y
    by_cases h : y ∈ i '' K
    · obtain ⟨x,_,rfl⟩ := h
      rw [eg,ef,e.apply_symm_apply]
    · rw [og y h,of' y h]

end Extension

namespace Resolution
open Corners
open scoped ContDiff
open private move inv_move cont_move small control oldGraph from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

/-- The same change on every sufficiently large square. -/
theorem common {s : ℝ} (hs : 0 < s) :
    ∃ (Q : RoundCompare.Profile (s/4)) (H : Plane ≃ₜ Plane),
      ∀ r : ℝ, s < r →
        (angle r = H ⁻¹' rounded (fun w => -Q.f w) r) ∧
        ∀ p ∈ angle r, p ∉ square s → H p = p := by
  obtain ⟨φ,hφ,_,h,_,_⟩ := DRound.exists_rounding (s/4) (by linarith)
  let Q : RoundCompare.Profile (s/4) :=
    ⟨φ,hφ,fun w => ⟨(h w).1,(h w).2.1⟩,fun w => (h w).2.2.1,fun w => (h w).2.2.2⟩
  let g := fun w : ℝ => -|w|
  let j := fun w => -φ w
  let c := fun w => g w + s/2
  have cg : Continuous g := by unfold g; fun_prop
  have cj : Continuous j := hφ.continuous.neg
  have cc : Continuous c := cg.add continuous_const
  have hg (w) : g w < c w := lt_add_of_pos_right _ (by positivity)
  have hj (w) : j w < c w := (neg_le_neg (h w).1).trans_lt (hg w)
  have sm : small s c g j := by
    intro w
    obtain ⟨hl,hu,_,ht⟩ := h w
    rcases lt_or_ge |w| (s/4) with hw|hw
    · right
      unfold c g j
      exact ⟨hw,by linarith,by linarith,by linarith [abs_nonneg w]⟩
    · exact Or.inl (congrArg Neg.neg (ht hw).symm)
  have rev : small s c j g := by
    intro w
    rcases sm w with e|⟨l,u,v,m⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨l,v,u,m⟩
  let H : Plane ≃ₜ Plane :=
    ⟨⟨move c g j,move c j g,inv_move hg hj,inv_move hj hg⟩,
      cont_move cc cg cj hg,cont_move cc cj cg hj⟩
  refine ⟨Q,H,fun r hr => ?_⟩
  rw [show angle r = rounded g r from oldGraph false r]
  refine ⟨?_,fun p hp ho => ((control hr hg hj sm p hp).2 ho).1⟩
  ext p
  refine ⟨fun hp => (control hr hg hj sm p hp).1,fun hp => ?_⟩
  have hx : H.symm (H p) ∈ rounded g r := (control hr hj hg rev (H p) hp).1
  rwa [H.symm_apply_apply] at hx

variable {P : Pushout W Y a} (R : Rounding P)

theorem sharp_open : IsOpenEmbedding (sharp R) :=
  R.product.1.comp (Homeomorph.isOpenEmbedding _)

theorem sharp_range : range (sharp R) = range R.chart :=
  ((Homeomorph.refl (Rim k q)).prodCongr R.change).surjective.range_comp R.chart

variable {m : ℕ} {D : Set (ModelData.Euclidean m)} {x : D}

theorem lift_germ {L : Type*} [TopologicalSpace L] {X : Type*} [TopologicalSpace X] {i : X → L}
    (hi : IsOpenEmbedding i) {f : D → L} (hf : ContinuousAt f x) (hx : f x ∈ range i) :
    ∃ g : D → X, ContinuousAt g x ∧ i ∘ g =ᶠ[𝓝 x] f := by
  obtain ⟨p,hp⟩ := hx
  let : Nonempty X := ⟨p⟩
  let g := invFun i ∘ f
  have he : i ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [hf.preimage_mem_nhds (hi.isOpen_range.mem_nhds ⟨p,hp⟩)] with z hz
    exact invFun_eq hz
  exact ⟨g,hi.isEmbedding.isInducing.continuousAt_iff.mpr (hf.congr he.symm),he⟩

theorem test_chart (H : Plane → Plane) {f : D → Y.X}
    {g : D → Rim k q × angle R.radius} (cg : ContinuousAt g x)
    (eq : sharp R ∘ g =ᶠ[𝓝 x] f) :
    tests R H D f x ↔ ambient (coord H) D g x := by
  refine ⟨fun h => h.2.2 g cg eq,fun h =>
    ⟨(((sharp_open R).continuous.continuousAt).comp cg).congr eq,
      fun hn => (hn ⟨g x,eq.eq_of_nhds⟩).elim,?_⟩⟩
  intro l _ el
  obtain ⟨U,ho,hx,G,hG,eg⟩ := h
  refine ⟨U,ho,hx,G,hG,eg.trans ?_⟩
  filter_upwards [eq.trans el.symm] with y hy
  exact congrArg (coord H) ((sharp_open R).injective hy)

theorem outside (H : Plane → Plane) {f : D → Y.X} (hn : f x ∉ range (sharp R)) :
    tests R H D f x ↔ charts Y.smooth D f x :=
  ⟨fun h => h.2.1 hn,fun h =>
    ⟨h.1,fun _ => h,fun g _ e => (hn ⟨g x,e.eq_of_nhds⟩).elim⟩⟩

theorem plane_plot {X : Type*} {i j : X → V k × V q × Plane} {f : D → X}
    {E : Plane → Plane} (he : ContDiff ℝ ∞ E)
    (eq : ∀ p, j p = ((i p).1,(i p).2.1,E (i p).2.2))
    (h : ambient i D f x) : ambient j D f x := by
  obtain ⟨U,ho,hx,G,hG,e⟩ := h
  refine ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,E (G y).2.2),
    hG.fst.prodMk (hG.snd.fst.prodMk (he.comp_contDiffOn hG.snd.snd)),?_⟩
  filter_upwards [e] with y hy
  change G y.val = i (f y) at hy
  simp only [hy,comp_apply,eq]

theorem realize {s b : ℝ} (hs : s < b) (hb : b < R.radius)
    (hR : R.support < b)
    (H E : Plane ≃ₜ Plane) (hE : ContDiff ℝ ∞ E) (hI : ContDiff ℝ ∞ E.symm)
    (hf : ∀ p, p ∉ square b → E p = p)
    (hh : ∀ p ∈ angle R.radius, p ∉ square s → H p = p)
    (he : ∀ p, p ∈ angle R.radius ↔ E.symm (H p) ∈ R.domain) :
    ∃ F : Y.X ≃ₜ Y.X, (∀ y, y ∉ range (sharp R) → F y = y) ∧
      ∀ y, matchesAt (tests R H) (charts Y.smooth) F y := by
  let := Y.smooth.topologicalManifold.hausdorff
  let C := (H.trans E.symm).sets
    (show angle R.radius = (H.trans E.symm) ⁻¹' R.domain from Set.ext he)
  let A := C.trans R.change.symm
  let J := (Homeomorph.refl (Rim k q)).prodCongr A
  let K := (univ : Set (Rim k q)) ×ˢ
    {p : angle R.radius | |p.val.1| ≤ b ∧ |p.val.2| ≤ b}
  have sphereCompact (l : ℕ) : CompactSpace (HandleData.Sphere l) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V l) 1)
  let := sphereCompact k
  let := sphereCompact q
  have hk : IsCompact K := isCompact_univ.prod (Graph.compact_box hb)
  have fixed (p) (hp : p ∉ K) : J p = p := by
    have hn : p.2.val ∉ square b := fun h => hp ⟨trivial,h.1.le,h.2.le⟩
    refine Prod.ext rfl ?_
    change R.change.symm (C p.2) = p.2
    apply R.change.symm_apply_eq.mpr
    apply Subtype.ext
    change E.symm (H p.2.val) = (R.change p.2).val
    rw [R.fixed _ (fun h => hn ⟨h.1.trans hR,h.2.trans hR⟩),
      hh _ p.2.property (fun h => hn ⟨h.1.trans hs,h.2.trans hs⟩)]
    exact E.symm_apply_eq.mpr (hf _ hn).symm
  obtain ⟨F,eq,out⟩ := extend_chart (sharp_open R) hk J fixed
  have off (y) (hy : y ∉ range (sharp R)) : F =ᶠ[𝓝 y] id := by
    have hn : y ∉ sharp R '' K := fun h => hy (image_subset_range _ _ h)
    filter_upwards [(hk.image (sharp_open R).continuous).isClosed.isOpen_compl.mem_nhds hn] with z hz
    exact out z hz
  refine ⟨F,fun y hy => (off y hy).eq_of_nhds,?_⟩
  intro _ m D f x _
  have iff (cf : ContinuousAt f x) : tests R H D f x ↔ charts Y.smooth D (F ∘ f) x := by
    by_cases hy : f x ∈ range (sharp R)
    · obtain ⟨g,cg,eg⟩ := lift_germ (sharp_open R) cf hy
      let l := fun t => ((g t).1,C (g t).2)
      have el : R.chart ∘ l =ᶠ[𝓝 x] F ∘ f := by
        filter_upwards [eg] with t ht
        change sharp R (g t) = f t at ht
        rw [comp_apply,comp_apply,← ht,eq]
        change R.chart ((g t).1,C (g t).2) =
          R.chart ((g t).1,R.change (R.change.symm (C (g t).2)))
        rw [R.change.apply_symm_apply]
      have em := R.product.2 (l x) m D l x rfl
      rw [test_chart R H cg eg]
      have ec : charts Y.smooth D (F ∘ f) x ↔ charts Y.smooth D (R.chart ∘ l) x :=
        ⟨fun h => CollarComparison.charts_congr h el.symm,fun h => CollarComparison.charts_congr h el⟩
      refine Iff.trans ?_ (em.trans ec.symm)
      let i := fun p : Rim k q × angle R.radius =>
        (p.1.1.val,p.1.2.val,E.symm (H p.2.val))
      change ambient (coord H) D g x ↔ ambient i D g x
      exact ⟨plane_plot hI (fun p => rfl),plane_plot hE (fun p => by
        simp only [coord,i,E.apply_symm_apply])⟩
    · have ef : F ∘ f =ᶠ[𝓝 x] f := cf.eventually (off _ hy)
      rw [outside R H hy]
      exact ⟨fun h => CollarComparison.charts_congr h ef.symm,fun h => CollarComparison.charts_congr h ef⟩
  exact ⟨fun h => (iff h.1).mp h,fun h =>
    (iff (F.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

def Realized (H : Plane → Plane) : Prop :=
  ∃ F : Y.X ≃ₜ Y.X, (∀ y, y ∉ range (sharp R) → F y = y) ∧
    ∀ y, matchesAt (tests R H) (charts Y.smooth) F y

theorem realizable {s r : ℝ} (hr : Graph.Exterior R r) (hs : s < r) (hs' : 0 < s)
    (Q : RoundCompare.Profile (s/4)) (H : Plane ≃ₜ Plane)
    (h : angle R.radius = H ⁻¹' rounded (fun w => -Q.f w) R.radius)
    (fix : ∀ p ∈ angle R.radius, p ∉ square s → H p = p) : Realized R H := by
  obtain ⟨b,hb,hb'⟩ := exists_between hr.2.1
  obtain ⟨E,he,hi,hf,hd⟩ := Graph.smooth_normalization hr hb hb' (by linarith : s/4 ≤ r/2) Q
  apply realize R (hs.trans hb) hb' (hr.1.trans hb) H E he hi hf fix
  intro p
  rw [h,hd,E.apply_symm_apply]
  rfl

theorem test_far {s δ : ℝ} (hs : s < δ) {H : Plane → Plane}
    (fix : ∀ p ∈ angle R.radius, p ∉ square s → H p = p)
    {f : D → Y.X} (cf : ContinuousAt f x) (hn : f x ∉ tube R δ) :
    tests R H D f x ↔ tests R id D f x := by
  by_cases hy : f x ∈ range (sharp R)
  · obtain ⟨g,cg,eg⟩ := lift_germ (sharp_open R) cf hy
    rw [test_chart R H cg eg,test_chart R id cg eg]
    have hq : (g x).2.val ∉ square δ := fun hh => hn ⟨g x,hh,eg.eq_of_nhds⟩
    have hd : ∀ᶠ y in 𝓝 x, (g y).2.val ∉ square s := by
      have c := continuous_subtype_val.continuousAt.comp cg.snd
      by_cases h₁ : |(g x).2.val.1| < δ
      · have h₂ : s < |(g x).2.val.2| :=
          hs.trans_le (le_of_not_gt fun t => hq ⟨h₁,t⟩)
        filter_upwards [continuousAt_const.eventually_lt c.snd.abs h₂] with y hy
        exact fun t => hy.not_ge t.2.le
      · have h₂ := hs.trans_le (le_of_not_gt h₁)
        filter_upwards [continuousAt_const.eventually_lt c.fst.abs h₂] with y hy
        exact fun t => hy.not_ge t.1.le
    have eq : coord H ∘ g =ᶠ[𝓝 x] coord id ∘ g := by
      filter_upwards [hd] with y hy
      simp only [comp_apply,coord,fix _ (g y).2.property hy,id_eq]
    constructor
    · rintro ⟨U,ho,hx,G,hG,e⟩
      exact ⟨U,ho,hx,G,hG,e.trans eq⟩
    · rintro ⟨U,ho,hx,G,hG,e⟩
      exact ⟨U,ho,hx,G,hG,e.trans eq.symm⟩
  · rw [outside R H hy,outside R id hy]

variable {P' : Pushout W Z a} (T : Rounding P')

/-- The map agrees with the product identification throughout a common square. -/
def Aligned (δ : ℝ) (e : Y.X ≃ₜ Z.X) : Prop :=
  δ < R.radius ∧ δ < T.radius ∧
    ∀ z p (hp : p ∈ angle R.radius) (hp' : p ∈ angle T.radius), p ∈ square δ →
      e (sharp R (z,⟨p,hp⟩)) = sharp T (z,⟨p,hp'⟩)

variable {R T} {δ : ℝ} {e : Y.X ≃ₜ Z.X}

theorem Aligned.symm (h : Aligned R T δ e) : Aligned T R δ e.symm :=
  ⟨h.2.1,h.1,fun z p hp hp' hd => e.symm_apply_eq.mpr (h.2.2 z p hp' hp hd).symm⟩

theorem Aligned.map (h : Aligned R T δ e)
    (p : Rim k q × angle R.radius) (hp : p.2.val ∈ square δ) :
    ∃ t : Rim k q × angle T.radius, t.1 = p.1 ∧ t.2.val = p.2.val ∧
      sharp T t = e (sharp R p) := by
  have ht : p.2.val ∈ angle T.radius :=
    ⟨⟨hp.1.trans h.2.1,hp.2.trans h.2.1⟩,p.2.property.2⟩
  exact ⟨(p.1,⟨p.2.val,ht⟩),rfl,rfl,(h.2.2 p.1 _ p.2.property ht hp).symm⟩

theorem Aligned.mapsTo (h : Aligned R T δ e) : MapsTo e (tube R δ) (tube T δ) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨t,_,ht,he⟩ := h.map p hp
  exact ⟨t,show t.2.val ∈ square δ by rw [ht]; exact hp,he⟩

theorem Aligned.test_near (h : Aligned R T δ e) (H : Plane → Plane)
    {f : D → Y.X} (cf : ContinuousAt f x) (hn : f x ∈ tube R δ) :
    tests R H D f x ↔ tests T H D (e ∘ f) x := by
  obtain ⟨g,cg,eg⟩ := lift_germ (sharp_open R) cf (image_subset_range _ _ hn)
  obtain ⟨l,cl,el⟩ := lift_germ (sharp_open T) (e.continuous.continuousAt.comp cf)
    (image_subset_range _ _ (h.mapsTo hn))
  rw [test_chart R H cg eg,test_chart T H cl el]
  have hp : (g x).2.val ∈ square δ := by
    obtain ⟨p,hp,ep⟩ := hn
    rw [(sharp_open R).injective (eg.eq_of_nhds.trans ep.symm : sharp R (g x) = sharp R p)]
    exact hp
  have he : coord H ∘ g =ᶠ[𝓝 x] coord H ∘ l := by
    have c := continuous_subtype_val.continuousAt.comp cg.snd
    filter_upwards [eg,el,c.fst.abs.eventually_lt continuousAt_const hp.1,
      c.snd.abs.eventually_lt continuousAt_const hp.2] with y hy hz hu hv
    obtain ⟨t,ht,ht',et⟩ := h.map (g y) ⟨hu,hv⟩
    have eq : l y = t := (sharp_open T).injective
      (hz.trans ((congrArg e hy).symm.trans et.symm))
    simp only [comp_apply,eq,coord,ht,ht']
  constructor
  · rintro ⟨U,ho,hx,G,hG,eq⟩
    exact ⟨U,ho,hx,G,hG,eq.trans he⟩
  · rintro ⟨U,ho,hx,G,hG,eq⟩
    exact ⟨U,ho,hx,G,hG,eq.trans he.symm⟩

/-- The remaining geometric comparison takes place entirely on sharp products. -/
def SharpComparison (R : Rounding P) (T : Rounding P') (e : Y.X ≃ₜ Z.X) : Prop :=
  ∃ δ > 0, Aligned R T δ e ∧
    ∀ y, y ∉ tube R δ → matchesAt (tests R id) (tests T id) e y

theorem rounded_tests (hc : SharpComparison R T e) :
    ∃ H : Plane → Plane, Realized R H ∧ Realized T H ∧
      ∀ y, matchesAt (tests R H) (tests T H) e y := by
  obtain ⟨δ,hd,ha,hm⟩ := hc
  obtain ⟨r,hr⟩ := Graph.exterior_exists R
  obtain ⟨t,ht⟩ := Graph.exterior_exists T
  obtain ⟨s,hs,hu⟩ := exists_between
    (lt_min hd (lt_min (R.pos.trans hr.1) (T.pos.trans ht.1)))
  obtain ⟨hsd,hsr,hst⟩ := (show s < δ ∧ s < r ∧ s < t by simpa [lt_min_iff] using hu)
  obtain ⟨Q,H,hH⟩ := common hs
  obtain ⟨er,fr⟩ := hH R.radius (hsd.trans ha.1)
  obtain ⟨et,ft⟩ := hH T.radius (hsd.trans ha.2.1)
  refine ⟨H,realizable R hr hsr hs Q H er fr,realizable T ht hst hs Q H et ft,?_⟩
  intro _ m D f x _
  by_cases cf : ContinuousAt f x
  · by_cases hn : f x ∈ tube R δ
    · exact ha.test_near H cf hn
    · have hn' : (e ∘ f) x ∉ tube T δ :=
        fun h => hn (by simpa using ha.symm.mapsTo h)
      exact (test_far R hsd fr cf hn).trans
        ((hm _ hn m D f x rfl).trans (test_far T hsd ft
          (e.continuous.continuousAt.comp cf) hn').symm)
  · exact ⟨fun h => (cf h.1).elim,fun h =>
      (cf (e.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).elim⟩

theorem diffeo_of_tests (h : ∀ y, matchesAt (charts Y.smooth) (charts Z.smooth) e y) :
    IsDiffeomorphism Y.smooth Z.smooth e := by
  refine ⟨smooth_of_tests e e.continuous (fun m D f x => (h _ m D f x rfl).mp),
    e.symm,smooth_of_tests e.symm e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩
  intro m D f x hf
  apply (h _ m D (e.symm ∘ f) x rfl).mpr
  rwa [← comp_assoc,Homeomorph.self_comp_symm,id_comp]

theorem realized_compare (hc : SharpComparison R T e) :
    ∃ d : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth d ∧
      ∀ y, y ∉ range (sharp R) → e y ∉ range (sharp T) → d y = e y := by
  obtain ⟨H,⟨F,hF,mF⟩,⟨G,hG,mG⟩,he⟩ := rounded_tests hc
  let d := (F.symm.trans e).trans G
  refine ⟨d,diffeo_of_tests (e := d) ?_,?_⟩
  · intro y m D f x _
    have hf := (mF _ m D (F.symm ∘ f) x rfl).symm
    rw [← comp_assoc,Homeomorph.self_comp_symm,id_comp] at hf
    exact hf.trans ((he _ m D (F.symm ∘ f) x rfl).trans
      (mG _ m D (e ∘ F.symm ∘ f) x rfl))
  · intro y hy hz
    change G (e (F.symm y)) = e y
    rw [F.symm_apply_eq.mpr (hF y hy).symm,hG _ hz]

end Resolution

open Resolution

theorem compare_of_sharp (S : Attachment W Y a) (T : Attachment W Z a)
    {B : Set W.X} (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a)) {e : Y.X ≃ₜ Z.X}
    (hc : SharpComparison S.rounding T.rounding e)
    (hm : e '' (S.old '' B) = T.old '' B) :
    ∃ d : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth d ∧
      d '' (S.old '' B) = T.old '' B := by
  obtain ⟨d,hd,h⟩ := realized_compare hc
  refine ⟨d,hd,(Set.EqOn.image_eq ?_).trans hm⟩
  intro y hy
  apply h y
  · rw [sharp_range]
    exact disjoint_left.mp (chart_away S bd cl ha) hy
  · rw [sharp_range]
    exact disjoint_left.mp (chart_away T bd cl ha) (hm ▸ mem_image_of_mem e hy)

namespace Resolution
variable {P : Pushout W Y a} {m : ℕ} {D : Set (ModelData.Euclidean m)} {x : D}

theorem test_congr (R : Rounding P) {f g : D → Y.X}
    (h : tests R id D f x) (e : f =ᶠ[𝓝 x] g) : tests R id D g x :=
  ⟨h.1.congr e,fun hn => CollarComparison.charts_congr
    (h.2.1 (by rwa [e.eq_of_nhds])) e,fun l cl el => h.2.2 l cl (el.trans e.symm)⟩

def LocalTests {X : Type*} [TopologicalSpace X] (L : Plots X) : Prop :=
  ∀ {m : ℕ} {D : Set (ModelData.Euclidean m)} {x : D} {f g : D → X},
    L D f x → ContinuousAt f x ∧ (f =ᶠ[𝓝 x] g → L D g x)

theorem manifold_local (W : Body.{u} n) : LocalTests (charts W.smooth) :=
  fun h => ⟨h.1,CollarComparison.charts_congr h⟩

theorem block_local (k q : ℕ) : LocalTests (handlePlots k q) := by
  intro m D x f g h
  obtain ⟨U,ho,hx,G,hG,e⟩ := h
  have c := (hG.continuousOn.continuousAt (ho.mem_nhds hx)).comp
    (continuous_subtype_val.continuousAt (x := x))
  have cf := c.congr e
  refine ⟨?_,fun eg => ⟨U,ho,hx,G,hG,e.trans (eg.fun_comp _)⟩⟩
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).isInducing.continuousAt_iff.mpr cf

theorem from_half {X : Type*} [TopologicalSpace X] {L : Plots X}
    (R : Rounding P) (hL : LocalTests L) {i : X → Y.X} (hi : IsEmbedding i)
    {E : Set Plane} {j : Rim k q × E → X}
    (hj : openProduct (seamPlots k q E) L j)
    (sub : E ⊆ angle R.radius)
    (eq : ∀ p, i (j p) = sharp R (p.1,inclusion sub p.2))
    {p : X} (hp : p ∈ range j) : matchesAt L (tests R id) i p := by
  intro m D f x hx
  have aux (cf : ContinuousAt f x) : L D f x ↔ tests R id D (i ∘ f) x := by
    obtain ⟨g,cg,eg⟩ := lift_germ hj.1 cf (hx.symm ▸ hp)
    let l := fun y => ((g y).1,inclusion sub (g y).2)
    have cl : ContinuousAt l x := cg.fst.prodMk ((continuous_inclusion sub).continuousAt.comp cg.snd)
    have el : sharp R ∘ l =ᶠ[𝓝 x] i ∘ f := by
      filter_upwards [eg] with y hy
      exact (eq (g y)).symm.trans (congrArg i hy)
    refine Iff.trans ?_ (test_chart R id cl el).symm
    have mh := hj.2 _ m D g x rfl
    exact ⟨fun h => mh.mpr ((hL h).2 eg.symm),fun h => (hL (mh.mp h)).2 eg⟩
  exact ⟨fun h => (aux (hL (g := f) h).1).mp h,fun h =>
    (aux (hi.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

theorem sides (R : Rounding P) (p : Rim k q × angle R.radius) :
    (∃ l, P.old (R.left l) = sharp R p) ∨
    (∃ r, P.block (R.right r) = sharp R p) := by
  by_cases h : 0 ≤ p.2.val.1
  · exact .inl ⟨(p.1,⟨p.2.val,p.2.property.1,h⟩),R.oldChart _⟩
  · exact .inr ⟨(p.1,⟨p.2.val,p.2.property.1,le_of_not_ge h,
      p.2.property.2.resolve_left h⟩),R.blockChart _⟩

theorem sharp_original (S : Attachment W Y a) (w : W.X) (hw : w ∉ range a) :
    matchesAt (charts W.smooth) (tests S.rounding id) S.old w := by
  by_cases hy : S.old w ∈ range (sharp S.rounding)
  · obtain ⟨p,hp⟩ := hy
    rcases sides S.rounding p with ⟨l,hl⟩ | ⟨r,hr⟩
    · exact from_half S.rounding (manifold_local W) S.oldEmb S.rounding.leftProduct
        (fun _ h => ⟨h.1,.inl h.2⟩) S.rounding.oldChart
        ⟨l,S.oldEmb.injective (hl.trans hp)⟩
    · obtain ⟨z,hz,_⟩ := (S.meet _ _).mp (hr.trans hp).symm
      exact (hw ⟨z,hz⟩).elim
  · have hz : S.old w ∉ S.rounding.zone := by
      rw [sharp_range] at hy
      exact fun h => hy (image_subset_range _ _ h)
    intro m D f x hx
    exact (S.original w hz hw m D f x hx).trans
      (outside S.rounding id (f := S.old ∘ f) (x := x) (by rwa [comp_apply,hx])).symm

theorem sharp_added (S : Attachment W Y a) (p : Handle k q) (hp : p ∉ range wall) :
    matchesAt (handlePlots k q) (tests S.rounding id) S.block p := by
  by_cases hy : S.block p ∈ range (sharp S.rounding)
  · obtain ⟨z,hz⟩ := hy
    rcases sides S.rounding z with ⟨l,hl⟩ | ⟨r,hr⟩
    · obtain ⟨u,_,hu⟩ := (S.meet _ _).mp (hl.trans hz)
      exact (hp ⟨u,hu⟩).elim
    · exact from_half S.rounding (block_local k q) S.blockEmb S.rounding.rightProduct
        (fun _ h => ⟨h.1,.inr h.2.2⟩) S.rounding.blockChart
        ⟨r,S.blockEmb.injective (hr.trans hz)⟩
  · have hz : S.block p ∉ S.rounding.zone := by
      rw [sharp_range] at hy
      exact fun h => hy (image_subset_range _ _ h)
    intro m D f x hx
    exact (S.added p hz hp m D f x hx).trans
      (outside S.rounding id (f := S.block ∘ f) (x := x) (by rwa [comp_apply,hx])).symm

variable {P' : Pushout W Z a} {R : Rounding P} {T : Rounding P'}

/-- Compare on one summand at a point where that summand contains a neighborhood. -/
theorem through_piece {X : Type*} {L : Plots X} {i : X → Y.X} {j : X → Z.X}
    {p : X} {E : X → X} {e : Y.X ≃ₜ Z.X}
    (hi : Injective i) (hn : range i ∈ 𝓝 (i p))
    (mi : matchesAt L (tests R id) i p) (mj : matchesAt L (tests T id) j (E p))
    (mE : matchesAt L L E p) (eq : ∀ u, e (i u) = j (E u)) :
    matchesAt (tests R id) (tests T id) e (i p) := by
  let : Nonempty X := ⟨p⟩
  intro m D f x hx
  by_cases cf : ContinuousAt f x
  · let g := invFun i ∘ f
    have gx : g x = p := by simp [g,hx,leftInverse_invFun hi p]
    have eg : i ∘ g =ᶠ[𝓝 x] f := by
      rw [← hx] at hn
      filter_upwards [cf.preimage_mem_nhds hn] with t ht
      exact invFun_eq ht
    have ej : j ∘ E ∘ g =ᶠ[𝓝 x] e ∘ f := by
      filter_upwards [eg] with t ht
      exact (eq (g t)).symm.trans (congrArg e ht)
    have mh := (mi _ D g x gx).symm.trans
      ((mE _ D g x gx).trans (mj _ D (E ∘ g) x (congrArg E gx)))
    exact ⟨fun h => test_congr T (mh.mp (test_congr R h eg.symm)) ej,
      fun h => test_congr R (mh.mpr (test_congr T h ej.symm)) eg⟩
  · exact ⟨fun h => (cf h.1).elim,fun h =>
      (cf (e.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).elim⟩

open AttachTransport Surgery.Remark

variable (S : Attachment W Y a) (U : Attachment W Z a) (A : Pieces W a)

theorem lift_pieces : ∃ e, Lifts S U A e := by
  obtain ⟨e,ho,hb⟩ := identify
    (push A.handle A.base S.toPushout A.foot) U.toPushout
  refine ⟨e,fun x => ?_,fun p => ?_⟩
  · have h := ho (A.base x)
    change e (S.old (A.base.symm (A.base x))) = _ at h
    rwa [Homeomorph.symm_apply_apply] at h
  · have h := hb (A.handle.block p)
    change e (S.block (A.handle.block.symm (A.handle.block p))) = _ at h
    rwa [Homeomorph.symm_apply_apply] at h

variable {S U A} {e : Y.X ≃ₜ Z.X}

theorem Lifts.off_wall [CompactSpace W.X] (h : Lifts S U A e)
    {y : Y.X} (hy : y ∉ range (S.old ∘ a)) :
    matchesAt (tests S.rounding id) (tests U.rounding id) e y := by
  let := Y.smooth.topologicalManifold.hausdorff
  rcases cover S.toPushout y with ⟨w,rfl⟩ | ⟨p,rfl⟩
  · have hw : w ∉ range a := by
      rintro ⟨z,rfl⟩
      exact hy ⟨z,rfl⟩
    have hw' : A.base w ∉ range a := by
      rintro ⟨z,hz⟩
      obtain ⟨u,rfl⟩ := A.handle.foot.surjective z
      exact hw ⟨u,A.base.injective ((A.foot u).trans hz)⟩
    have hn : S.old w ∉ range S.block := by
      rintro ⟨v,hv⟩
      obtain ⟨z,hz,_⟩ := (S.meet w v).mp hv.symm
      exact hw ⟨z,hz⟩
    have diskCompact (l : ℕ) : CompactSpace (Disk l) :=
      isCompact_iff_compactSpace.mp (by
        simpa [Metric.closedBall] using! isCompact_closedBall (0 : V l) 1)
    let := diskCompact k
    let := diskCompact q
    have hn' : range S.old ∈ 𝓝 (S.old w) :=
      mem_of_superset ((isCompact_range S.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds hn)
        (fun y hy => (cover S.toPushout y).resolve_right hy)
    exact through_piece S.oldEmb.injective hn' (sharp_original S w hw)
      (sharp_original U _ hw') (A.smooth w) h.1
  · have hn : S.block p ∉ range S.old := by
      rintro ⟨w,hw⟩
      obtain ⟨z,rfl,_⟩ := (S.meet w p).mp hw
      exact hy ⟨z,hw⟩
    have hp : p ∉ range wall := by
      rintro ⟨z,rfl⟩
      exact hn ⟨a z,(S.meet _ _).mpr ⟨z,rfl,rfl⟩⟩
    have hp' : A.handle.block p ∉ range wall := by
      rintro ⟨z,hz⟩
      obtain ⟨u,rfl⟩ := A.handle.foot.surjective z
      exact hp ⟨u,A.handle.block.injective ((A.handle.onWall u).trans hz)⟩
    have hn' : range S.block ∈ 𝓝 (S.block p) :=
      mem_of_superset ((isCompact_range S.oldEmb.continuous).isClosed.isOpen_compl.mem_nhds hn)
        (fun y hy => (cover S.toPushout y).resolve_left hy)
    exact through_piece S.blockEmb.injective hn' (sharp_added S p hp)
      (sharp_added U _ hp') (A.handle.blockSmooth p) h.2

theorem Lifts.aligned {δ : ℝ} (h : Lifts S U A e) (fit : FitsRim S U A δ) :
    Aligned S.rounding U.rounding δ e := by
  refine ⟨fit.1,fit.2.1,?_⟩
  intro z p hp ht hd
  by_cases hu : 0 ≤ p.1
  · have l : p ∈ leftHalf S.rounding.radius := ⟨hp.1,hu⟩
    have r : p ∈ leftHalf U.rounding.radius := ⟨ht.1,hu⟩
    exact (congrArg e (S.rounding.oldChart (z,⟨p,l⟩))).symm.trans
      ((h.1 _).trans ((congrArg U.old (fit.2.2.1 z p l r hd)).trans
        (U.rounding.oldChart (z,⟨p,r⟩))))
  · have l : p ∈ quadrant S.rounding.radius :=
      ⟨hp.1,le_of_not_ge hu,hp.2.resolve_left hu⟩
    have r : p ∈ quadrant U.rounding.radius := ⟨ht.1,l.2⟩
    exact (congrArg e (S.rounding.blockChart (z,⟨p,l⟩))).symm.trans
      ((h.2 _).trans ((congrArg U.block (fit.2.2.2 z p l r hd)).trans
        (U.rounding.blockChart (z,⟨p,r⟩))))

theorem compare_of_pieces [CompactSpace W.X] {B : Set W.X}
    (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a))
    (S : Attachment W Y a) (U : Attachment W Z a) (A : Pieces W a)
    (mark : A.base '' B = B) {δ : ℝ} (hd : 0 < δ) (fit : FitsRim S U A δ)
    (wall_test : ∀ z, S.old (a z) ∉ tube S.rounding δ → Splices S U A z) :
    ∃ d : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth d ∧
      d '' (S.old '' B) = U.old '' B := by
  obtain ⟨e,h⟩ := lift_pieces S U A
  refine compare_of_sharp S U bd cl ha (e := e) ⟨δ,hd,h.aligned fit,?_⟩ ?_
  · intro y hy
    by_cases hw : y ∈ range (S.old ∘ a)
    · obtain ⟨z,rfl⟩ := hw
      intro m D f x hx
      exact wall_test z hy m D x f (e ∘ f) hx
        (fun _ _ eq => (congrArg e eq).trans (h.1 _))
        (fun _ _ eq => (congrArg e eq).trans (h.2 _))
    · exact h.off_wall hw
  · rw [image_image]
    calc
      _ = (U.old ∘ A.base) '' B := congrArg (fun g => g '' B) (funext h.1)
      _ = _ := by rw [image_comp,mark]

theorem wall_limit (z : Wall k q) :
    wall z ∈ closure ((range (@wall k q))ᶜ) := by
  let f : unitInterval → Handle k q := fun t =>
    (⟨t.val • z.1.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,z.1.property,mul_one]
      exact t.property.2⟩,z.2)
  have cf : Continuous f := by unfold f; fun_prop
  have he : f 1 = wall z := by
    refine Prod.ext (Subtype.ext ?_) rfl
    exact one_smul ℝ z.1.val
  have hc : (1 : unitInterval) ∈ closure (Ico 0 1 : Set unitInterval) := by
    rw [closure_Ico (by exact zero_ne_one)]
    exact ⟨zero_le_one,le_rfl⟩
  rw [← he]
  apply closure_mono _ (image_closure_subset_closure_image cf (mem_image_of_mem f hc))
  rintro _ ⟨t,ht,rfl⟩ ⟨u,hu⟩
  have eq : u.1.val = t.val • z.1.val := congrArg (fun p : Handle k q => p.1.val) hu
  have hn := congrArg norm eq
  rw [u.1.property,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
    z.1.property,mul_one] at hn
  exact (ne_of_lt (show t.val < 1 from ht.2)) hn.symm

theorem sharp_wall {z : Wall k q} {p : Rim k q × angle S.rounding.radius}
    (hp : sharp S.rounding p = S.old (a z)) :
    p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2 := by
  have hw : S.block (wall z) = S.old (a z) := ((S.meet _ _).mpr ⟨z,rfl,rfl⟩).symm
  have hv : 0 ≤ p.2.val.2 := by
    by_contra! hn
    let V := {l : Rim k q × angle S.rounding.radius | l.2.val.2 < 0}
    have op : IsOpen V := isOpen_lt (by fun_prop) continuous_const
    have oj := (sharp_open S.rounding).isOpenMap _ op
    have h : wall z ∈ S.block ⁻¹' (sharp S.rounding '' V) :=
      ⟨p,hn,hp.trans hw.symm⟩
    obtain ⟨b,⟨l,hl,he⟩,hb⟩ := mem_closure_iff.mp (wall_limit z) _
      (oj.preimage S.blockEmb.continuous) h
    have hu := l.2.property.2.resolve_right (not_le.mpr (show l.2.val.2 < 0 from hl))
    let w : Rim k q × leftHalf S.rounding.radius :=
      (l.1,⟨l.2.val,l.2.property.1,hu⟩)
    obtain ⟨v,_,hv⟩ := (S.meet _ _).mp ((S.rounding.oldChart w).trans he)
    exact hb ⟨v,hv⟩
  refine ⟨?_,hv⟩
  rcases le_total 0 p.2.val.1 with hu|hu
  · let l : Rim k q × leftHalf S.rounding.radius :=
      (p.1,⟨p.2.val,p.2.property.1,hu⟩)
    have eq : S.rounding.left l = a z :=
      S.oldEmb.injective ((S.rounding.oldChart l).trans hp)
    exact (S.rounding.leftFace l).mp (eq.symm ▸ S.foot.2.1 (mem_range_self z))
  · let r : Rim k q × quadrant S.rounding.radius :=
      (p.1,⟨p.2.val,p.2.property.1,hu,hv⟩)
    have eq : S.rounding.right r = wall z :=
      S.blockEmb.injective ((S.rounding.blockChart r).trans (hp.trans hw.symm))
    exact (S.rounding.rightWall r).mp ⟨z,eq.symm⟩

variable (S : Attachment W Y a)

theorem tube_open (R : Rounding P) (δ : ℝ) : IsOpen (tube R δ) := by
  apply (sharp_open R).isOpenMap
  have c : Continuous (fun p : Rim k q × angle R.radius => p.2.val) := by fun_prop
  exact (isOpen_lt c.fst.abs (continuous_const (y := δ))).inter
    (isOpen_lt c.snd.abs (continuous_const (y := δ)))

theorem remaining_compact (δ : ℝ) : IsCompact (remaining S δ) := by
  let : CompactSpace (HandleData.Sphere k) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1)
  let : CompactSpace (Disk q) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V q) 1)
  exact ((tube_open S.rounding δ).preimage
    (S.oldEmb.continuous.comp S.foot.2.2.1.continuous)).isClosed_compl.isCompact

theorem rim_tube {δ : ℝ} (hd : 0 < δ) (z : Rim k q) :
    S.old (a (rim z)) ∈ tube S.rounding δ := by
  have hr := S.rounding.pos.trans S.rounding.small
  have hp : ((0,0) : Plane) ∈ square S.rounding.radius := by
    simp [square,hr]
  let r : Rim k q × quadrant S.rounding.radius := (z,⟨(0,0),hp,le_rfl,le_rfl⟩)
  refine ⟨(z,⟨(0,0),hp,.inr le_rfl⟩),show ((0,0) : Plane) ∈ square δ by simp [square,hd],?_⟩
  exact (S.rounding.blockChart r).symm.trans ((congrArg S.block (S.rounding.center r rfl)).trans
    ((S.meet _ _).mpr ⟨rim z,rfl,rfl⟩).symm)

theorem remaining_inside {δ : ℝ} (hd : 0 < δ) (z : Wall k q) (hz : z ∈ remaining S δ) :
    ‖z.2.val‖ < 1 := by
  apply lt_of_le_of_ne z.2.property
  intro he
  exact hz (rim_tube S hd (z.1,⟨z.2.val,he⟩))

theorem remaining_uniform {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ z ∈ remaining S δ, ‖z.2.val‖ < c := by
  rcases (remaining S δ).eq_empty_or_nonempty with h|h
  · exact ⟨1/2,by norm_num,by norm_num,by simp [h]⟩
  obtain ⟨z,hz,hm⟩ := (remaining_compact S δ).exists_isMaxOn h
    (show ContinuousOn (fun z : Wall k q => ‖z.2.val‖) _ by fun_prop)
  obtain ⟨c,hc,hc'⟩ := exists_between (remaining_inside S hd z hz)
  exact ⟨c,(norm_nonneg _).trans_lt hc,hc',fun u hu => lt_of_le_of_lt (hm hu) hc⟩

theorem remaining_in_chart {δ : ℝ} {z : Wall k q} (hz : z ∈ remaining S δ)
    {p : Rim k q × angle S.rounding.radius} (hp : sharp S.rounding p = S.old (a z)) :
    p.2.val.1 = 0 ∧ δ ≤ p.2.val.2 := by
  obtain ⟨h₁,h₂⟩ := sharp_wall hp
  refine ⟨h₁,le_of_not_gt fun hh => hz ⟨p,?_,hp⟩⟩
  change |p.2.val.1| < δ ∧ |p.2.val.2| < δ
  rw [h₁,abs_zero,abs_of_nonneg h₂]
  exact ⟨h₂.trans_lt hh,hh⟩

theorem sharp_product (R : Rounding P) :
    openProduct (seamPlots k q (angle R.radius)) (tests R id) (sharp R) := by
  refine ⟨sharp_open R,?_⟩
  intro _ m D f x _
  have iff (cf : ContinuousAt f x) : tests R id D (sharp R ∘ f) x ↔
      seamPlots k q (angle R.radius) D f x := test_chart R id cf EventuallyEq.rfl
  refine ⟨fun h => (iff ?_).mpr h,fun h =>
    (iff ((sharp_open R).isEmbedding.isInducing.continuousAt_iff.mpr h.1)).mp h⟩
  obtain ⟨U,ho,hx,G,hG,eg⟩ := h
  have c := (hG.continuousOn.continuousAt (ho.mem_nhds hx)).comp
    (continuous_subtype_val.continuousAt (x := x))
  have cf := c.congr eg
  have c₁ : ContinuousAt (fun y => (f y).1.1) x :=
    IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr cf.fst
  have c₂ : ContinuousAt (fun y => (f y).1.2) x :=
    IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr cf.snd.fst
  have c₃ : ContinuousAt (fun y => (f y).2) x :=
    IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr cf.snd.snd
  exact (c₁.prodMk c₂).prodMk c₃

theorem off_support (R : Rounding P) {b : ℝ} (hb : R.support < b)
    {f : D → Y.X} (hn : f x ∉ tube R b) :
    tests R id D f x ↔ charts Y.smooth D f x := by
  by_cases hy : f x ∈ range (sharp R)
  · by_cases cf : ContinuousAt f x
    · obtain ⟨g,cg,eg⟩ := lift_germ (sharp_open R) cf hy
      let l := fun y => ((g y).1,R.change (g y).2)
      have el : R.chart ∘ l =ᶠ[𝓝 x] f := eg
      have em : charts Y.smooth D (R.chart ∘ l) x ↔ charts Y.smooth D f x :=
        ⟨fun h => CollarComparison.charts_congr h el,fun h => CollarComparison.charts_congr h el.symm⟩
      refine Iff.trans (test_chart R id cg eg)
        (Iff.trans ?_ ((R.product.2 _ m D l x rfl).trans em))
      have hx : (g x).2.val ∉ square b := fun h => hn ⟨g x,h,eg.eq_of_nhds⟩
      have c := continuous_subtype_val.continuousAt.comp cg.snd
      have eq : ∀ᶠ t in 𝓝 x, (R.change (g t).2).val = (g t).2.val := by
        by_cases h₁ : |(g x).2.val.1| < b
        · have h₂ := hb.trans_le (le_of_not_gt (show ¬ |(g x).2.val.2| < b from
            fun h => hx ⟨h₁,h⟩))
          filter_upwards [continuousAt_const.eventually_lt c.snd.abs h₂] with t ht
          exact R.fixed _ (fun h => ht.not_ge h.2.le)
        · filter_upwards [continuousAt_const.eventually_lt c.fst.abs
            (hb.trans_le (le_of_not_gt h₁))] with t ht
          exact R.fixed _ (fun h => ht.not_ge h.1.le)
      have e : (fun t => ((l t).1.1.val,(l t).1.2.val,(l t).2.val)) =ᶠ[𝓝 x] coord id ∘ g := by
        filter_upwards [eq] with t ht
        simp only [l,coord,comp_apply,id_eq,ht]
      constructor
      · rintro ⟨U,ho,hx,G,hG,h⟩
        exact ⟨U,ho,hx,G,hG,h.trans e.symm⟩
      · rintro ⟨U,ho,hx,G,hG,h⟩
        exact ⟨U,ho,hx,G,hG,h.trans e⟩
    · exact ⟨fun h => (cf h.1).elim,fun h => (cf h.1).elim⟩
  · exact outside R id hy

namespace RimCollar

variable {r : ℝ}
def read (p : Rim k q × quadrant r) : Base k q r :=
  (p.1,⟨p.2.val.2,p.2.property.2.2,(le_abs_self _).trans_lt p.2.property.1.2⟩)

theorem neg_embedding : IsEmbedding (@neg k q r) :=
  IsEmbedding.of_leftInverse (f := read) (fun _ => rfl)
    (by unfold read; fun_prop) (by unfold neg; fun_prop)

theorem wall_embedding : IsEmbedding (@wall k q) := by
  have j : IsEmbedding (Prod.map (Subtype.val : Disk k → V k) (id : Disk q → Disk q)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  exact j.of_comp_iff.mp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id :
    IsEmbedding (Prod.map (Subtype.val : HandleData.Sphere k → V k) (id : Disk q → Disk q)))

theorem foot_left (p : Base k q S.rounding.radius) :
    a (foot S p) = S.rounding.left (pos p) := (exists_foot S p).choose_spec.1

theorem foot_right (p : Base k q S.rounding.radius) :
    wall (foot S p) = S.rounding.right (neg p) := (exists_foot S p).choose_spec.2

theorem foot_zero (z : Rim k q) :
    foot S (z,⟨0,le_rfl,S.rounding.pos.trans S.rounding.small⟩) = rim z :=
  wall_embedding.injective ((foot_right S _).trans (S.rounding.center _ rfl))

theorem foot_range : range (foot S) = wall ⁻¹' range S.rounding.right := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨neg p,(foot_right S p).symm⟩
  · rintro ⟨p,hp⟩
    have hu := (S.rounding.rightWall p).mp ⟨z,hp.symm⟩
    have eq : neg (read p) = p := Prod.ext rfl (Subtype.ext (Prod.ext hu.symm rfl))
    exact ⟨read p,wall_embedding.injective ((foot_right S _).trans
      ((congrArg S.rounding.right eq).trans hp))⟩

theorem foot_embedding : IsOpenEmbedding (foot S) := by
  refine ⟨wall_embedding.of_comp_iff.mp ?_,?_⟩
  · rw [show wall ∘ foot S = S.rounding.right ∘ neg from funext (foot_right S)]
    exact S.rounding.rightProduct.1.isEmbedding.comp neg_embedding
  · rw [foot_range]
    exact S.rounding.rightProduct.1.isOpen_range.preimage wall_embedding.continuous

theorem neg_plots (f : D → Base k q r) :
    plots k q r D f x ↔ seamPlots k q (quadrant r) D (neg ∘ f) x := by
  constructor
  · rintro ⟨U,ho,hx,G,hG,he⟩
    refine ⟨U,ho,hx,fun t => ((G t).1,(G t).2.1,(0,(G t).2.2)),
      hG.fst.prodMk (hG.snd.fst.prodMk (contDiffOn_const.prodMk hG.snd.snd)),?_⟩
    filter_upwards [he] with y hy
    exact congrArg (fun p => (p.1,p.2.1,((0:ℝ),p.2.2))) hy
  · rintro ⟨U,ho,hx,G,hG,he⟩
    refine ⟨U,ho,hx,fun t => ((G t).1,(G t).2.1,(G t).2.2.2),
      hG.fst.prodMk (hG.snd.fst.prodMk hG.snd.snd.snd),?_⟩
    filter_upwards [he] with y hy
    exact congrArg (fun p => (p.1,p.2.1,p.2.2.2)) hy

theorem foot_product :
    openProduct (plots k q S.rounding.radius) (wallPlots k q) (foot S) := by
  refine ⟨foot_embedding S,?_⟩
  intro _ m D f x _
  have eq : S.rounding.right ∘ neg ∘ f = wall ∘ foot S ∘ f :=
    funext fun y => (foot_right S (f y)).symm
  have h := S.rounding.rightProduct.2 _ m D (neg ∘ f) x rfl
  rw [eq] at h
  exact (neg_plots (x := x) f).trans h

theorem foot_tube {δ : ℝ} (p : Base k q S.rounding.radius) :
    S.old (a (foot S p)) ∈ tube S.rounding δ ↔ p.2.val < δ := by
  rw [foot_left S p]
  let l : Rim k q × angle S.rounding.radius :=
    (p.1,⟨(0,p.2.val),line_mem p.2,.inl le_rfl⟩)
  have eq : S.old (S.rounding.left (pos p)) = sharp S.rounding l :=
    S.rounding.oldChart _
  rw [eq]
  constructor
  · rintro ⟨u,hu,he⟩
    have eu := (sharp_open S.rounding).injective he
    subst u
    exact (le_abs_self p.2.val).trans_lt hu.2
  · intro h
    refine ⟨l,?_,rfl⟩
    change |(0:ℝ)| < δ ∧ |p.2.val| < δ
    rw [abs_zero,abs_of_nonneg p.2.property.1]
    exact ⟨p.2.property.1.trans_lt h,h⟩


theorem foot_of_chart {z : Wall k q} (p : Rim k q × angle S.rounding.radius)
    (hp : sharp S.rounding p = S.old (a z)) :
    ∃ l, foot S l = z ∧ l.1 = p.1 ∧ l.2.val = p.2.val.2 := by
  obtain ⟨hu,hv⟩ := sharp_wall hp
  let l : Base k q S.rounding.radius :=
    (p.1,⟨p.2.val.2,hv,(le_abs_self _).trans_lt p.2.property.1.2⟩)
  refine ⟨l,?_,rfl,rfl⟩
  have hl : S.old (S.rounding.left (pos l)) = sharp S.rounding p := by
    refine (S.rounding.oldChart (pos l)).trans ?_
    change sharp S.rounding (l.1,⟨(0,l.2.val),line_mem l.2,.inl le_rfl⟩) = sharp S.rounding p
    apply congrArg (sharp S.rounding)
    exact Prod.ext rfl (Subtype.ext (Prod.ext hu.symm rfl))
  exact S.foot.2.2.1.injective ((foot_left S l).trans (S.oldEmb.injective (hl.trans hp)))

theorem wall_tube {z : Wall k q} {δ : ℝ} :
    S.old (a z) ∈ tube S.rounding δ ↔ ∃ p, foot S p = z ∧ p.2.val < δ := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨l,hl,_,hv⟩ := foot_of_chart S p he
    exact ⟨l,hl,hv.symm ▸ (le_abs_self _).trans_lt hp.2⟩
  · rintro ⟨p,rfl,hp⟩
    exact (foot_tube S p).mpr hp

end RimCollar

theorem FitsRim.remaining_iff {S : Attachment W Y a} {δ : ℝ}
    (fit : FitsRim S U A δ) (z : Wall k q) :
    A.handle.foot z ∈ remaining U δ ↔ z ∈ remaining S δ := by
  obtain ⟨d,hd⟩ := lift_pieces S U A
  have hh := hd.aligned fit
  have eq : d (S.old (a z)) = U.old (a (A.handle.foot z)) :=
    (hd.1 _).trans (congrArg U.old (A.foot _))
  change U.old (a (A.handle.foot z)) ∉ tube U.rounding δ ↔
    S.old (a z) ∉ tube S.rounding δ
  rw [← eq]
  exact not_congr ⟨fun h => by simpa using hh.symm.mapsTo h,fun h => hh.mapsTo h⟩


variable (U : Attachment W Z a)

theorem splices_iff {A : Pieces W a} {e : Y.X ≃ₜ Z.X} (h : Lifts S U A e)
    (z : Wall k q) :
    Splices S U A z ↔ matchesAt (tests S.rounding id) (tests U.rounding id) e (S.old (a z)) := by
  constructor
  · intro hp m D f x hx
    exact hp m D x f (e ∘ f) hx
      (fun _ _ eq => (congrArg e eq).trans (h.1 _))
      (fun _ _ eq => (congrArg e eq).trans (h.2 _))
  · intro he m D x f g hx ho hb
    have eq : g = e ∘ f := by
      funext t
      rcases cover S.toPushout (f t) with ⟨w,hw⟩|⟨p,hp⟩
      · exact (ho t w hw.symm).trans ((h.1 w).symm.trans (congrArg e hw))
      · exact (hb t p hp.symm).trans ((h.2 p).symm.trans (congrArg e hp))
    rw [eq]
    exact he _ _ _ _ hx

theorem fit_splices {A : Pieces W a} {δ : ℝ} (fit : FitsRim S U A δ)
    (z : Wall k q) (hz : S.old (a z) ∈ tube S.rounding δ) : Splices S U A z := by
  obtain ⟨d,hd⟩ := lift_pieces S U A
  apply (splices_iff S U hd z).mpr
  intro m D f x hx
  by_cases cf : ContinuousAt f x
  · exact (hd.aligned fit).test_near id cf (hx.symm ▸ hz)
  · exact ⟨fun h => (cf h.1).elim,fun h =>
      (cf (d.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).elim⟩

theorem correct_compact {μ : Wall k q ≃ₜ Wall k q} {B : Set W.X} {β : ℝ} {K : Set (Wall k q)}
    (hk : IsCompact K) (h : ∀ z ∈ K, ∃ V ∈ 𝓝 z, Corrects S U μ B β V) :
    Corrects S U μ B β K := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · intro A foot mark fit
    exact ⟨A,foot,mark,fit,fun _ hz => hz.resolve_left (notMem_empty _)⟩
  · intro L M hsub hm A foot mark fit
    obtain ⟨A',foot',hm',hf',hg⟩ := hm A foot mark fit
    exact ⟨A',foot',hm',hf',fun z hz => hg z (hz.imp_left (fun t => hsub t))⟩
  · intro L M hl hm A foot mark fit
    obtain ⟨A₁,w₁,m₁,f₁,g₁⟩ := hl A foot mark fit
    obtain ⟨A₂,w₂,m₂,f₂,g₂⟩ := hm A₁ w₁ m₁ f₁
    refine ⟨A₂,w₂,m₂,f₂,?_⟩
    rintro z ((h₁|h₂)|h₃)
    · exact g₂ z (.inr (g₁ z (.inl h₁)))
    · exact g₂ z (.inl h₂)
    · exact g₂ z (.inr (g₁ z (.inr h₃)))
  · intro z hz
    obtain ⟨V,hV,hc⟩ := h z hz
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hc⟩

theorem compare_local [CompactSpace W.X] {B : Set W.X}
    (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a))
    (A : Pieces W a) (mark : A.base '' B = B) {δ β : ℝ} (hb : 0 < β) (hd : β < δ)
    (fit : FitsRim S U A δ)
    (corr : ∀ z ∈ remaining S δ, ∃ V ∈ 𝓝 z, Corrects S U A.handle.foot B β V) :
    ∃ d : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth d ∧
      d '' (S.old '' B) = U.old '' B := by
  have sub : square β ⊆ square δ := fun _ h => ⟨h.1.trans hd,h.2.trans hd⟩
  have hf : FitsRim S U A β := ⟨hd.trans fit.1,hd.trans fit.2.1,
    fun z p l r h => fit.2.2.1 z p l r (sub h),
    fun z p l r h => fit.2.2.2 z p l r (sub h)⟩
  obtain ⟨A',foot',hm',hf',hg⟩ := correct_compact S U (remaining_compact S δ) corr A rfl mark hf
  apply compare_of_pieces bd cl ha S U A' hm' hb hf'
  intro z _
  apply hg
  by_cases h : S.old (a z) ∈ tube S.rounding δ
  · exact .inr (fit_splices S U fit z h)
  · exact .inl h


theorem empty_fit [IsEmpty (Rim k q)] :
    ∃ δ > 0, FitsRim S U (unchanged W a) δ := by
  obtain ⟨δ,hd,h⟩ := exists_between (lt_min (S.rounding.pos.trans S.rounding.small)
    (U.rounding.pos.trans U.rounding.small))
  exact ⟨δ,hd,(lt_min_iff.mp h).1,(lt_min_iff.mp h).2,
    fun z => isEmptyElim z,fun z => isEmptyElim z⟩

theorem empty_remaining [IsEmpty (Rim k q)] (δ : ℝ) : remaining S δ = univ := by
  apply eq_univ_of_forall
  rintro z ⟨p,_,_⟩
  exact isEmptyElim p.1

theorem cap_fit (hq : q = 0) :
    ∃ δ > 0, FitsRim S U (unchanged W a) δ := by
  subst q
  let _ := sphere_zero
  exact empty_fit S U

end Resolution

end JointTopology.TraceCompare
