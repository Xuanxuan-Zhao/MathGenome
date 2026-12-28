import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandTile
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

noncomputable section
namespace JointTopology.Bands.Planar
open HandleData SmoothManifolds.ModelData Set Filter Topology
open scoped ContDiff
universe u
variable {e : ℝ} {φ : RoundCompare.Profile e} {Y : Body.{u} 2}
variable {b : Prop} [Decidable b]

private theorem rad (φ : RoundCompare.Profile e) (x : ℝ) :
    0 < (1+(3/5:ℝ)^2-x^2+φ.f (1-(3/5:ℝ)^2-x^2))/2 := by
  linarith [(neg_le_abs _).trans (φ.bounds (1-(3/5:ℝ)^2-x^2)).1]

theorem width_pos (φ : RoundCompare.Profile e) (x : ℝ) : 0 < width φ x :=
  Real.sqrt_pos.2 (rad φ x)

theorem width_smooth (φ : RoundCompare.Profile e) : ContDiff ℝ ∞ (width φ) := by
  unfold width
  apply ContDiff.sqrt _ (fun x => (rad φ x).ne')
  have := φ.smooth
  fun_prop

theorem width_tail (φ : RoundCompare.Profile e) (he : e < 1/100) {x : ℝ} (h : 1 ≤ |x|) :
    width φ x = 3/5 := by
  have a : 1 ≤ x^2 := by nlinarith [sq_abs x]
  have c : 1-(3/5:ℝ)^2-x^2 ≤ 0 := by linarith
  unfold width
  rw [φ.tail _ (by rw [abs_of_nonpos c]; linarith),abs_of_nonpos c]
  convert Real.sqrt_sq (show (0:ℝ) ≤ 3/5 by norm_num) using 2
  ring

private def turn (b : Prop) [Decidable b] (n : ℤ) (z : ℝ) := if b ∨ Even n then z else -z

private theorem turn_add (b : Prop) [Decidable b] (m n : ℤ) (z : ℝ) :
    turn b (m+n) z = turn b m (turn b n z) := by
  by_cases hb : b <;> by_cases hm : Even m <;> by_cases hn : Even n <;>
    simp [turn,Int.even_add,hb,hm,hn]

@[simp] private theorem turn_zero (b : Prop) [Decidable b] (z : ℝ) : turn b 0 z = z := by
  simp [turn]
@[simp] private theorem turn_twice (b : Prop) [Decidable b] (n : ℤ) (z : ℝ) :
    turn b n (turn b n z) = z := by
  unfold turn
  split <;> simp

private def Deck (b : Prop) [Decidable b] (p r : Strip) :=
  ∃ n : ℤ, r.1 = p.1 + n ∧ r.2.val = turn b n p.2.val

private def near (p : Strip) (n : ℤ) := |4*(p.1-n)| < 3

private theorem nearest (p : Strip) : ∃ n, near p n := by
  refine ⟨⌊p.1+1/2⌋,abs_lt.mpr ?_⟩
  constructor <;> linarith [Int.floor_le (p.1+1/2),Int.lt_floor_add_one (p.1+1/2)]

private def place (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (n : ℤ) (z : ℝ × ℝ) :=
  (4*(z.1-n),width φ (4*(z.1-n))*turn b n z.2)

private def liftTile (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (p : Strip)
    (n : ℤ) (h : near p n) : Tile φ :=
  ⟨place φ b n (coords p),h,by
    simp only [place,abs_mul,abs_of_pos (width_pos φ _)]
    apply mul_le_of_le_one_right (width_pos φ _).le
    unfold turn
    split
    · exact abs_le.mpr p.2.property
    · rw [abs_neg]; exact abs_le.mpr p.2.property⟩


private def Fibers (φ : RoundCompare.Profile e) (b : Prop) [Decidable b]
    (h : Tile φ → Y.X) :=
  ∀ p q, h p = h q ↔ p = q ∨
      (q.val.1 = p.val.1+4 ∨ q.val.1 = p.val.1-4) ∧
      q.val.2 = (if b then p.val.2 else -p.val.2)

private lemma smallShift {p r : Tile φ} {k : ℤ}
    (a : r.val.1 = p.val.1 + 4*k) : k = 0 ∨ k = 1 ∨ k = -1 := by
  obtain ⟨l,u⟩ := abs_lt.mp p.property.1
  obtain ⟨l',u'⟩ := abs_lt.mp r.property.1
  have lo : (-2:ℝ) < k := by linarith
  have hi : (k:ℝ) < 2 := by linarith
  have : (-2:ℤ) < k := by exact_mod_cast lo
  have : k < 2 := by exact_mod_cast hi
  omega

private lemma widthShift (he : e < 1/100) {p r : Tile φ} {k : ℤ}
    (a : r.val.1 = p.val.1 + 4*k) : width φ r.val.1 = width φ p.val.1 := by
  obtain ⟨l,u⟩ := abs_lt.mp p.property.1
  obtain ⟨l',u'⟩ := abs_lt.mp r.property.1
  rcases smallShift a with rfl|rfl|rfl
  · simp [a]
  all_goals
    norm_num at a
    rw [width_tail φ he, width_tail φ he] <;>
      linarith [le_abs_self r.val.1,neg_le_abs r.val.1,le_abs_self p.val.1,neg_le_abs p.val.1]

private lemma tileEq {h : Tile φ → Y.X} (hf : Fibers (Y := Y) φ b h) (p r : Tile φ) :
    h p = h r ↔ ∃ k : ℤ, r.val.1 = p.val.1 + 4*k ∧ r.val.2 = turn b k p.val.2 := by
  rw [hf]
  constructor
  · rintro (rfl|⟨a|a,c⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simpa [turn] using And.intro a c⟩
    · exact ⟨-1,by simpa [turn,sub_eq_add_neg] using And.intro a c⟩
  · rintro ⟨k,a,c⟩
    rcases smallShift a with rfl|rfl|rfl
    · exact Or.inl (Subtype.ext (Prod.ext (by simpa using a.symm) (by simpa using c.symm)))
    · exact Or.inr ⟨Or.inl (by simpa using a),by simpa [turn] using c⟩
    · exact Or.inr ⟨Or.inr (by simpa [sub_eq_add_neg] using a),by simpa [turn] using c⟩

private lemma liftEq (he : e < 1/100) {h : Tile φ → Y.X} (hf : Fibers (Y := Y) φ b h)
    {p r : Strip} {n m : ℤ} (hp : near p n) (hr : near r m) :
    h (liftTile φ b p n hp) = h (liftTile φ b r m hr) ↔ Deck b p r := by
  rw [tileEq hf]
  have z (k : ℤ) (a : (liftTile φ b r m hr).val.1 =
      (liftTile φ b p n hp).val.1 + 4*k) :
      (liftTile φ b r m hr).val.2 = turn b k (liftTile φ b p n hp).val.2 ↔
      turn b m r.2.val = turn b k (turn b n p.2.val) := by
    have w := widthShift he a
    simp only [liftTile,place] at w ⊢
    rw [w]
    have t (u v : ℝ) : turn b k (u*v) = u*turn b k v := by
      unfold turn
      split <;> simp
    rw [t,mul_right_inj' (width_pos φ _).ne']
  constructor
  · rintro ⟨k,a,c⟩
    have d := (z k a).mp c
    change 4*(r.1-m) = 4*(p.1-n)+4*k at a
    refine ⟨m+k+n-2*n,by push_cast; linarith,?_⟩
    rw [show m+k+n-2*n = m+(k+(-n)) by ring,turn_add,turn_add]
    have hn : turn b (-n) = turn b n := by funext y; simp [turn]
    rw [hn,← d,turn_twice]
  · rintro ⟨j,a,c⟩
    let k := m+j+n-2*m
    have t : (liftTile φ b r m hr).val.1 = (liftTile φ b p n hp).val.1 + 4*k := by
      change 4*(r.1-m) = 4*(p.1-n)+4*k
      unfold k
      push_cast
      linarith
    refine ⟨k,t,(z k t).mpr ?_⟩
    have hm : turn b (-m) = turn b m := by funext y; simp [turn]
    rw [show k = -m+(j+n) by unfold k; ring,turn_add,turn_add,hm,turn_twice,c]
private def shift (b : Prop) [Decidable b] (n : ℤ) (p : Strip) : Strip :=
  (p.1+n, if b ∨ Even n then p.2 else
    ⟨-p.2.val, by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

private theorem shift_cont (n : ℤ) : Continuous (shift b n) := by
  unfold shift
  by_cases h : b ∨ Even n <;> simp only [h, ↓reduceIte] <;> fun_prop

private theorem local_sheet {Y : Body.{u} 2} (q : Strip → Y.X) (cq : Continuous q)
    (sq : Function.Surjective q)
    (deck : ∀ p r, q p = q r ↔ ∃ n : ℤ, r.1 = p.1 + n ∧
      r.2.val = (if b ∨ Even n then p.2.val else -p.2.val)) :
    IsLocalHomeomorph q := by
  have orbit (p r : Strip) : q p = q r ↔ ∃ n, shift b n p = r := by
    rw [deck]
    apply exists_congr
    intro n
    rw [Prod.ext_iff,Subtype.ext_iff]
    unfold shift
    by_cases h : b ∨ Even n <;> simp only [h, ↓reduceIte,eq_comm]
  have := Y.smooth.topologicalManifold.hausdorff
  let K : Set Strip := Icc (0:ℝ) 1 ×ˢ univ
  have kc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have : CompactSpace K := isCompact_iff_compactSpace.mp kc
  have sk : Function.Surjective (q ∘ (Subtype.val : K → Strip)) := by
    intro y
    obtain ⟨p,rfl⟩ := sq y
    have hk : shift b (-⌊p.1⌋) p ∈ K := by
      refine ⟨?_,mem_univ _⟩
      change p.1 + ((-⌊p.1⌋ : ℤ) : ℝ) ∈ Icc (0:ℝ) 1
      rw [Int.cast_neg]
      constructor <;> linarith [Int.floor_le p.1,Int.lt_floor_add_one p.1]
    exact ⟨⟨_,hk⟩,((orbit _ _).mpr ⟨_,rfl⟩).symm⟩
  have quotient := IsQuotientMap.of_comp continuous_subtype_val cq
    (IsQuotientMap.of_surjective_continuous sk (cq.comp continuous_subtype_val))
  have op : IsOpenMap q := by
    intro U hu
    apply quotient.isCoinducing.isOpen_preimage.mp
    have he : q ⁻¹' (q '' U) = ⋃ n : ℤ, shift b n ⁻¹' U := by
      ext p
      simp only [mem_preimage,mem_image,mem_iUnion]
      constructor
      · rintro ⟨r,hr,e⟩
        obtain ⟨n,rfl⟩ := (orbit _ _).mp e.symm
        exact ⟨n,hr⟩
      · rintro ⟨n,h⟩
        exact ⟨_,h,((orbit _ _).mpr ⟨n,rfl⟩).symm⟩
    rw [he]
    exact isOpen_iUnion fun n => hu.preimage (shift_cont n)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  let U : Set Strip := Prod.fst ⁻¹' Ioo (p.1-1/2) (p.1+1/2)
  have o : IsOpen U := isOpen_Ioo.preimage continuous_fst
  refine ⟨U,o.mem_nhds (show p.1 ∈ Ioo _ _ from ⟨by linarith,by linarith⟩),
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨cq.comp continuous_subtype_val,?_,op.comp o.isOpenMap_subtype_val⟩⟩
  intro r t he
  obtain ⟨n,en,ez⟩ := (deck r.val t.val).mp he
  have hr : r.val.1 ∈ Ioo (p.1-1/2) (p.1+1/2) := r.property
  have ht : t.val.1 ∈ Ioo (p.1-1/2) (p.1+1/2) := t.property
  have lo : (-1 : ℝ) < n := by linarith [hr.2,ht.1]
  have hi : (n : ℝ) < 1 := by linarith [hr.1,ht.2]
  have lo' : (-1 : ℤ) < n := by exact_mod_cast lo
  have hi' : n < 1 := by exact_mod_cast hi
  have hn : n = 0 := by omega
  subst n
  simp only [Int.cast_zero,add_zero,Even.zero,or_true,ite_true] at en ez
  exact Subtype.ext (Prod.ext en.symm (Subtype.ext ez.symm))
open Classical

private def unplace (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (n : ℤ)
    (z : ℝ × ℝ) := (z.1/4+n,turn b n (z.2/width φ z.1))

private lemma undoPlace (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (n : ℤ)
    (z : ℝ × ℝ) : unplace φ b n (place φ b n z) = z := by
  simp only [place,unplace,mul_div_cancel_left₀ _ (width_pos φ _).ne',turn_twice]
  exact Prod.ext (by dsimp; ring) rfl

private lemma placeSm (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (n : ℤ) :
    ContDiff ℝ ∞ (place φ b n) := by
  have := width_smooth φ
  unfold place turn
  by_cases h : b ∨ Even n <;> simp only [h,↓reduceIte] <;> fun_prop

private lemma unplaceSm (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (n : ℤ) :
    ContDiff ℝ ∞ (unplace φ b n) := by
  have := width_smooth φ
  unfold unplace turn
  by_cases h : b ∨ Even n <;> simp only [h,↓reduceIte] <;>
    fun_prop (disch := intro x; exact (width_pos φ _).ne')

private lemma postPlot {A B : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {i : A → E} {j : B → F}
    {d : ℕ} {s : Set (Euclidean d)} {f : s → A} {g : s → B} {x : s}
    {T : E → F} (t : ContDiff ℝ ∞ T) (a : ambient i s f x)
    (eq : ∀ᶠ y in 𝓝 x, T (i (f y)) = j (g y)) : ambient j s g x := by
  obtain ⟨U,o,m,G,c,h⟩ := a
  exact ⟨U,o,m,T ∘ G,t.comp_contDiffOn c,(h.fun_comp T).trans eq⟩

private def sheet (φ : RoundCompare.Profile e) (b : Prop) [Decidable b] (n : ℤ)
    (p : Strip) : Tile φ :=
  if h : near p n then liftTile φ b p n h else
    liftTile φ b p (nearest p).choose (nearest p).choose_spec

private lemma sheetGerm (φ : RoundCompare.Profile e) (b : Prop) [Decidable b]
    {n : ℤ} {p : Strip} (hp : near p n) :
    (Subtype.val ∘ sheet φ b n) =ᶠ[𝓝 p] (place φ b n ∘ coords) := by
  have c : Continuous (fun r : Strip => |4*(r.1-n)|) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hp)] with r hr
  simp only [Function.comp_apply,sheet,dite_eq_left (show near r n from hr)]
  rfl

private lemma sheetCont (φ : RoundCompare.Profile e) (b : Prop) [Decidable b]
    {n : ℤ} {p : Strip} (hp : near p n) : ContinuousAt (sheet φ b n) p := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have cc : Continuous coords := by unfold coords; fun_prop
  exact ((placeSm φ b n).continuous.comp cc).continuousAt.congr (sheetGerm φ b hp).symm

private lemma sheetPlot (φ : RoundCompare.Profile e) (b : Prop) [Decidable b]
    {d : ℕ} {s : Set (Euclidean d)} {f : s → Strip} {x : s} (cf : ContinuousAt f x)
    {n : ℤ} (hp : near (f x) n) :
    ambient coords s f x ↔ ambient Subtype.val s (sheet φ b n ∘ f) x := by
  have eq := (sheetGerm φ b hp).comp_tendsto cf
  refine ⟨fun h => postPlot (placeSm φ b n) h eq.symm,fun h => postPlot (unplaceSm φ b n) h ?_⟩
  filter_upwards [eq] with y hy
  exact (congrArg (unplace φ b n) hy).trans (undoPlace φ b n _)

open Cap.DiskAtlas (Vec Half)

private def toVec (a : ℝ) (v : ℝ × ℝ) : Vec := ![v.1,1+a*v.2]
private def fromVec (a : ℝ) (v : Vec) := (v 0,a*(v 1-1))

private lemma vecSm (a : ℝ) : ContDiff ℝ ∞ (toVec a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_const.add (contDiff_const.mul contDiff_snd)

private lemma fromSm (a : ℝ) : ContDiff ℝ ∞ (fromVec a) := by
  unfold fromVec
  fun_prop

private lemma vecInv {a : ℝ} (ha : a = 1 ∨ a = -1) (z : ℝ × ℝ) :
    fromVec a (toVec a z) = z := by
  rcases ha with rfl|rfl <;> simp [fromVec,toVec]

private def stripChart (a : ℝ) (ha : a = 1 ∨ a = -1) : ModelChart 2 .halfSpace Strip where
  toFun p := ⟨toVec a (coords p),by
    change 0 ≤ 1+a*p.2.val
    rcases ha with rfl|rfl <;> linarith [p.2.property.1,p.2.property.2]⟩
  invFun v := (v.val 0,⟨a*(min 2 (v.val 1)-1),by
    have lo : 0 ≤ v.val 1 := v.property
    have h : 0 ≤ min 2 (v.val 1) := le_min (by norm_num) lo
    rcases ha with rfl|rfl <;> constructor <;> linarith [min_le_left (2:ℝ) (v.val 1)]⟩)
  source := {p | 1+a*p.2.val < 2}
  target := {v | v.val 1 < 2}
  map_source' := fun _ h => h
  map_target' := by
    intro v hv
    change 1+a*(a*(min 2 (v.val 1)-1)) < 2
    change v.val 1 < 2 at hv
    rw [min_eq_right hv.le]
    rcases ha with rfl|rfl <;> linarith
  left_inv' := by
    intro p hp
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change a*(min 2 (1+a*p.2.val)-1) = p.2.val
    rw [min_eq_right (le_of_lt hp)]
    rcases ha with rfl|rfl <;> ring
  right_inv' := by
    intro v hv
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    change 1+a*(a*(min 2 (v.val 1)-1)) = v.val 1
    rw [min_eq_right (le_of_lt hv)]
    rcases ha with rfl|rfl <;> ring
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) continuous_const
  continuousOn_toFun := by
    apply Continuous.continuousOn
    exact ((vecSm a).continuous.comp (show Continuous coords by unfold coords; fun_prop)).subtype_mk _
  continuousOn_invFun := by
    apply Continuous.continuousOn
    have t (i : Fin 2) : Continuous (fun v : Half => v.val i) := (continuous_apply i).comp continuous_subtype_val
    exact (t 0).prodMk ((continuous_const.mul ((continuous_const.min (t 1)).sub continuous_const)).subtype_mk _)

private lemma edge {q : Strip → Y.X} (loc : IsLocalHomeomorph q)
    (plots : ∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → Strip) (x : s),
      ContinuousAt f x → (ambient coords s f x ↔ charts Y.smooth s (q ∘ f) x))
    (p : Strip) : q p ∈ boundary Y.smooth ↔ |p.2.val| = 1 := by
  obtain ⟨a,ha,eq⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ a*p.2.val = -|p.2.val| := by
    rcases le_total p.2.val 0 with h|h
    · exact ⟨1,.inl rfl,by simp [abs_of_nonpos h]⟩
    · exact ⟨-1,.inr rfl,by simp [abs_of_nonneg h]⟩
  let L := loc.localInverseAt p
  let C := L.trans (stripChart a ha)
  have lp : L (q p) = p := loc.localInverseAt_apply_self
  have hp : q p ∈ C.source := by
    refine ⟨loc.apply_self_mem_localInverseAt_source,?_⟩
    change 1+a*(L (q p)).2.val < 2
    rw [lp,eq]
    linarith [abs_nonneg p.2.val]
  have tc : DGlue.Tests (charts Y.smooth) C := by
    intro k s f x hx
    have hs : f x ∈ L.source := hx.1
    have iff (cf : ContinuousAt f x) : ambient coords s (L ∘ f) x ↔ charts Y.smooth s f x := by
      refine (plots k s _ x ((L.continuousAt hs).comp cf)).trans (DGlue.chartsCongr _ ?_)
      filter_upwards [cf.eventually (L.open_source.eventually_mem hs)] with y hy
      exact loc.apply_localInverseAt_of_mem hy
    constructor
    · intro h
      exact ⟨h.1,postPlot (vecSm a) ((iff h.1).mpr h) (Eventually.of_forall fun _ => rfl)⟩
    · rintro ⟨cf,h⟩
      exact (iff cf).mp (postPlot (fromSm a) h (Eventually.of_forall fun y =>
        vecInv ha (coords (L (f y)))))
  obtain ⟨d,hd,td,bd,_⟩ := DGlue.standard (n := 1) Y.smooth (q p)
  rw [bd _ hd,SmoothManifolds.modelFace_chart_independent d C _ hd hp
    (Cap.DiskAtlas.transition td tc hd hp) (Cap.DiskAtlas.transition tc td hp hd)]
  change 1+a*(L (q p)).2.val = 0 ↔ _
  rw [lp,eq]
  constructor <;> intro h <;> linarith

theorem coverOfTile : coverOfTileType.{u} := by
  intro Y b inst e φ _ he pres
  obtain ⟨h,ch,sh,ph,hf⟩ := pres
  have fibers : Fibers (Y := Y) φ b h := hf
  let q := fun p : Strip => h (liftTile φ b p (nearest p).choose (nearest p).choose_spec)
  have deck (p r : Strip) : q p = q r ↔ Deck b p r :=
    liftEq he fibers (nearest p).choose_spec (nearest r).choose_spec
  have rep (p : Strip) (n : ℤ) (hp : near p n) : q p = h (liftTile φ b p n hp) :=
    (liftEq he fibers (nearest p).choose_spec hp).mpr ⟨0,by simp⟩
  have same (n : ℤ) : h ∘ sheet φ b n = q := by
    funext p
    simp only [Function.comp_apply,sheet]
    split
    · exact (rep p n ‹_›).symm
    · rfl
  have cq : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨n,hp⟩ := nearest p
    rw [← same n]
    exact ch.continuousAt.comp (sheetCont φ b hp)
  have sq : Function.Surjective q := by
    intro y
    obtain ⟨v,rfl⟩ := sh y
    let p : Strip := (v.val.1/4,⟨v.val.2/width φ v.val.1,by
      apply abs_le.mp
      rw [abs_div,abs_of_pos (width_pos φ _),div_le_iff₀ (width_pos φ _),one_mul]
      exact v.property.2⟩)
    have hp : near p 0 := by
      change |4*(v.val.1/4-((0:ℤ):ℝ))| < 3
      rw [Int.cast_zero,sub_zero,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact v.property.1
    refine ⟨p,(rep p 0 hp).trans (congrArg h (Subtype.ext ?_))⟩
    simp only [liftTile,place,p,Int.cast_zero,sub_zero,turn_zero,
      mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),mul_div_cancel₀ _ (width_pos φ _).ne']
  have plots : ∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → Strip) (x : s),
      ContinuousAt f x → (ambient coords s f x ↔ charts Y.smooth s (q ∘ f) x) := by
    intro d s f x cf
    obtain ⟨n,hp⟩ := nearest (f x)
    rw [← same n]
    exact (sheetPlot φ b cf hp).trans (ph d s _ x ((sheetCont φ b hp).comp cf))
  exact ⟨q,cq,sq,plots,edge (Y := Y) (local_sheet (Y := Y) (b := b) q cq sq deck) plots,deck⟩

end JointTopology.Bands.Planar
