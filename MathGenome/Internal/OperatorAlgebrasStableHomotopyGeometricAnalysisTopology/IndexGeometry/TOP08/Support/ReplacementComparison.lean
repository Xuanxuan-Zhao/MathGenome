import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower

noncomputable section
namespace IndexGeometry.TOP08.ReplacementComparison
open JointTopology JointTopology.HandleData JointTopology.SurgeryData Topology Set Filter
open JointTopology.Cancellation.SignedChart.PlaneChart.Join
open JointTopology.ReorderData.Lower
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact
variable {k q d : ℕ} {L M N : HandleData.Closed.{0} d}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem short {r : ℝ} (hr : 0 < r) {V : Set (Tube k q r)} (op : IsOpen V)
    (base : ∀ x, (x,⟨0,le_rfl,hr⟩) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∀ x : Tube k q r, x.2.val < ε → x ∈ V := by
  let z : Ico (0:ℝ) r := ⟨0,le_rfl,hr⟩
  have sub : (univ : Set (Base k q)) ×ˢ {z} ⊆ V := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = z := ht
    exact base x
  obtain ⟨A,B,_,o,ha,hb,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op sub
  obtain ⟨ε,he,hit⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (hb (mem_singleton z)))
  refine ⟨min ε r,lt_min he hr,min_le_right _ _,fun x hx => h ⟨ha trivial,hit ?_⟩⟩
  change dist x.2.val 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.property.1]
  exact (lt_min_iff.mp hx).1

theorem align [T2Space X] [NeZero q] {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {P : Plots X} (germ : GermPlots P)
    {a : Tube k q r → X} {b : Tube k q s → X}
    (ha : openProduct (tp k q r) P a) (hb : openProduct (tp k q s) P b)
    (same : ∀ x, a (x,⟨0,le_rfl,hr⟩) = b (x,⟨0,le_rfl,hs⟩))
    (V : Set X) (cl : IsClosed V) (away : ∀ x, b (x,⟨0,le_rfl,hs⟩) ∉ V) :
    ∃ (e : X ≃ₜ X) (δ : ℝ), openProduct P P e ∧ EqOn e id V ∧ 0 < δ ∧
      ∀ (u : Tube k q r) (v : Tube k q s), u.1 = v.1 → u.2.val = v.2.val →
        u.2.val < δ → e (a u) = b v := by
  obtain ⟨ε,he,le,small⟩ := short hs (ha.1.isOpen_range.preimage hb.1.continuous)
    (fun x => ⟨_,same x⟩)
  choose g hg using fun x : Tube k q ε => (show b (shorten le x) ∈ range a from
    small _ x.2.property.2)
  have eq : a ∘ g = b ∘ shorten le := funext hg
  have og : openProduct (tp k q ε) (tp k q r) g := by
    refine ⟨(ha.1.of_comp_iff g).mp ?_,?_⟩
    · rw [eq]
      exact hb.1.comp (shortenOpen le).1
    intro z n S f x _
    have t := ha.2 _ n S (g ∘ f) x rfl
    rw [← Function.comp_assoc,eq] at t
    exact ((shortenOpen le).2 _ n S f x rfl).trans
      ((hb.2 _ n S (shorten le ∘ f) x rfl).trans t.symm)
  obtain ⟨w,hw,wr,avoid⟩ := short hr (cl.isOpen_compl.preimage ha.1.continuous)
    (fun x => show a _ ∉ V by rw [same]; exact away x)
  obtain ⟨F,δ,hF,fix,_,hd,δε,near⟩ := correct he (half_pos hw) hr g og
    (fun x => ha.1.injective ((hg _).trans (same x).symm))
  let z : Ico (0:ℝ) r := ⟨0,le_rfl,hr⟩
  let u : Ico (0:ℝ) r := ⟨w/2,(half_pos hw).le,(half_lt_self hw).trans_le wr⟩
  have cp : IsCompact ((univ : Set (Base k q)) ×ˢ Icc z u) := by
    apply isCompact_univ.prod
    rw [IsEmbedding.subtypeVal.isCompact_iff, show Subtype.val '' Icc z u = Icc (0:ℝ) (w/2) by
      ext t
      exact ⟨by rintro ⟨v,h,rfl⟩; exact h,fun h => ⟨⟨t,h.1,h.2.trans_lt u.property.2⟩,h,rfl⟩⟩]
    exact isCompact_Icc
  obtain ⟨e,hl,onA,offA⟩ := extendMotion germ ha F hF cp (by
    intro x hx
    exact fix x (le_of_not_ge fun h => hx ⟨trivial,x.2.property.1,h⟩))
  refine ⟨e,δ,hl,?_,hd,?_⟩
  · intro x hx
    by_cases h : x ∈ range a
    · obtain ⟨p,rfl⟩ := h
      rw [onA,fix p (le_trans (half_lt_self hw).le (le_of_not_gt (fun h => avoid p h hx)))]
      rfl
    exact offA _ h
  · rintro ⟨x,t⟩ ⟨y,v⟩ rfl h hδ
    let t' : Ico (0:ℝ) ε := ⟨t.val,t.property.1,lt_of_lt_of_le hδ δε⟩
    rw [onA,near x t t' rfl hδ,hg]
    exact congrArg b (Prod.ext rfl (Subtype.ext h))

def flip (i : Bool) (t : ℝ) := if i then t else -t

theorem twice (i : Bool) (t : ℝ) : flip i (flip i t) = t := by cases i <;> simp [flip]

def side {w : ℝ} (hw : 0 < w) (i : Bool) (p : Tube k q w) : SeamStrip k (q+1) w :=
  (p.1,⟨flip i p.2.val,by
    have h₀ := p.2.property.1; have h₁ := p.2.property.2
    cases i <;> simp only [flip, Bool.false_eq_true, ↓reduceIte,mem_Ioo] <;> constructor <;> linarith⟩)

theorem sideEmb {w : ℝ} (hw : 0 < w) (i : Bool) :
    IsEmbedding (side (k := k) (q := q) hw i) := by
  have e : IsEmbedding (fun t : Ico (0:ℝ) w => flip i t.val) := by
    cases i
    · exact (Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal
    · exact IsEmbedding.subtypeVal
  let f : Ico (0:ℝ) w → Ioo (-w) w := fun t => ⟨flip i t.val, by
    have := t.property.1; have ht := t.property.2
    cases i <;> simp [flip] <;> constructor <;> linarith⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp e
  exact IsEmbedding.id.prodMap hf

theorem sidePlots {w : ℝ} (hw : 0 < w) (i : Bool) (p : Tube k q w) :
    matchesAt (tp k q w) (seamTest k (q+1) w) (side hw i) p := by
  intro n s g x _
  constructor
  · rintro ⟨⟨U,o,hx,A,hA,eA⟩,⟨V,v,hy,B,hB,eB⟩⟩
    refine ⟨U ∩ V,o.inter v,⟨hx,hy⟩,fun y => ((A y).1,(A y).2,flip i (B y)),?_,?_⟩
    · have c := hA.mono (inter_subset_left (s := U) (t := V))
      have t := hB.mono (inter_subset_right (s := U) (t := V))
      exact c.fst.prodMk (c.snd.prodMk (by cases i; exact t.neg; exact t))
    filter_upwards [eA,eB] with y a b
    rw [a,b]; rfl
  · rintro ⟨U,o,hx,A,hA,eA⟩
    refine ⟨⟨U,o,hx,fun y => ((A y).1,(A y).2.1),hA.fst.prodMk hA.snd.fst,?_⟩,
      ⟨U,o,hx,fun y => flip i (A y).2.2,?_,?_⟩⟩
    · filter_upwards [eA] with y a
      rw [a]; rfl
    · cases i; exact hA.snd.snd.neg; exact hA.snd.snd
    filter_upwards [eA] with y a
    rw [a]
    exact twice _ _

variable {a : Framing L k (q+1)}

theorem panel (R : Replacement a N) (i : Bool) {P : Plots X} {leg : X → N.X}
    (emb : IsEmbedding leg) (smooth : ∀ x, matchesAt P (charts N.smooth) leg x)
    (sign : ∀ p, R.seam p ∈ range leg ↔ 0 ≤ flip i p.2.val) :
    ∃ j : Tube k q R.width → X, openProduct (tp k q R.width) P j ∧
      ∀ p, leg (j p) = R.seam (side R.pos i p) := by
  choose j hj using fun p : Tube k q R.width => (sign (side R.pos i p)).mpr
    (show 0 ≤ flip i (flip i p.2.val) by rw [twice]; exact p.2.property.1)
  have e : leg ∘ j = R.seam ∘ side R.pos i := funext hj
  refine ⟨j,⟨⟨emb.of_comp_iff.mp (by rw [e]; exact R.product.1.isEmbedding.comp (sideEmb _ _)),?_⟩,?_⟩,hj⟩
  · have eq : range j = leg ⁻¹' range R.seam := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨_,(hj p).symm⟩
      rintro ⟨p,hp⟩
      have h := (sign p).mp ⟨_,hp.symm⟩
      have ht : flip i p.2.val < R.width := by
        have := p.2.property
        cases i; exact neg_lt.mp this.1; exact this.2
      let z : Tube k q R.width := (p.1,⟨_,h,ht⟩)
      have hz : side R.pos i z = p := Prod.ext rfl (Subtype.ext (twice i _))
      exact ⟨z,emb.injective ((hj z).trans ((congrArg R.seam hz).trans hp))⟩
    rw [eq]
    exact R.product.1.isOpen_range.preimage emb.continuous
  · intro z n s f x _
    have h := smooth _ n s (j ∘ f) x rfl
    rw [← Function.comp_assoc,e] at h
    exact ((sidePlots R.pos i _ n s f x rfl).trans
      (R.product.2 _ n s (side R.pos i ∘ f) x rfl)).trans h.symm

open private pieces_closed from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing

theorem legGerms {P : Plots X} {j : X → M.X} (hj : IsEmbedding j)
    (h : ∀ x, matchesAt P (charts M.smooth) j x) : GermPlots P := by
  intro n s f g z hf
  have t := (h _ n s f z rfl).mp hf
  refine ⟨hj.isInducing.continuousAt_iff.mpr t.1,fun eg => (h _ n s g z rfl).mpr ?_⟩
  have eq := eg.fun_comp j
  refine ⟨t.1.congr eq,?_⟩
  intro c hc hx
  obtain ⟨U,o,hz,l,hl,e⟩ := t.2 c hc (eq.eq_of_nhds.symm ▸ hx)
  exact ⟨U,o,hz,l,hl,e.trans (eq.fun_comp _)⟩

def zeroAt (T : Replacement a M) (z : Rim k (q+1)) : Tube k q T.width :=
  (z,⟨0,le_rfl,T.pos⟩)

theorem aligned [T2Space X] [NeZero q] (T : Replacement a M) (S : Replacement a N)
    (i : Bool) {P : Plots X} {j : X → M.X} {l : X → N.X}
    (hj : IsEmbedding j) (hl : IsEmbedding l)
    (sj : ∀ x, matchesAt P (charts M.smooth) j x)
    (sl : ∀ x, matchesAt P (charts N.smooth) l x)
    (tj : ∀ p, T.seam p ∈ range j ↔ 0 ≤ flip i p.2.val)
    (tl : ∀ p, S.seam p ∈ range l ↔ 0 ≤ flip i p.2.val)
    (same : ∀ x (z : Rim k (q+1)), j x = T.insert (rim z.swap) → l x = S.insert (rim z.swap))
    (V : Set X) (cl : IsClosed V) (away : ∀ x (z : Rim k (q+1)), j x = T.insert (rim z.swap) → x ∉ V) :
    ∃ (e : X ≃ₜ X) (δ : ℝ), openProduct P P e ∧ EqOn e id V ∧ 0 < δ ∧
      (∀ x (z : Rim k (q+1)), j x = T.insert (rim z.swap) → e x = x) ∧
      ∀ (p : SeamStrip k (q+1) T.width) (v : SeamStrip k (q+1) S.width),
        p.1 = v.1 → p.2.val = v.2.val → |p.2.val| < δ → 0 ≤ flip i p.2.val →
        ∃ x, j x = T.seam p ∧ l (e x) = S.seam v := by
  obtain ⟨b,hb,eb⟩ := panel T i hj sj tj
  obtain ⟨c,hc,ec⟩ := panel S i hl sl tl
  have center (z : Rim k (q+1)) : j (b (zeroAt T z)) = T.insert (rim z.swap) :=
    (eb _).trans (T.center _ (show flip i 0 = 0 by cases i <;> simp [flip]))
  have eq (z : Rim k (q+1)) : b (zeroAt T z) = c (zeroAt S z) :=
    hl.injective ((same _ z (center z)).trans ((ec (zeroAt S z)).trans
      (S.center _ (show flip i 0 = 0 by cases i <;> simp [flip]))).symm)
  obtain ⟨e,δ,he,fix,hd,near⟩ := align T.pos S.pos (legGerms hj sj) hb hc eq V cl
    (fun z => by change c (zeroAt S z) ∉ V; rw [← eq]; exact away _ z (center z))
  refine ⟨e,δ,he,fix,hd,?_,?_⟩
  · intro x z hx
    rw [hj.injective (hx.trans (center z).symm)]
    exact (near _ (zeroAt S z) rfl rfl hd).trans (eq z).symm
  intro p v h hv small pos
  have bound (t w : ℝ) (ht : |t| < w) : flip i t < w := by
    cases i
    · exact neg_lt.mp (abs_lt.mp ht).1
    · exact (abs_lt.mp ht).2
  let u : Tube k q T.width := (p.1,⟨_,pos,bound _ _ (abs_lt.mpr p.2.property)⟩)
  let w : Tube k q S.width := (v.1,⟨flip i v.2.val,hv ▸ pos,bound _ _ (abs_lt.mpr v.2.property)⟩)
  refine ⟨b u,(eb u).trans (congrArg T.seam (Prod.ext rfl (Subtype.ext (twice i _)))),?_⟩
  rw [near u w h (congrArg (flip i) hv) (bound _ _ small),ec]
  exact congrArg S.seam (Prod.ext rfl (Subtype.ext (twice i _)))


theorem glue (T : Replacement a M) (S : Replacement a N)
    (f : SurgeryData.complement a ≃ₜ SurgeryData.complement a)
    (g : Wall (q+1) k ≃ₜ Wall (q+1) k)
    (fix : ∀ x p, T.keep x = T.insert p → f x = x ∧ g p = p) :
    ∃ e : M.X ≃ₜ N.X, e ∘ T.keep = S.keep ∘ f ∧ e ∘ T.insert = S.insert ∘ g := by
  let j := Sum.elim T.keep T.insert
  let l := Sum.elim (S.keep ∘ f) (S.insert ∘ g)
  have meet (x p) : T.keep x = T.insert p ↔ S.keep (f x) = S.insert (g p) := by
    constructor
    · intro h
      rw [(fix _ _ h).1,(fix _ _ h).2]
      exact (S.meet _ _).mpr ((T.meet _ _).mp h)
    intro h
    have t := (T.meet _ _).mpr ((S.meet _ _).mp h)
    obtain ⟨u,v⟩ := fix _ _ t
    rwa [f.injective u,g.injective v] at t
  have ker : ∀ x y, j x = j y ↔ l x = l y := by
    rintro (x|x) (y|y)
    · exact T.kept.injective.eq_iff.trans (S.kept.injective.comp f.injective).eq_iff.symm
    · exact meet x y
    · exact eq_comm.trans ((meet y x).trans eq_comm)
    · exact T.inserted.injective.eq_iff.trans (S.inserted.injective.comp g.injective).eq_iff.symm
  obtain ⟨i,hi⟩ := T.quotientMap.surjective.hasRightInverse
  have eq : (l ∘ i) ∘ j = l := funext fun x => (ker _ _).mp (hi (j x))
  have cont : Continuous (l ∘ i) := by
    apply T.quotientMap.continuous_iff.mpr
    change Continuous ((l ∘ i) ∘ j)
    rw [eq]
    exact (S.kept.continuous.comp f.continuous).sumElim
      (S.inserted.continuous.comp g.continuous)
  have bij : Function.Bijective (l ∘ i) := by
    constructor
    · intro x y h
      exact (hi x).symm.trans (((ker _ _).mpr h).trans (hi y))
    intro y
    obtain ⟨x|p,rfl⟩ := S.quotientMap.surjective y
    · exact ⟨j (.inl (f.symm x)),(congrFun eq _).trans (congrArg S.keep (f.apply_symm_apply x))⟩
    · exact ⟨j (.inr (g.symm p)),(congrFun eq _).trans (congrArg S.insert (g.apply_symm_apply p))⟩
  let := M.closed.1
  let := N.smooth.topologicalManifold.hausdorff
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bij) cont,
    funext fun x => congrFun eq (.inl x),funext fun p => congrFun eq (.inr p)⟩

section Positive
variable {m : ℕ} {A B C : HandleData.Closed.{0} (m+1)} {b : Framing A k (q+1)}

theorem offRim {P : Plots X} {j : X → B.X} {l : X → C.X}
    (hj : IsEmbedding j) (sj : ∀ x, matchesAt P (charts B.smooth) j x)
    (sl : ∀ x, matchesAt P (charts C.smooth) l x)
    (f : X ≃ₜ X) (hf : openProduct P P f) (e : B.X ≃ₜ C.X)
    (eq : e ∘ j = l ∘ f) (U : Set B.X) (op : IsOpen U) (sub : U ⊆ range j)
    (x : B.X) (hx : x ∈ U) : matchesAt (charts B.smooth) (charts C.smooth) e x := by
  obtain ⟨z,rfl⟩ := sub hx
  let i : (j ⁻¹' U) → X := Subtype.val
  have o : IsOpen (range (j ∘ i)) := by
    rw [range_comp,show range i = j ⁻¹' U from Subtype.range_val,image_preimage_eq_of_subset sub]
    exact op
  have h : e ∘ j ∘ i = (l ∘ f) ∘ i := by rw [← Function.comp_assoc,eq]
  apply Reorder.Germs.viaPiece (Y := B.toBody) (Z := C.toBody)
    (P := fun s p t => P s (i ∘ p) t) h (hj.injective.comp Subtype.val_injective) o ⟨z,hx⟩
  · intro n s p t _
    exact sj _ n s (i ∘ p) t rfl
  · intro n s p t _
    exact (hf.2 _ n s (i ∘ p) t rfl).trans (sl _ n s (f ∘ i ∘ p) t rfl)

theorem atRim (T : Replacement b B) (S : Replacement b C) (e : B.X ≃ₜ C.X)
    {δ : ℝ} (hd : 0 < δ)
    (agree : ∀ (p : SeamStrip k (q+1) T.width) (v : SeamStrip k (q+1) S.width),
      p.1 = v.1 → p.2.val = v.2.val → |p.2.val| < δ → e (T.seam p) = S.seam v)
    (z : Rim k (q+1)) :
    matchesAt (charts B.smooth) (charts C.smooth) e (T.insert (rim z.swap)) := by
  let U : Set (SeamStrip k (q+1) T.width) := {p | |p.2.val| < min δ S.width}
  have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  let i : U → SeamStrip k (q+1) T.width := Subtype.val
  let l : U → SeamStrip k (q+1) S.width := fun p =>
    (p.val.1,⟨p.val.2.val,abs_lt.mp (lt_of_lt_of_le p.property (min_le_right _ _))⟩)
  have h : e ∘ T.seam ∘ i = S.seam ∘ l := funext fun p =>
    agree (i p) (l p) rfl rfl (lt_of_lt_of_le p.property (min_le_left _ _))
  have o : IsOpen (range (T.seam ∘ i)) := by
    rw [range_comp,show range i = U from Subtype.range_val]
    exact T.product.1.isOpenMap _ op
  let u : U := ⟨(z,⟨0,neg_lt_zero.mpr T.pos,T.pos⟩),by
    change |(0:ℝ)| < min δ S.width
    rw [abs_zero]
    exact lt_min hd S.pos⟩
  rw [← show T.seam (i u) = T.insert (rim z.swap) from T.center _ rfl]
  apply Reorder.Germs.viaPiece (Y := B.toBody) (Z := C.toBody)
    (P := fun s p t => seamTest k (q+1) T.width s (i ∘ p) t)
    h (T.product.1.injective.comp Subtype.val_injective) o u
  · intro n s p t _
    exact T.product.2 _ n s (i ∘ p) t rfl
  · intro n s p t _
    exact S.product.2 _ n s (l ∘ p) t rfl

theorem positive [NeZero q] (T : Replacement b B) (S : Replacement b C)
    (V : Set A.X) (cl : IsClosed V) (dis : Disjoint (range b.a) V) :
    ∃ e : B.X ≃ₜ C.X, IsDiffeomorphism B.smooth C.smooth e ∧
      ∀ y : SurgeryData.complement b, y.val ∈ V → e (T.keep y) = S.keep y := by
  let := A.smooth.topologicalManifold.hausdorff
  obtain ⟨f,δ,hf,fix,hd,ff,near⟩ := aligned T S true
    (P := patchPlots A (SurgeryData.complement b)) T.kept S.kept T.keepSmooth S.keepSmooth
    (fun p => (T.sides p).1) (fun p => (S.sides p).1)
    (by
      intro x z h
      exact (S.meet _ _).mpr ((T.meet _ _).mp h))
    (Subtype.val ⁻¹' V) (cl.preimage continuous_subtype_val) (by
      intro x z h hx
      obtain ⟨w,hw,_⟩ := (T.meet _ _).mp h
      exact Set.disjoint_left.mp dis ⟨_,hw.symm⟩ hx)
  obtain ⟨g,ε,hg,_,he,gg,back⟩ := aligned T S false
    (P := wallPlots (q+1) k) T.inserted S.inserted T.insertSmooth S.insertSmooth
    (fun p => (T.sides p).2.trans (neg_nonneg.symm))
    (fun p => (S.sides p).2.trans (neg_nonneg.symm))
    (fun x z h => congrArg S.insert (T.inserted.injective h)) ∅ isClosed_empty
    (fun _ _ _ => notMem_empty _)
  obtain ⟨e,ek,ei⟩ := glue T S f g (by
    intro x p h
    obtain ⟨z,_,rfl⟩ := (T.meet _ _).mp h
    exact ⟨ff x z h,gg _ z rfl⟩)
  refine ⟨e,Reorder.Germs.diffeoOfMatches (Y := B.toBody) (Z := C.toBody) e ?_,?_⟩
  · intro x
    obtain ⟨ck,ci⟩ := pieces_closed T
    by_cases hi : x ∈ range T.insert
    · by_cases hk : x ∈ range T.keep
      · obtain ⟨p,rfl⟩ := hi
        obtain ⟨z,rfl⟩ := (insertedRim T p).mp hk
        apply atRim T S e (lt_min hd he) _ z
        intro u v h t small
        obtain ⟨d₁,d₂⟩ := lt_min_iff.mp small
        rcases le_total 0 u.2.val with hpos|hneg
        · obtain ⟨y,hy,ey⟩ := near u v h t d₁ hpos
          rw [← hy]
          exact (congrFun ek y).trans ey
        · obtain ⟨y,hy,ey⟩ := back u v h t d₂ (neg_nonneg.mpr hneg)
          rw [← hy]
          exact (congrFun ei y).trans ey
      exact offRim (B := B) (C := C) T.inserted T.insertSmooth S.insertSmooth g hg e ei
        _ ck.isOpen_compl (fun y hy => by
          by_contra h
          exact hy (keepOrInsert T y h)) x hk
    exact offRim (B := B) (C := C) T.kept T.keepSmooth S.keepSmooth f hf e ek
      _ ci.isOpen_compl (fun y hy => keepOrInsert T y hy) x hi
  · intro y hy
    exact (congrFun ek y).trans (congrArg S.keep (fix hy))

end Positive

theorem compare {d k r : ℕ} {L B N : HandleData.Closed.{0} d}
    (hd : 5 ≤ d) (_hk : 2 ≤ k) (hr : 1 ≤ r)
    (a : Framing L (k+1) (r+1)) (T : Replacement a B) (S : Replacement a N)
    (V : Set L.X) (cl : IsClosed V) (dis : Disjoint (Set.range a.a) V) :
    ∃ e : B.X ≃ₜ N.X, IsDiffeomorphism B.smooth N.smooth e ∧
      ∀ y : SurgeryData.complement a, y.val ∈ V → e (T.keep y) = S.keep y := by
  cases d with
  | zero => omega
  | succ m =>
    letI : NeZero r := ⟨by omega⟩
    exact positive T S V cl dis

end IndexGeometry.TOP08.ReplacementComparison
