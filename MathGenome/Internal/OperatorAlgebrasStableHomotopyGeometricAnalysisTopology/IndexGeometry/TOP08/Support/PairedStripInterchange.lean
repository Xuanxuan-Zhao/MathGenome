import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedStripInterchange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SMixedLowerSwap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing

noncomputable section
namespace IndexGeometry.TOP08.PairedStripInterchange
open JointTopology HandleData SurgeryData ReorderData Set SmoothManifolds
open Surgery.Strip
variable {d k q : ℕ} {A M N : HandleData.Closed.{0} d}
  {Z : Cobordism A M} {C : Cobordism A N} {b : Framing M k q}
  {X : Body.{0} (d+1)} {H : Face X M}

theorem transfer [CompactSpace X.X] (R : Step Z.outgoing C.outgoing b)
    (s : Layer X Z.W M) (bot : ∀ x, (s.foot x).val = H.map x)
    (top : ∀ x, s.strip (x,1) = Z.outgoing.map x)
    (B : Set X.X) (cp : IsCompact B) (away : Disjoint B (range (H.map ∘ b.a))) :
    ∃ T : Step H C.outgoing b, T.endMap = R.endMap ∧
      Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      ∀ u, s.old u ∈ range Z.incoming.map → T.glue.old u = R.glue.old (s.old u) := by
  obtain ⟨f,hf,face,fix⟩ := absorb signedExistence (Extension.strip Z.outgoing s bot top)
  obtain ⟨V,old,blk,_,_⟩ := Mixed.rebaseMixed (F := H) R b hf
    (congrArg range face.symm) (congrArg (· ∘ b.a) face.symm)
  let U : Step H C.outgoing b := {
    glue := V.glue
    endMap := R.endMap
    oldEnd := fun x => by rw [R.oldEnd,old,Function.comp_apply]; exact congrArg R.glue.old (congrFun face x.val).symm
    newEnd := fun x => by rw [R.newEnd,blk] }
  obtain ⟨T,J,e,_,_,sub,dis,off,_⟩ := Mixed.smallMixed U B cp away
  refine ⟨T,e,dis.mono_right (fun _ h => sub (image_subset_range _ _ h)),?_⟩
  rintro u ⟨a,ha⟩
  have bd : s.old u ∈ boundary Z.W.smooth := ha ▸ (Z.incoming.incl a).property
  have fu := fix u bd
  obtain ⟨g,hg,li,ri⟩ := hf.2
  have ub := (diffeomorph_boundary_iff X.smooth Z.W.smooth
    ⟨⟨f,g,li,ri⟩,hf.1,hg⟩ u).mp (show f u ∈ boundary Z.W.smooth by rw [fu]; exact bd)
  have un : u ∉ range H.map := by
    rintro ⟨x,rfl⟩
    exact disjoint_left.mp Z.separate (mem_range_self a)
      ⟨x,Subtype.ext ((congrFun face x).symm.trans (fu.trans ha.symm))⟩
  rw [off u ub un]
  change V.glue.old u = _
  rw [old,Function.comp_apply,fu]

open C3_1 C3_1.Time

/-- Make a cylinder with the actual endpoint coordinates as both markings. -/
theorem markedCylinder (N : HandleData.Closed.{0} d) :
    ∃ (D : Cobordism N N) (j : N.X × unitInterval → D.W.X),
      initialProduct N D.W j ∧ (∀ x, D.incoming.map x = j (x,0)) ∧
      (∀ x, D.outgoing.map x = j (x,1)) := by
  obtain ⟨E,h,g⟩ := exists_boundaryless_euclidean_smoothManifold N.smooth N.closed.2
  obtain ⟨S,c⟩ := covers_exists E
  have e : IsDiffeomorphism N.smooth E id := ⟨h,id,g,fun _ => rfl,fun _ => rfl⟩
  have he := DGlue.embeddingOfMatches (S := N.smooth) (T := E) Topology.IsEmbedding.id h
    (fun _ _ _ f x _ => DGlue.diffeoPlots e f x)
  have p := paramEmb he
  obtain ⟨F,G,lo,hi,sep,cov⟩ := makeEnds (A := N) (B := N) (bulkBody S)
    (slice 0) (slice 1) (p.comp (slice_param c 0)) (p.comp (slice_param c 1))
    (fun _ _ eq => zero_ne_one (congrArg Prod.snd eq)) (boundary_eq c)
  let := N.closed.1
  refine ⟨⟨bulkBody S,inferInstanceAs (CompactSpace (N.X × unitInterval)),F,G,sep,cov⟩,
    id,⟨⟨Topology.IsOpenEmbedding.id,?_⟩,Function.surjective_id⟩,congrFun lo,congrFun hi⟩
  exact fun _ _ s f x _ => Surgery.TraceCharts.cylPlots c e s f x

set_option maxHeartbeats 800000 in
theorem extend (C : Cobordism A N) :
    ∃ (Y : Body.{0} (d+1)) (s : Layer C.W Y N),
      (∀ x, (s.foot x).val = C.outgoing.map x) ∧
      ∀ u, u ∈ range C.incoming.map → s.old u ∈ boundary Y.smooth := by
  obtain ⟨D,j,prod,lo,hi⟩ := markedCylinder N
  obtain ⟨_,l,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  obtain ⟨r,_,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  let I : GlueData.Input d := ⟨C.W,D.W,C.compact,D.compact,N,N,C.outgoing,D.incoming,
    l,r,id,identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨Q⟩ := DGlue.topology I
  obtain ⟨S,_,bd,left,right,_⟩ := DGlue.gluedAtlas Q
  let Y : Body (d+1) := ⟨Q.Y,.halfSpace,S⟩
  have ends : boundary S = Q.i '' range C.incoming.map ∪ Q.j '' range D.outgoing.map :=
    bd.trans (congrArg₂ (· ∪ ·) (congrArg (Q.i '' ·) (unused C))
      (congrArg (Q.j '' ·) (unused (swap D))))
  let := N.closed.1
  refine ⟨Y, { old := Q.i
               foot := C.outgoing.incl
               clopen := C.outgoing.components
               footEmb := (faceParam C.outgoing).embedding
               oldEmb := DGlue.embeddingOfMatches Q.left (DGlue.smoothOfMatches Q.left.continuous left) left
               strip := Q.j ∘ j
               stripEmb := Q.right.comp prod.1.1.isEmbedding
               product := fun _ n s f x _ => (prod.1.2 _ n s f x rfl).trans (right _ n s _ x rfl)
               bottom := fun x => ((Q.meet _ _).mpr ⟨x,rfl,lo x⟩).symm
               meet := ?_
               cover := ?_
               top := ?_ },fun _ => rfl,?_⟩
  · rintro ⟨x,t⟩
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨a,_,eq⟩ := (Q.meet _ _).mp hw
      exact congrArg Prod.snd (prod.1.1.injective (eq.symm.trans (lo a)))
    · intro ht
      change t = 0 at ht
      subst t
      exact ⟨_,(Q.meet _ _).mpr ⟨x,rfl,lo x⟩⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨w,rfl⟩ := Q.quotient.surjective y
    cases w with
    | inl u => exact Or.inr ⟨u,rfl⟩
    | inr v =>
      obtain ⟨p,hp⟩ := prod.2 v
      exact Or.inl ⟨p,congrArg Q.j hp⟩
  · rintro ⟨x,t⟩
    change Q.j (j (x,t)) ∈ boundary S ↔ t = 1
    rw [ends]
    constructor
    · rintro (⟨_,⟨u,rfl⟩,e⟩|⟨_,⟨v,rfl⟩,e⟩)
      · obtain ⟨z,hz,_⟩ := (Q.meet _ _).mp e
        exact (disjoint_left.mp C.separate (mem_range_self u) ⟨z,Subtype.ext hz⟩).elim
      · exact congrArg Prod.snd (prod.1.1.injective ((Q.right.injective e).symm.trans (hi v)))
    · rintro rfl
      exact Or.inr ⟨_,⟨x,hi x⟩,rfl⟩
  · intro u hu
    change Q.i u ∈ boundary S
    rw [ends]
    exact Or.inl ⟨u,hu,rfl⟩

/-- A signed absorption can be made stationary on any compact subset
of the old body missing the bottom of the new strip. -/
theorem relativeStretch {W Y : Body.{0} (d+1)} {s : Layer W Y N}
    (p : Signed s) (K : Set W.X) (cp : IsCompact K)
    (off : Disjoint K (range (Subtype.val ∘ s.foot))) :
    ∃ a : Stretch p.r, ∀ x ∈ K, p.push a (s.old x) = s.old x := by
  let := N.closed.1
  let := Y.smooth.topologicalManifold.hausdorff
  let U := N.X × Icc (-p.r/2) (0:ℝ)
  let i : U → Surgery.Strip.Band N p.r := fun z =>
    (z.1,⟨z.2.val,lt_of_lt_of_le (by linarith [p.pos]) z.2.property.1,
      z.2.property.2.trans zero_le_one⟩)
  have ci : Continuous i := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let D := (p.j ∘ i) ⁻¹' (s.old '' K)
  have co : IsCompact D :=
    ((cp.image (embeddingPlots (A := W) (B := Y) s.oldEmb).1.continuous).isClosed.preimage
      (p.prod.1.continuous.comp ci)).isCompact
  have neg (z : U) (h : z ∈ D) : z.2.val < 0 := by
    refine lt_of_le_of_ne z.2.property.2 ?_
    intro e
    have eq : p.j (i z) = s.strip (z.1,0) := by
      refine Eq.trans ?_ (p.agree z.1 0)
      exact congrArg p.j (Prod.ext rfl (Subtype.ext e))
    obtain ⟨x,hx,ex⟩ := h
    have he := s.oldEmb.2.1 (ex.trans (eq.trans (s.bottom z.1)))
    exact disjoint_left.mp off hx ⟨z.1,he.symm⟩
  obtain ⟨δ,hd,hs,bound⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ p.r ∧ ∀ z ∈ D, z.2.val ≤ -δ/2 := by
    by_cases ne : D.Nonempty
    · obtain ⟨z,hz,mx⟩ := co.exists_isMaxOn ne (f := fun z => z.2.val)
        (continuous_subtype_val.comp continuous_snd).continuousOn
      refine ⟨-z.2.val,neg_pos.mpr (neg z hz),by linarith [z.2.property.1,p.pos],?_⟩
      intro w hw
      exact (show w.2.val ≤ z.2.val from mx hw).trans (by linarith [neg z hz])
    exact ⟨p.r,p.pos,le_rfl,fun z hz => (ne ⟨z,hz⟩).elim⟩
  obtain ⟨b⟩ := stretch hd
  let a : Stretch p.r := ⟨b.f,b.smooth,b.mono,b.zero,
    fun x h => b.fixed x (by linarith),b.inverse⟩
  refine ⟨a,?_⟩
  intro x hx
  by_cases hu : s.old x ∈ range p.j
  · obtain ⟨u,eu⟩ := hu
    have ho : p.j u ∈ range s.old := ⟨x,eu.symm⟩
    have le : u.2.val ≤ -δ/2 := by
      by_cases h : -p.r/2 ≤ u.2.val
      · exact bound (u.1,⟨_,h,(p.old_iff u).mp ho⟩) ⟨x,hx,eu.symm⟩
      linarith
    rw [← eu,p.push_j]
    exact congrArg p.j (Prod.ext rfl (Subtype.ext ((p.formula a u ho).trans (b.fixed _ le))))
  exact p.outside a hu

/-- Transport both halves of a layer by a single diffeomorphism. -/
theorem transportLayer {W Y V : Body.{0} (d+1)} (s : Layer W Y N)
    {g : Y.X → V.X} (dg : IsDiffeomorphism Y.smooth V.smooth g) :
    ∃ t : Layer W V N, t.foot = s.foot ∧ t.old = g ∘ s.old ∧ t.strip = g ∘ s.strip := by
  obtain ⟨op,sur⟩ := Lower.diffeoProduct dg
  have eg := DGlue.embeddingOfMatches op.1.isEmbedding dg.1 op.2
  refine ⟨{ old := g ∘ s.old
            foot := s.foot
            clopen := s.clopen
            footEmb := s.footEmb
            oldEmb := TransversePreimage.smoothEmbedding_comp _ _ _ _ _ s.oldEmb eg
            strip := g ∘ s.strip
            stripEmb := op.1.isEmbedding.comp s.stripEmb
            product := fun _ n D f x _ =>
              (s.product _ n D f x rfl).trans (op.2 _ n D _ x rfl)
            bottom := fun x => congrArg g (s.bottom x)
            meet := fun z => by
              rw [Function.comp_apply,range_comp,op.1.injective.mem_set_image,s.meet]
            cover := by rw [range_comp,range_comp,← image_union,s.cover,image_univ,sur.range_eq]
            top := fun z => (Lower.regularBoundary (Lower.regularDiffeo dg _)).trans (s.top z) },
            rfl,rfl,rfl⟩

/-- Absorb the auxiliary cylinder, keeping a specified compact set pointwise fixed. -/
theorem relativeLayer (C : Cobordism A N) (K : Set C.W.X)
    (cp : IsCompact K) (off : Disjoint K (range C.outgoing.map)) :
    ∃ t : Layer C.W C.W N, (∀ x, (t.foot x).val = C.outgoing.map x) ∧
      (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, u ∈ K → t.old u = u := by
  let := C.compact
  obtain ⟨Y,s,bot,_⟩ := extend C
  obtain ⟨p⟩ := signedExistence s
  have eq : Subtype.val ∘ s.foot = C.outgoing.map := funext bot
  obtain ⟨a,fix⟩ := relativeStretch p K cp (eq.symm ▸ off)
  obtain ⟨sm,g,hg,li,ri⟩ := p.diffeo a
  have dg : IsDiffeomorphism Y.smooth C.W.smooth g := ⟨hg,_,sm,ri,li⟩
  obtain ⟨t,ft,old,strip⟩ := transportLayer s dg
  refine ⟨t,by rw [ft]; exact bot,?_,?_⟩
  · intro x
    rw [strip,Function.comp_apply,← p.push_bottom a,s.bottom,bot]
    exact li _
  · intro u hu
    rw [old]
    exact (congrArg g (fix u hu)).symm.trans (li u)

/-- The interchange with a protected subset of the incoming face. -/
theorem incoming [CompactSpace X.X] (R : Step Z.outgoing C.outgoing b)
    (base : R.glue.old ∘ Z.incoming.map = C.incoming.map)
    (s : Layer X Z.W M) (bot : ∀ x, (s.foot x).val = H.map x)
    (top : ∀ x, s.strip (x,1) = Z.outgoing.map x)
    (B : Set X.X) (cp : IsCompact B) (away : Disjoint B (range (H.map ∘ b.a))) :
    ∃ (T : Step H C.outgoing b) (t : Layer C.W C.W N),
      T.endMap = R.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = C.outgoing.map x) ∧
      (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ range Z.incoming.map → t.old (T.glue.old u) = R.glue.old (s.old u) := by
  obtain ⟨T,e,l,keep⟩ := transfer R s bot top B cp away
  let := A.closed.1
  have cpA := isCompact_range (continuous_iff_continuousAt.mpr fun x =>
    ((faceParam C.incoming).sm x).1)
  have sep : Disjoint (range C.incoming.map) (range C.outgoing.map) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext e⟩
  obtain ⟨t,h₁,h₂,h₃⟩ := relativeLayer C _ cpA sep
  refine ⟨T,t,e,l,h₁,h₂,fun u hu => ?_⟩
  rw [keep u hu]
  apply h₃
  obtain ⟨x,hx⟩ := hu
  exact ⟨x,(congrFun base x).symm.trans (congrArg R.glue.old hx)⟩

namespace Flat
open Real Filter Topology

/-- The new graph agrees with the old half-plane boundary for w ≥ 0. -/
def weight (ε w : ℝ) : ℝ := smoothTransition (-w / ε)
def graph (ε w : ℝ) : ℝ := -w + 2 * w * weight ε w
def domain (r ε : ℝ) : Set Plane :=
  {p | p ∈ square r ∧ graph ε (p.1 - p.2) ≤ p.1 + p.2}

theorem graph_smooth (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (graph ε) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (weight ε) :=
    smoothTransition.contDiff.comp (contDiff_id.neg.div_const ε)
  exact contDiff_id.neg.add ((contDiff_const.mul contDiff_id).mul hw)

variable {ε r : ℝ}

theorem positive (he : 0 < ε) {w : ℝ} (hw : w < 0) : 0 < weight ε w :=
  smoothTransition.pos_of_pos (div_pos (neg_pos.mpr hw) he)

theorem tail (he : 0 < ε) {w : ℝ} (hw : w ≤ -ε) : weight ε w = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ he).mpr (by linarith))

theorem graph_iff (ε : ℝ) (p : Plane) :
    graph ε (p.1-p.2) ≤ p.1+p.2 ↔ (p.1-p.2)*weight ε (p.1-p.2) ≤ p.1 := by
  unfold graph
  constructor <;> intro h <;> linarith

def first (ε : ℝ) (p : Plane) := max p.1 0 + min p.1 0 * weight ε (p.1-p.2)
def forward (ε : ℝ) (p : Plane) : Plane :=
  (first ε p, first ε p - (p.1-p.2))
def lower (ε : ℝ) (p : Plane) := min 0 (max (p.1-p.2) (p.1 / weight ε (p.1-p.2)))
def undo (ε : ℝ) (p : Plane) := max p.1 0 + lower ε p
def backward (ε : ℝ) (p : Plane) : Plane := (undo ε p, undo ε p - (p.1-p.2))

theorem cont_forward (ε : ℝ) : Continuous (forward ε) := by
  have hw : Continuous (weight ε) := smoothTransition.continuous.comp
    (continuous_id.neg.div_const ε)
  unfold forward first
  fun_prop

theorem cont_lower (he : 0 < ε) : Continuous (lower ε) := by
  have hw : Continuous (weight ε) := smoothTransition.continuous.comp
    (continuous_id.neg.div_const ε)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.1-p.2 < 0
  · exact continuousAt_const.min ((continuousAt_fst.sub continuousAt_snd).max
      (continuousAt_fst.div (hw.continuousAt.comp (continuousAt_fst.sub continuousAt_snd))
        (positive he h).ne'))
  have hn := le_of_not_gt h
  have e : lower ε p = 0 := min_eq_left (hn.trans (le_max_left _ _))
  have b : Continuous (fun q : Plane => min 0 (q.1-q.2)) := by fun_prop
  rw [ContinuousAt,e]
  have t := b.tendsto p
  simp only [min_eq_left hn] at t
  exact t.squeeze tendsto_const_nhds (fun q => min_le_min le_rfl (le_max_left _ _))
    (fun q => min_le_left _ _)

theorem cont_backward (he : 0 < ε) : Continuous (backward ε) := by
  have h := cont_lower he
  unfold backward undo
  fun_prop

theorem fixed_left (ε : ℝ) (p : Plane) (hp : 0 ≤ p.1) : forward ε p = p := by
  ext <;> simp [forward,first,max_eq_left hp,min_eq_right hp]

theorem fixed_far (he : 0 < ε) (p : Plane) (h : p.1-p.2 ≤ -ε) : forward ε p = p := by
  have e : first ε p = p.1 := by
    rw [first,tail he h,mul_one,max_add_min,add_zero]
  ext <;> simp [forward,e]

theorem small (p : Plane) (hu : p.1 ≤ 0) (hv : 0 ≤ p.2) (h : -ε < p.1-p.2) :
    p ∈ square ε := by
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem fixed (he : 0 < ε) {p : Plane} (hp : p ∈ angle r) (out : p ∉ square ε) :
    forward ε p = p := by
  rcases le_or_gt 0 p.1 with h|h
  · exact fixed_left ε p h
  · exact fixed_far he p (le_of_not_gt fun e => out (small p h.le (hp.2.resolve_left h.not_ge) e))

theorem diff (p : Plane) : (forward ε p).1 - (forward ε p).2 = p.1-p.2 :=
  sub_sub_cancel _ _

theorem bounds (he : 0 < ε) (p : Plane) (hu : p.1 < 0) (hv : 0 ≤ p.2) :
    (p.1-p.2)*weight ε (p.1-p.2) ≤ first ε p ∧ first ε p < 0 ∧
    p.1-p.2 ≤ first ε p := by
  have hw := positive he (show p.1-p.2 < 0 by linarith)
  have ho : weight ε (p.1-p.2) ≤ 1 := smoothTransition.le_one _
  rw [first,max_eq_right hu.le,min_eq_left hu.le,zero_add]
  exact ⟨mul_le_mul_of_nonneg_right (sub_le_self _ hv) hw.le,mul_neg_of_neg_of_pos hu hw,
    (sub_le_self _ hv).trans (by nlinarith)⟩

theorem maps (he : 0 < ε) (hr : ε < r) : MapsTo (forward ε) (angle r) (domain r ε) := by
  intro p hp
  rw [domain,mem_ofPred_eq,graph_iff,diff]
  rcases le_or_gt 0 p.1 with hu|hu
  · rw [fixed_left ε p hu]
    refine ⟨hp.1,?_⟩
    rcases le_total (p.1-p.2) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (smoothTransition.nonneg _)).trans hu
    · have z : weight ε (p.1-p.2) = 0 :=
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) he.le)
      rwa [z,mul_zero]
  have hv := hp.2.resolve_left hu.not_ge
  obtain ⟨lo,neg,ge⟩ := bounds he p hu hv
  refine ⟨?_,lo⟩
  rcases le_or_gt (p.1-p.2) (-ε) with h|h
  · rw [fixed_far he p h]
    exact hp.1
  · exact small (forward ε p) neg.le (sub_nonneg.mpr ge) (by rw [diff]; linarith)

theorem undo_left (ε : ℝ) (p : Plane) (h : 0 ≤ p.1) : backward ε p = p := by
  have nn : 0 ≤ p.1 / weight ε (p.1-p.2) := div_nonneg h (smoothTransition.nonneg _)
  have z : lower ε p = 0 := min_eq_left (nn.trans (le_max_right _ _))
  ext <;> simp [backward,undo,z,max_eq_left h]

theorem inverse (he : 0 < ε) {p : Plane} (hp : p ∈ angle r) :
    backward ε (forward ε p) = p := by
  rcases le_or_gt 0 p.1 with hu|hu
  · rw [fixed_left ε p hu,undo_left ε p hu]
  have hv := hp.2.resolve_left hu.not_ge
  have neg := (bounds he p hu hv).2.1
  have hw := positive he (show p.1-p.2 < 0 by linarith)
  have eq : undo ε (forward ε p) = p.1 := by
    rw [undo,lower,diff]
    change max (first ε p) 0 + min 0 (max (p.1-p.2) (first ε p / _)) = _
    rw [max_eq_right neg.le,first,max_eq_right hu.le,min_eq_left hu.le,zero_add,zero_add,
      mul_div_cancel_right₀ _ hw.ne',max_eq_right (sub_le_self _ hv),min_eq_right hu.le]
  exact Prod.ext eq (by change undo ε _ - _ = _; rw [eq,diff,sub_sub_cancel])

theorem onto (he : 0 < ε) (hr : ε < r) : SurjOn (forward ε) (angle r) (domain r ε) := by
  intro p hp
  rcases le_or_gt 0 p.1 with hu|hu
  · exact ⟨p,⟨hp.1,Or.inl hu⟩,fixed_left ε p hu⟩
  have h := (graph_iff ε p).mp hp.2
  have hw : p.1-p.2 < 0 := by
    by_contra! hn
    exact hu.not_ge ((mul_nonneg hn (smoothTransition.nonneg _)).trans h)
  have hc := positive he hw
  let a := p.1 / weight ε (p.1-p.2)
  have ha : a < 0 := div_neg_of_neg_of_pos hu hc
  have hl : p.1-p.2 ≤ a := (le_div_iff₀ hc).mpr h
  let q : Plane := (a,a-(p.1-p.2))
  have w : q.1-q.2 = p.1-p.2 := sub_sub_cancel _ _
  have v : 0 ≤ q.2 := sub_nonneg.mpr hl
  have e : first ε q = p.1 := by
    rw [first,w,max_eq_right ha.le,min_eq_left ha.le,zero_add]
    exact div_mul_cancel₀ _ hc.ne'
  have eq : forward ε q = p :=
    Prod.ext e (by change first ε q - _ = _; rw [w,e,sub_sub_cancel])
  refine ⟨q,⟨?_,Or.inr v⟩,eq⟩
  rcases le_or_gt (q.1-q.2) (-ε) with far|near
  · rw [← fixed_far he q far,eq]
    exact hp.1
  exact small q ha.le v (by linarith)

theorem back (he : 0 < ε) (hr : ε < r) {p : Plane} (hp : p ∈ domain r ε) :
    backward ε p ∈ angle r ∧ forward ε (backward ε p) = p := by
  obtain ⟨q,hq,rfl⟩ := onto he hr hp
  rw [inverse he hq]
  exact ⟨hq,rfl⟩

/-- Rounding coordinates that leave the entire old side unaltered. -/
def change (he : 0 < ε) (hr : ε < r) : angle r ≃ₜ domain r ε where
  toFun p := ⟨forward ε p.val,maps he hr p.property⟩
  invFun p := ⟨backward ε p.val,(back he hr p.property).1⟩
  left_inv p := Subtype.ext (inverse he p.property)
  right_inv p := Subtype.ext (back he hr p.property).2
  continuous_toFun := ((cont_forward ε).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cont_backward he).comp continuous_subtype_val).subtype_mk _

theorem change_fixed (he : 0 < ε) (hr : ε < r) (p : angle r) (out : p.val ∉ square ε) :
    (change he hr p).val = p.val := fixed he p.property out

theorem change_left (he : 0 < ε) (hr : ε < r) (p : angle r) (hu : 0 ≤ p.val.1) :
    (change he hr p).val = p.val := fixed_left ε _ hu

end Flat
open Filter Topology
variable {Y : Body.{0} (d+1)} {a : Wall k q → X.X}

private theorem inCoordinates {U : Type} [TopologicalSpace U] {P : Plots U}
    {j : U → X.X} {i : X.X → Y.X} (ei : IsEmbedding i)
    (hj : openProduct P (charts X.smooth) j)
    (test : ∀ v, matchesAt P (charts Y.smooth) (i ∘ j) v)
    (u : U) : matchesAt (charts X.smooth) (charts Y.smooth) i (j u) := by
  intro n D f z hz
  by_cases cf : ContinuousAt f z
  · let : Nonempty U := ⟨u⟩
    let l := Function.invFun j ∘ f
    have e : j ∘ l =ᶠ[𝓝 z] f := by
      filter_upwards [cf.eventually (hj.1.isOpen_range.eventually_mem ⟨u,hz.symm⟩)] with x h
      exact Function.invFun_eq h
    exact (DGlue.chartsCongr X.smooth e).symm.trans (((hj.2 _ n D l z rfl).symm.trans
      (test _ n D l z rfl)).trans (DGlue.chartsCongr Y.smooth (e.fun_comp i)))
  exact iff_of_false (fun h => cf h.1) (fun h => cf (ei.isInducing.continuousAt_iff.mpr h.1))

theorem wallMatches {P : Pushout X Y a} {z : Wall k q} (s : signedPatch P z) :
    matchesAt (charts X.smooth) (charts Y.smooth) P.old (a z) := by
  obtain ⟨U,r,_,hz,hr,_,j,l,h,hj,hl,_,base,side⟩ := s
  let u : U × Ico (0:ℝ) r := (⟨z,hz⟩,⟨0,le_rfl,hr⟩)
  have e : l u = a z := (base u rfl).1
  rw [← e]
  apply inCoordinates P.oldEmb hl _ u
  let up : Ico (0:ℝ) r → Ioo (-r) r :=
    fun t => ⟨t.val,(neg_lt_zero.mpr hr).trans_le t.property.1,t.property.2⟩
  have eq : P.old ∘ l = j ∘ Prod.map id up := funext fun p => (side p _ rfl).1.symm
  rw [eq]
  exact fun _ n D f x _ => hj.2 _ n D (Prod.map id up ∘ f) x rfl

/-- Sufficient coordinate condition for smoothness of the whole old summand,
including all points on the rim. -/
def LeftFixed {P : Pushout X Y a} (R : Rounding P) : Prop :=
  ∀ p : angle R.radius, 0 ≤ p.val.1 → (R.change p).val = p.val

theorem zoneLeft (T : Attachment X Y a) (x : X.X) (hx : T.old x ∈ T.rounding.zone) :
    ∃ u, T.rounding.left u = x ∧ u.2.val ∈ square T.rounding.support := by
  let R := T.rounding
  obtain ⟨⟨z,t⟩,sq,e⟩ := hx
  let p := R.change.symm t
  have ep : R.chart (z,R.change p) = T.old x := by
    rw [show R.change p = t from R.change.apply_symm_apply _]
    exact e
  have pos : 0 ≤ p.val.1 := by
    by_contra h
    let v : quadrant R.radius := ⟨p.val,p.property.1,le_of_not_ge h,p.property.2.resolve_left h⟩
    have b : T.block (R.right (z,v)) = T.old x := (R.blockChart (z,v)).trans ep
    obtain ⟨w,_,hw⟩ := (T.meet _ _).mp b.symm
    exact h ((R.rightWall (z,v)).mp ⟨w,hw⟩).ge
  let u : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,pos⟩)
  have ex : R.left u = x := T.oldEmb.injective ((R.oldChart u).trans ep)
  exact ⟨u,ex,sq⟩

theorem oldMatches (T : Attachment X Y a) (fix : LeftFixed T.rounding) (x : X.X) :
    matchesAt (charts X.smooth) (charts Y.smooth) T.old x := by
  let R := T.rounding
  by_cases hx : T.old x ∈ R.zone
  · obtain ⟨u,ex,_⟩ := zoneLeft T x hx
    rw [← ex]
    apply inCoordinates T.oldEmb R.leftProduct _ u
    let m : Rim k q × leftHalf R.radius → Rim k q × R.domain :=
      fun v => (v.1,R.change ⟨v.2.val,v.2.property.1,Or.inl v.2.property.2⟩)
    have eq : T.old ∘ R.left = R.chart ∘ m := funext R.oldChart
    rw [eq]
    intro v n D f y _
    have same : (fun w : Rim k q × R.domain => (w.1.1.val,w.1.2.val,w.2.val)) ∘ (m ∘ f) =
        (fun w : Rim k q × leftHalf R.radius => (w.1.1.val,w.1.2.val,w.2.val)) ∘ f :=
      funext fun i => Prod.ext rfl (Prod.ext rfl (fix _ (f i).2.property.2))
    refine Iff.trans ?_ (R.product.2 _ n D (m ∘ f) y rfl)
    unfold seamPlots ambient
    dsimp only
    rw [same]
  by_cases h : x ∈ range a
  · obtain ⟨z,rfl⟩ := h
    exact wallMatches (T.glue z hx)
  exact T.original x hx h

theorem oldEmbedding (T : Attachment X Y a) (fix : LeftFixed T.rounding) :
    IsSmoothEmbedding X.smooth Y.smooth T.old :=
  DGlue.embeddingOfMatches T.oldEmb
    (DGlue.smoothOfMatches T.oldEmb.continuous (oldMatches T fix)) (oldMatches T fix)

theorem protectedImage (R : Step Z.outgoing C.outgoing b) {K : Set Z.W.X}
    (off : Disjoint K (range Z.outgoing.map)) :
    Disjoint (R.glue.old '' K) (range C.outgoing.map) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy⟩
  obtain ⟨p,rfl⟩ := R.endMap.quotientMap.surjective y
  apply disjoint_left.mp off hx
  cases p with
  | inl z =>
    exact ⟨z.val,R.glue.oldEmb.injective ((R.oldEnd z).symm.trans hy)⟩
  | inr z =>
    obtain ⟨w,hw,_⟩ := (R.glue.meet x (free z)).mp (hy.symm.trans (R.newEnd z))
    exact ⟨b.a w,hw⟩

/-- A sufficient special case for compact sets away from the cut. -/
theorem finish (R : Step Z.outgoing C.outgoing b) (s : Layer X Z.W M)
    {K : Set Z.W.X} (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    {B : Set X.X} (T : Step H C.outgoing b) (endEq : T.endMap = R.endMap)
    (locality : Disjoint (T.glue.old '' B) T.glue.rounding.zone)
    (keep : ∀ u, s.old u ∈ K → T.glue.old u = R.glue.old (s.old u)) :
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (U : Step H G b) (t : Layer Y C.W N),
      U.endMap = R.endMap ∧ Disjoint (U.glue.old '' B) U.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = G.map x) ∧ (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ K → t.old (U.glue.old u) = R.glue.old (s.old u) := by
  obtain ⟨t,h₁,h₂,h₃⟩ := relativeLayer C _ (cp.image R.glue.oldEmb.continuous)
    (protectedImage R off)
  refine ⟨C.W,C.outgoing,T,t,endEq,locality,h₁,h₂,fun u hu => ?_⟩
  rw [keep u hu]
  exact h₃ _ ⟨_,hu,rfl⟩

/-- A correction on the final body acts on the whole layer. It need only
be relative to the parametrized outgoing face. -/
theorem finishAfterStrip (R : Step Z.outgoing C.outgoing b) (s : Layer X Z.W M)
    {K : Set Z.W.X} {B : Set X.X} {G : Face Y N}
    (T : Step H G b) (endEq : T.endMap = R.endMap)
    (locality : Disjoint (T.glue.old '' B) T.glue.rounding.zone)
    (t : Layer Y C.W N) (bot : ∀ x, (t.foot x).val = G.map x)
    (top : ∀ x, t.strip (x,1) = C.outgoing.map x)
    {g : C.W.X → C.W.X} (dg : IsDiffeomorphism C.W.smooth C.W.smooth g)
    (rel : ∀ x, g (C.outgoing.map x) = C.outgoing.map x)
    (keep : ∀ u, s.old u ∈ K → g (t.old (T.glue.old u)) = R.glue.old (s.old u)) :
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (U : Step H G b) (v : Layer Y C.W N),
      U.endMap = R.endMap ∧ Disjoint (U.glue.old '' B) U.glue.rounding.zone ∧
      (∀ x, (v.foot x).val = G.map x) ∧ (∀ x, v.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ K → v.old (U.glue.old u) = R.glue.old (s.old u) := by
  obtain ⟨v,ft,old,strip⟩ := transportLayer t dg
  refine ⟨Y,G,T,v,endEq,locality,by rw [ft]; exact bot,?_,?_⟩
  · intro x
    rw [strip,Function.comp_apply,top,rel]
  rw [old]
  exact keep

/-- The exterior part of the cut obstructs imposing the protected
equality before inserting the layer in the fixed target. -/
theorem exteriorObstruction (R : Step Z.outgoing C.outgoing b)
    (s : Layer X Z.W M) {K : Set Z.W.X} (off : Disjoint K (range Z.outgoing.map))
    (T : Step H C.outgoing b) (z : SurgeryData.complement b)
    (mem : s.old (H.map z.val) ∈ K) :
    T.glue.old (H.map z.val) ≠ R.glue.old (s.old (H.map z.val)) := by
  intro e
  exact disjoint_left.mp (protectedImage R off) ⟨_,mem,rfl⟩
    ⟨_,(T.oldEnd z).trans e⟩

/-- On the relative interior of the protected set, even at the rim,
the demanded equality forces the new old map to preserve and reflect plots. -/
theorem necessaryMatches (R : Step Z.outgoing C.outgoing b) (s : Layer X Z.W M)
    {K : Set Z.W.X} (off : Disjoint K (range Z.outgoing.map))
    (chart : Disjoint (R.glue.old '' K) (range R.glue.rounding.chart))
    {G : Face Y N} (T : Step H G b) (t : Layer Y C.W N)
    (keep : ∀ u, s.old u ∈ K → t.old (T.glue.old u) = R.glue.old (s.old u))
    (u : X.X) (hu : s.old ⁻¹' K ∈ 𝓝 u) :
    matchesAt (charts X.smooth) (charts Y.smooth) T.glue.old u := by
  have h : s.old u ∈ K := (show u ∈ s.old ⁻¹' K from mem_of_mem_nhds hu)
  have hz : R.glue.old (s.old u) ∉ R.glue.rounding.zone := fun he =>
    disjoint_left.mp chart ⟨_,h,rfl⟩ (image_subset_range _ _ he)
  have hf : s.old u ∉ range (Z.outgoing.map ∘ b.a) := by
    rintro ⟨w,hw⟩
    exact disjoint_left.mp off h ⟨b.a w,hw⟩
  have l := (embeddingPlots (A := X) (B := Z.W) s.oldEmb).2
  have r := (embeddingPlots (A := Y) (B := C.W) t.oldEmb).2
  intro n D f z ez
  by_cases cf : ContinuousAt f z
  · have eq : t.old ∘ T.glue.old ∘ f =ᶠ[𝓝 z] R.glue.old ∘ s.old ∘ f := by
      rw [← ez] at hu
      filter_upwards [cf.preimage_mem_nhds hu] with w hw
      exact keep _ hw
    exact (l _ n D f z ez).trans (((R.glue.original _ hz hf n D _ z
      (congrArg s.old ez)).trans (DGlue.chartsCongr C.W.smooth eq).symm).trans
      (r _ n D (T.glue.old ∘ f) z rfl).symm)
  exact iff_of_false (fun h => cf h.1)
    (fun h => cf (T.glue.oldEmb.isInducing.continuousAt_iff.mpr h.1))

section Compression
open Lower
open private slide slideProduct slide_apply cut from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy

/-- Extend a level path into an arbitrarily small outgoing collar. -/
theorem relativePath (C : Cobordism A N) (φ : LevelPath N)
    {D : Set C.W.X} (cp : IsCompact D) (off : Disjoint D (range C.outgoing.map)) :
    ∃ t : C.W.X ≃ₜ C.W.X, openProduct (charts C.W.smooth) (charts C.W.smooth) t ∧
      (∀ y, t (C.outgoing.map y) = C.outgoing.map (φ.act 1 y)) ∧
      (∀ y ∈ D, t y = y) ∧ ∀ y ∈ boundary C.W.smooth, y ∉ range C.outgoing.map → t y = y := by
  let := N.closed.1
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨_,J,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  obtain ⟨r,hr,shrink⟩ := DCollar.shorten (X := N.toBody) J cp.isClosed.isOpen_compl
    (fun _ hy h => disjoint_left.mp off h hy)
  obtain ⟨L,w,miss,_⟩ := shrink r hr le_rfl
  obtain ⟨U,width,coords⟩ := DCollar.scale L 1 r zero_lt_one hr (by rw [w,mul_one])
  have sub : range U.j ⊆ Dᶜ := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨t,_,e⟩ := coords p
    exact miss ⟨(p.1,t),e.symm⟩
  let E : Set (Ico (0:ℝ) U.width) := {x | x.val ≤ 1/2}
  have ce : IsCompact E := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : Subtype.val '' E = Icc (0:ℝ) (1/2) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property.1,hy⟩
      · rintro ⟨h,k⟩
        exact ⟨⟨x,h,k.trans_lt (by rw [width]; norm_num)⟩,k,rfl⟩
    rw [e]
    exact isCompact_Icc
  have stationary (p : N.X × Ico (0:ℝ) U.width) (h : p ∉ univ ×ˢ E) : slide φ U.width p = p := by
    have lt : 1/2 < p.2.val := lt_of_not_ge fun hx => h ⟨trivial,hx⟩
    have z : cut p.2.val = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [slide_apply,z,φ.zero]
    rfl
  obtain ⟨t,ht,onU,away⟩ := extendMotion (chartGerms C.W) U.product (slide φ U.width)
    (slideProduct φ U.width) (isCompact_univ.prod ce) stationary
  refine ⟨t,ht,?_,fun y hy => away y (fun h => sub h hy),?_⟩
  · intro y
    rw [← U.base,onU,slide_apply]
    simp only [cut,mul_zero,sub_zero,Real.smoothTransition.one,U.base]
  · intro y hy h
    apply away
    rintro ⟨⟨x,r⟩,rfl⟩
    have e : r = ⟨0,le_rfl,U.pos⟩ := Subtype.ext ((U.inward _).mp hy)
    exact h ⟨x,by subst r; exact (U.base x).symm⟩


private theorem invariantRegion {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (h : U ≃ₜ U) {j : V → U} {m : V ≃ₜ V} (onJ : ∀ v, h (j v) = j (m v))
    (away : ∀ x ∉ range j, h x = x) (P : U → Prop)
    (inv : ∀ v, P (j (m v)) ↔ P (j v)) (x : U) : P (h x) ↔ P x := by
  by_cases hx : x ∈ range j
  · obtain ⟨v,rfl⟩ := hx
    rw [onJ,inv]
  rw [away x hx]

private theorem correctedOn {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (h : U ≃ₜ U) {j : V → U} {m : V ≃ₜ V} (onJ : ∀ v, h (j v) = j (m v))
    (away : ∀ x ∉ range j, h x = x) {x : U} (P : U → Prop)
    (inside : ∀ p, j p = x → P (j (m.symm p))) (outside : x ∉ range j → P x) :
    P (h.symm x) := by
  by_cases hx : x ∈ range j
  · obtain ⟨p,hp⟩ := hx
    have e : h.symm x = j (m.symm p) :=
      h.symm_apply_eq.mpr (by rw [onJ,Homeomorph.apply_symm_apply,hp])
    exact e.symm ▸ inside p hp
  rw [h.symm_apply_eq.mpr (away x hx).symm]
  exact outside hx

set_option maxHeartbeats 1100000 in
/-- The panel motion and its correction have different supports.
The motion on Z misses K by the chart hypothesis. The level correction
on C misses the protected image by choice of collar. -/
theorem relativePanels (hk : 2 ≤ k) (hq : 2 ≤ q)
    (S : Step Z.outgoing C.outgoing b) {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (S.glue.old '' K) (range S.glue.rounding.chart))
    {δ : ℝ} (pos : 0 < δ) (sm : δ < S.glue.rounding.support) :
    ∃ c : SeamChange S,
      (∀ x ∈ K, c.base x = x ∧ c.target (S.glue.old x) = S.glue.old x) ∧
      ∀ p, p.2.val ∈ square S.glue.rounding.support →
        ∃ v, c.base (S.glue.rounding.left p) = S.glue.rounding.left v ∧
          v.2.val ∈ square δ := by
  let R := S.glue.rounding
  let := Z.W.smooth.topologicalManifold.hausdorff
  obtain ⟨r,lo,hi⟩ := exists_between R.small
  obtain ⟨m,path⟩ := panelMotionExists (k := k) (q := q) pos (sm.trans lo) hi
  obtain ⟨φ,kl,ko,il,io⟩ := panelTrace (by omega : 1 ≤ k)
    (by have := b.dim; omega : k < d) b.dim S pos sm lo hi m path
  obtain ⟨t,st,endAct,fixed,bd⟩ := relativePath C φ (cp.image S.glue.oldEmb.continuous)
    (protectedImage S off)
  have act {x y} (h : ∃ z, C.outgoing.map z = x ∧ C.outgoing.map (φ.act 1 z) = y) :
      t x = y := by
    obtain ⟨z,rfl,rfl⟩ := h
    exact endAct z
  obtain ⟨_,cl,fl⟩ := m.kl
  obtain ⟨_,ch,fh⟩ := m.kh
  obtain ⟨f,sf,lf,fo⟩ := extendMotion (chartGerms Z.W) R.leftProduct m.l m.sl cl fl
  obtain ⟨g,sg,rg,go⟩ := extendMotion handleGerms R.rightProduct m.h m.sh ch fh
  obtain ⟨e,edge⟩ := wallAction g (invariantRegion g rg go (· ∈ range wall)
    (fun p => by rw [R.rightWall,R.rightWall,m.side]))
  have coord (z) : f (Z.outgoing.map (b.a z)) = Z.outgoing.map (b.a (e z)) := by
    apply S.glue.oldEmb.injective
    exact (coordinatedWall (@wallInRight) S m f g lf fo rg go z).trans
      ((congrArg S.glue.block (edge z)).trans ((S.glue.meet _ _).mpr ⟨e z,rfl,rfl⟩).symm)
  have center (z : Rim k q) : g (wall (rim z)) = wall (rim z) := by
    have hr := R.pos.trans R.small
    let p : Rim k q × quadrant R.radius := (z,⟨(0,0),by simp [quadrant,square,hr]⟩)
    exact (congrArg g (R.center p rfl)).symm.trans
      ((rg p).trans ((congrArg R.right (m.center p rfl)).trans (R.center p rfl)))
  let c : SeamChange S := {
    base := f
    disk := g
    target := t
    edge := e
    baseSmooth := sf
    diskSmooth := sg
    targetSmooth := st
    baseEdge := coord
    diskEdge := edge
    boundaryMap := invariantRegion f lf fo (· ∈ boundary Z.W.smooth)
      (fun p => by rw [R.leftFace,R.leftFace,m.face])
    freeMap := invariantRegion g rg go (· ∈ freeFace k q)
      (fun p => by rw [R.rightFree,R.rightFree,m.top])
    center := center
    keep := fun x => correctedOn f lf fo (x := Z.outgoing.map x.val)
      (fun u => t (S.glue.old u) = S.glue.old (Z.outgoing.map x.val))
      (fun p hp => (act (kl x p hp)).trans (congrArg S.glue.old hp))
      (fun h => act (ko x h))
    insert := fun x => correctedOn g rg go (x := free x)
      (fun u => t (S.glue.block u) = S.glue.block (free x))
      (fun p hp => (act (il x p hp)).trans (congrArg S.glue.block hp))
      (fun h => act (io x h))
    off := by
      intro x hx miss
      have out : x ∉ range R.left := by
        rintro ⟨p,rfl⟩
        exact miss (leftBoundary S p hx)
      obtain ⟨reg,sep⟩ := regularStep S hx miss
      rw [f.symm_apply_eq.mpr (fo x out).symm]
      exact bd _ ((regularBoundary reg).mpr hx) sep }
  refine ⟨c,?_,fun p hp => ⟨m.l p,lf p,m.leftSmall p ⟨hp.1.trans lo,hp.2.trans lo⟩⟩⟩
  intro x hx
  refine ⟨fo x ?_,fixed _ ⟨x,hx,rfl⟩⟩
  rintro ⟨p,rfl⟩
  exact disjoint_left.mp avoid ⟨_,hx,rfl⟩ ⟨_,(R.oldChart p).symm⟩

set_option maxHeartbeats 800000 in
/-- Compress the rounding zone away from a second compact set while
preserving the first compact set and the entire replacement. -/
theorem relativeSmall (hk : 2 ≤ k) (hq : 2 ≤ q)
    (S : Step Z.outgoing C.outgoing b) {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (S.glue.old '' K) (range S.glue.rounding.chart))
    {B : Set Z.W.X} (cb : IsCompact B) (miss : Disjoint B (range (Z.outgoing.map ∘ b.a))) :
    ∃ T : Step Z.outgoing C.outgoing b, T.endMap = S.endMap ∧
      Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      EqOn T.glue.old S.glue.old K ∧
      Disjoint (T.glue.old '' K) (range T.glue.rounding.chart) ∧
      (LeftFixed S.glue.rounding → LeftFixed T.glue.rounding) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := Z.compact
  have safe : range (id ∘ S.glue.block) ⊆ (S.glue.old '' B)ᶜ := by
    rintro _ ⟨p,rfl⟩ ⟨x,hx,e⟩
    obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp e
    exact disjoint_left.mp miss hx ⟨w,hw⟩
  obtain ⟨δ,pos,sm,sq⟩ := smallSquares S.glue continuous_id
    (cb.image S.glue.oldEmb.continuous).isClosed.isOpen_compl safe
  obtain ⟨c,fix,shrink⟩ := relativePanels hk hq S cp off avoid pos sm
  let T := c.transport S.glue.rounding rfl
  have eq : EqOn T.glue.old S.glue.old K := by
    intro x hx
    obtain ⟨ex,ey⟩ := fix x hx
    exact (congrArg T.glue.old ex).symm.trans ((c.oldMove x).trans ey)
  refine ⟨T,rfl,?_,eq,?_,fun h => h⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hz
    obtain ⟨u,eu,hu⟩ := zoneLeft T.glue x hz
    obtain ⟨v,ev,hv⟩ := shrink u hu
    have ex : S.glue.rounding.left v = x := ev.symm.trans eu
    exact sq v.1 ⟨v.2.val,v.2.property.1,Or.inl v.2.property.2⟩ hv
      ⟨x,hx,(congrArg S.glue.old ex.symm).trans (S.glue.rounding.oldChart v)⟩
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨p,hp⟩
  have e : c.target (S.glue.rounding.chart p) = c.target (S.glue.old x) :=
    hp.trans ((eq hx).trans (fix x hx).2.symm)
  exact disjoint_left.mp avoid ⟨x,hx,rfl⟩ ⟨p,c.target.injective e⟩

end Compression

/-- Rebase without changing any replacement data. -/
theorem rebase (S : Step Z.outgoing C.outgoing b) {f : X.X → Z.W.X}
    (hf : IsDiffeomorphism X.smooth Z.W.smooth f)
    (face : f ∘ H.map = Z.outgoing.map) :
    ∃ U : Step H C.outgoing b, U.endMap = S.endMap ∧
      U.glue.old = S.glue.old ∘ f ∧ U.glue.rounding.zone = S.glue.rounding.zone := by
  obtain ⟨V,old,blk,zone,_⟩ := Mixed.rebaseMixed (F := H) S b hf
    (congrArg range face.symm) (congrArg (· ∘ b.a) face.symm)
  refine ⟨⟨V.glue,S.endMap,?_,?_⟩,rfl,old,zone⟩
  · intro x
    exact (S.oldEnd x).trans ((congrArg S.glue.old (congrFun face x.val).symm).trans
      (congrFun old (H.map x.val)).symm)
  · intro x
    exact (S.newEnd x).trans (congrFun blk (free x)).symm

theorem compressedRebase (hk : 2 ≤ k) (hq : 2 ≤ q)
    (R : Step Z.outgoing C.outgoing b) {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (R.glue.old '' K) (range R.glue.rounding.chart))
    {B : Set X.X} (cb : IsCompact B) (miss : Disjoint B (range (H.map ∘ b.a)))
    {f : X.X → Z.W.X} (hf : IsDiffeomorphism X.smooth Z.W.smooth f)
    (face : f ∘ H.map = Z.outgoing.map) :
    ∃ (S : Step Z.outgoing C.outgoing b) (T : Step H C.outgoing b),
      T.endMap = R.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      T.glue.old = S.glue.old ∘ f ∧ EqOn S.glue.old R.glue.old K ∧
      (LeftFixed R.glue.rounding → LeftFixed S.glue.rounding) := by
  obtain ⟨g,_,li,_⟩ := hf.2
  have away : Disjoint (f '' B) (range (Z.outgoing.map ∘ b.a)) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨w,hw⟩
    exact disjoint_left.mp miss hx ⟨w,li.injective ((congrFun face (b.a w)).trans hw)⟩
  obtain ⟨S,endS,loc,fix,_,pres⟩ := relativeSmall hk hq R cp off avoid
    (cb.image (continuous_iff_continuousAt.mpr (fun x => (hf.1 x).1))) away
  obtain ⟨T,endT,old,zone⟩ := rebase S hf face
  refine ⟨S,T,endT.trans endS,?_,old,fix,pres⟩
  rw [old,zone,image_comp]
  exact loc

theorem interchangeAway [CompactSpace X.X] (hk : 2 ≤ k) (hq : 2 ≤ q)
    (R : Step Z.outgoing C.outgoing b) {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (R.glue.old '' K) (range R.glue.rounding.chart))
    (s : Layer X Z.W M) (bot : ∀ x, (s.foot x).val = H.map x)
    (top : ∀ x, s.strip (x,1) = Z.outgoing.map x)
    (cut : Disjoint K (range (s.old ∘ H.map)))
    {B : Set X.X} (cb : IsCompact B) (miss : Disjoint B (range (H.map ∘ b.a))) :
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (T : Step H G b) (t : Layer Y C.W N),
      T.endMap = R.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = G.map x) ∧ (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ K → t.old (T.glue.old u) = R.glue.old (s.old u) := by
  let := Z.W.smooth.topologicalManifold.hausdorff
  obtain ⟨p⟩ := signedExistence s
  have compact : IsCompact (s.old ⁻¹' K) :=
    (cp.isClosed.preimage (embeddingPlots (A := X) (B := Z.W) s.oldEmb).1.continuous).isCompact
  have sep : Disjoint (s.old ⁻¹' K) (range (Subtype.val ∘ s.foot)) := by
    rw [show Subtype.val ∘ s.foot = H.map from funext bot,disjoint_left]
    rintro _ hx ⟨y,rfl⟩
    exact disjoint_left.mp cut hx ⟨y,rfl⟩
  obtain ⟨a,fix⟩ := relativeStretch p _ compact sep
  have face : (p.push a ∘ s.old) ∘ H.map = Z.outgoing.map := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,← bot,← s.bottom,p.push_bottom,top]
  obtain ⟨S,T,et,loc,old,keep,_⟩ := compressedRebase hk hq R cp off avoid cb miss (p.diffeo a) face
  refine finish R s cp off T et loc ?_
  intro u hu
  rw [old,Function.comp_apply,Function.comp_apply,fix u hu]
  exact keep hu

namespace Flat
open RelativeTrace.Graph
open private planeChange postPlane from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction
open scoped ContDiff

theorem graphBound (ε w : ℝ) : |graph ε w| ≤ |w| := by
  have hn : 0 ≤ weight ε w := Real.smoothTransition.nonneg _
  have ho : weight ε w ≤ 1 := Real.smoothTransition.le_one _
  unfold graph
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw,abs_le]
    constructor <;> nlinarith
  rw [abs_of_nonpos hw,abs_le]
  constructor <;> nlinarith

theorem graphTail {ε w : ℝ} (he : 0 < ε) (h : ε ≤ |w|) : graph ε w = -|w| := by
  unfold graph
  rcases le_total 0 w with hw|hw
  · have z : weight ε w = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) he.le)
    rw [z,abs_of_nonneg hw]
    ring
  rw [abs_of_nonpos hw] at h ⊢
  rw [tail he (by linarith : w ≤ -ε)]
  ring

variable {P : Pushout X Y a}

private theorem squareTransport {ρ b : ℝ} (hb : b < ρ) (e : Plane ≃ₜ Plane)
    (firstEq : ∀ p, (e p).1 = p.1)
    (stay : ∀ p, 2*b ≤ |p.2| + |p.1| → e p = p) (w h : ℝ) :
    slice w (e (w,h)).2 ∈ square ρ ↔ slice w h ∈ square ρ := by
  have back (p : Plane) (hp : 2*ρ ≤ |p.2| + |p.1|) : e p = p := stay _ (by linarith)
  rw [squareIff,squareIff]
  by_cases hs : |h| + |w| < 2*ρ
  · refine iff_of_true ?_ hs
    by_contra! bad
    have pe := back (e (w,h)) (by rw [firstEq]; exact bad)
    rw [e.injective pe] at bad
    exact hs.not_ge bad
  rw [back (w,h) (le_of_not_gt hs)]

/-- A diffeomorphism of ambient planes taking the given graph domain
to a flat-sided one. It preserves the difference coordinate. -/
theorem graphTransport (R : Rounding P) :
    ∃ ε b : ℝ, 0 < ε ∧ ε < b ∧ b < R.radius ∧
    ∃ F : Plane ≃ₜ Plane, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ p, p ∉ square b → F p = p) ∧
      (∀ p, (F p).1 - (F p).2 = p.1-p.2) ∧
      ∀ p, p ∈ R.domain ↔ F p ∈ domain R.radius ε := by
  obtain ⟨r,hr,lt,bound,eq,far⟩ := graphBounds R
  obtain ⟨b,hb,br⟩ := exists_between lt
  have small (w : ℝ) (hw : |w| ≤ r) : |graph r w| + |w| ≤ 2*r := by
    linarith [graphBound r w]
  obtain ⟨e,sm,si,fst,mono,fix,onG⟩ :=
    move hr hb R.graph (graph r) R.smooth (graph_smooth _) bound small
  have out (p : Plane) (h : 2*b ≤ |p.2| + |p.1|) := fix p (Or.inl h)
  have shape (w s : ℝ) : slice w s ∈ R.domain ↔
      slice w (e (w,s)).2 ∈ square R.radius ∧ -(-graph r w) ≤ (e (w,s)).2 := by
    rw [squareTransport br e fst out,neg_neg]
    by_cases sq : slice w s ∈ square R.radius
    · rw [and_iff_right sq,domainIff R sq]
      rcases le_total |w| r with h|h
      · rw [← show (e (w,R.graph w)).2 = graph r w from congrArg Prod.snd (onG w h)]
        exact (mono w).le_iff_le.symm
      have stay : e (w,s) = (w,s) := by
        rcases le_or_gt b |w| with hw|hw
        · exact fix _ (.inr (.inl hw))
        exact fix _ (.inr (.inr ((eq w h (hw.trans br)).trans (graphTail hr h).symm)))
      rw [stay,graphTail hr h]
      exact far w s h sq
    exact iff_of_false (fun m => sq (by rw [R.shape] at m; exact m.1)) (fun h => sq h.1)
  obtain ⟨F,hF,iF,st,diff,mem⟩ :=
    planeChange R (φ := fun w => -graph r w) e sm si fst out shape
  refine ⟨r,b,hr,hb,br,F,hF,iF,st,diff,fun p => ?_⟩
  simpa only [domain,mem_ofPred_eq,neg_neg] using mem p

private theorem chartProduct (R : Rounding P) {D : Set Plane}
    (F : Plane ≃ₜ Plane) (sf : ContDiff ℝ ∞ F) (si : ContDiff ℝ ∞ F.symm)
    (shape : ∀ p, p ∈ R.domain ↔ F p ∈ D) :
    openProduct (seamPlots k q D) (charts Y.smooth)
      (R.chart ∘ ((Homeomorph.refl (Rim k q)).prodCongr (F.subtype shape).symm)) := by
  let J := F.subtype shape
  let g := (Homeomorph.refl (Rim k q)).prodCongr J.symm
  apply Lower.plotComp _ R.product
  refine ⟨g.isOpenEmbedding,?_⟩
  intro z n s f x _
  constructor
  · exact postPlane F.symm si J.symm (fun _ => rfl) f x
  · intro h
    have m : seamPlots k q D s (g.symm ∘ (g ∘ f)) x :=
      postPlane F sf J (fun _ => rfl) (g ∘ f) x h
    rwa [show g.symm ∘ (g ∘ f) = f from funext fun y => g.symm_apply_apply _] at m

/-- Replace the graph by a flat-sided graph using only smooth chart
changes. Both summand maps stay literally the same at this stage. -/
theorem prepare (B : Attachment X Y a) :
    ∃ (D : Attachment X Y a) (ε : ℝ), 0 < ε ∧ ε < D.rounding.support ∧
      D.old = B.old ∧ D.block = B.block ∧
      D.rounding.domain = domain D.rounding.radius ε ∧
      range D.rounding.chart = range B.rounding.chart ∧
      boundaryCoord D.rounding = boundaryCoord B.rounding := by
  let R := B.rounding
  obtain ⟨ε,b,he,eb,br,F,sf,si,stay,wd,shape⟩ := graphTransport R
  let J := F.subtype shape
  let g := (Homeomorph.refl (Rim k q)).prodCongr J.symm
  have undo (z : Rim k q) (p : angle R.radius) :
      (R.chart ∘ g) (z,J (R.change p)) = R.chart (z,R.change p) :=
    congrArg R.chart (Prod.ext rfl (J.symm_apply_apply _))
  let T : Rounding B.toPushout := {
    R with
    graph := graph ε
    smooth := graph_smooth ε
    support := max R.support b
    pos := R.pos.trans_le (le_max_left _ _)
    small := max_lt R.small br
    domain := domain R.radius ε
    shape := rfl
    change := R.change.trans J
    fixed := by
      intro p out
      have no (t) (h : t ≤ max R.support b) : p.val ∉ square t :=
        fun m => out ⟨m.1.trans_le h,m.2.trans_le h⟩
      change F (R.change p).val = _
      rw [R.fixed p (no _ (le_max_left _ _)),stay _ (no _ (le_max_right _ _))]
    chart := R.chart ∘ g
    product := chartProduct R F sf si shape
    oldChart := fun p => (R.oldChart p).trans (undo _ _).symm
    blockChart := fun p => (R.blockChart p).trans (undo _ _).symm }
  have inc : R.zone ⊆ T.zone := by
    rintro _ ⟨⟨z,v⟩,hv,rfl⟩
    refine ⟨(z,J v),?_,congrArg R.chart (Prod.ext rfl (J.symm_apply_apply v))⟩
    change (R.change.symm (J.symm (J v))).val ∈ square (max R.support b)
    rw [J.symm_apply_apply]
    exact ⟨hv.1.trans_le (le_max_left _ _),hv.2.trans_le (le_max_left _ _)⟩
  let D : Attachment X Y a := {
    B with
    rounding := T
    original := fun x hx => B.original x (mt (@inc _) hx)
    added := fun x hx => B.added x (mt (@inc _) hx)
    glue := fun z hz => B.glue z (mt (@inc _) hz) }
  refine ⟨D,ε,he,eb.trans_le (le_max_right _ _),rfl,rfl,rfl,g.surjective.range_comp R.chart,?_⟩
  funext w
  change boundaryCoord T w = boundaryCoord R w
  unfold boundaryCoord
  by_cases hw : |w| < R.radius
  · rw [dite_eq_left hw,dite_eq_left hw]
    exact wd (R.change (sharp R w hw)).val
  rw [dite_eq_right hw,dite_eq_right hw]


open RelativeTrace.Graph RelativeTrace.Graph.Scalar


set_option maxHeartbeats 800000 in
/-- Correct the negative ray by a homeomorphism supported on the added side.
The correction there needs no smoothness. -/
theorem negativeCorrection (R : Rounding P)
    (h : ∀ w : ℝ, 0 ≤ w → boundaryCoord R w = w) :
    ∃ L : angle R.radius ≃ₜ angle R.radius,
      (∀ p, 0 ≤ p.val.1 → L p = p) ∧
      (∀ p, p.val ∉ square R.support → L p = p) ∧
      (∀ p, p.val.2 = 0 → (L p).val = (boundaryCoord R p.val.1,0)) := by
  let B : Base R.support := ⟨boundaryOrder R,fun x hx =>
    (boundaryOrder_apply _ _).trans (boundary_fixed R x hx)⟩
  let g := Change.refl R.support
  let F := fun t => interp B g (t / R.support)
  have form (t x) : F t x = (1-Real.smoothTransition (t / R.support)) * boundaryCoord R x +
      Real.smoothTransition (t / R.support) * x := by
    rw [← boundaryOrder_apply]
    rfl
  have fixed (t x) (hx : 0 ≤ x ∨ R.support ≤ |x|) : F t x = x := by
    rw [form,hx.elim (h _) (boundary_fixed R _)]
    ring
  have ct : Continuous (fun p : Plane => (p.2/R.support,p.1)) := (continuous_snd.div_const _).prodMk continuous_fst
  have cont : Continuous (fun p : Plane => F p.2 p.1) :=
    (interp_cont B g).comp ct
  let H : Plane ≃ₜ Plane := {
    toFun := fun p => (F p.2 p.1,p.2)
    invFun := fun p => ((F p.2).symm p.1,p.2)
    left_inv := fun p => Prod.ext ((F p.2).symm_apply_apply _) rfl
    right_inv := fun p => Prod.ext ((F p.2).apply_symm_apply _) rfl
    continuous_toFun := cont.prodMk continuous_snd
    continuous_invFun := ((inv_cont (interp B g) (interp_cont B g)).comp
      ct).prodMk continuous_snd }
  have mem (p : Plane) : p ∈ angle R.radius ↔ H p ∈ angle R.radius := by
    have iff : |p.1| < R.radius ↔ |F p.2 p.1| < R.radius := by
      rw [abs_lt,abs_lt]
      conv => rhs; lhs; lhs; rw [← fixed p.2 (-R.radius)
        (.inr (by rw [abs_neg]; exact R.small.le.trans (le_abs_self _)))]
      conv => rhs; rhs; rhs; rw [← fixed p.2 R.radius (.inl (R.pos.trans R.small).le)]
      rw [(F p.2).lt_iff_lt,(F p.2).lt_iff_lt]
    have sign : 0 ≤ p.1 ↔ 0 ≤ F p.2 p.1 := by
      conv => rhs; lhs; rw [← fixed p.2 0 (.inl le_rfl)]
      exact (F p.2).le_iff_le.symm
    exact and_congr (and_congr iff Iff.rfl) (or_congr sign Iff.rfl)
  refine ⟨H.subtype mem,fun p hp => Subtype.ext (Prod.ext (fixed _ _ (.inl hp)) rfl),?_,?_⟩
  · intro p out
    apply Subtype.ext
    refine Prod.ext (show F p.val.2 p.val.1 = p.val.1 from ?_) rfl
    by_cases hx : 0 ≤ p.val.1
    · exact fixed _ _ (.inl hx)
    by_cases small : |p.val.1| < R.support
    · have hy := p.property.2.resolve_left hx
      have big : R.support ≤ |p.val.2| := le_of_not_gt (fun a => out ⟨small,a⟩)
      rw [abs_of_nonneg hy] at big
      rw [form,Real.smoothTransition.one_of_one_le ((one_le_div R.pos).mpr big)]
      ring
    exact fixed _ _ (.inr (le_of_not_gt small))
  intro p hp
  change (F p.val.2 p.val.1,p.val.2) = _
  rw [form,hp]
  simp


def Straight (R : Rounding P) : Prop := ∀ w : ℝ, 0 ≤ w → boundaryCoord R w = w

theorem sameOnRays (R : Rounding P) (he : 0 < ε) (hr : ε < R.radius)
    (shape : R.domain = domain R.radius ε)
    (h : Straight R) (L : angle R.radius ≃ₜ angle R.radius)
    (left : ∀ p, 0 ≤ p.val.1 → L p = p)
    (right : ∀ p, p.val.2 = 0 → (L p).val = (boundaryCoord R p.val.1,0))
    (p : angle R.radius) (ray : (p.val.1 = 0 ∧ p.val.2 ≤ 0) ∨
      (p.val.1 ≤ 0 ∧ p.val.2 = 0)) :
    (R.change p).val = (change he hr (L p)).val := by
  let w := p.val.1 - p.val.2
  have hw : |w| < R.radius := by
    rcases ray with ⟨e,_⟩|⟨_,e⟩
    · simpa [w,e] using p.property.1.2
    simpa [w,e] using p.property.1.1
  have sh : p = sharp R w hw := by
    apply Subtype.ext
    change p.val = slice w (-|w|)
    have sum : p.val.1 + p.val.2 = -|w| := by
      unfold w
      rcases ray with ⟨e,m⟩|⟨m,e⟩
      · rw [e,zero_sub,abs_neg,abs_of_nonpos m]; ring
      rw [e,sub_zero,abs_of_nonpos m]; ring
    rw [← sum]
    exact (sumDiff.symm_apply_apply _).symm
  let v := boundaryCoord R w
  have value : (R.change p).val = slice v (R.graph v) := by
    rw [sh,boundary_image]
  have coord : (L p).val.1 - (L p).val.2 = v := by
    unfold v w
    rcases ray with ⟨e,m⟩|⟨_,e⟩
    · rw [left p e.ge,h _ (by linarith)]
    rw [right p e,e,sub_zero,sub_zero]
  have rayL : ((L p).val.1 = 0 ∧ (L p).val.2 ≤ 0) ∨
      ((L p).val.1 ≤ 0 ∧ (L p).val.2 = 0) := by
    rcases ray with ⟨e,m⟩|⟨m,e⟩
    · rw [left p e.ge]; exact .inl ⟨e,m⟩
    rw [right p e]
    have le := (boundaryOrder R).monotone m
    rw [boundaryOrder_apply,boundaryOrder_apply,h _ le_rfl] at le
    exact .inr ⟨le,rfl⟩
  have hv : |v| < R.radius := by
    rw [← coord]
    rcases rayL with ⟨e,_⟩|⟨_,e⟩
    · simpa [e] using (L p).property.1.2
    simpa [e] using (L p).property.1.1
  have eq : R.graph v = graph ε v := by
    have one : slice v (R.graph v) ∈ R.domain := by
      rw [← value]; exact (R.change p).property
    have two : slice v (graph ε v) ∈ R.domain := by
      rw [shape,domain,mem_ofPred_eq,squareIff]
      refine ⟨by linarith [graphBound ε v],?_⟩
      have e := sumDiff.apply_symm_apply (v,graph ε v)
      exact le_of_eq ((congrArg (graph ε) (congrArg Prod.fst e)).trans
        (congrArg Prod.snd e).symm)
    have sq : slice v (graph ε v) ∈ square R.radius := by
      rw [squareIff]; linarith [graphBound ε v]
    apply le_antisymm ((domainIff R sq).mp two)
    rw [shape,domain,mem_ofPred_eq] at one
    have e := sumDiff.apply_symm_apply (v,R.graph v)
    exact (congrArg (graph ε) (congrArg Prod.fst e)).symm.le.trans
      (one.2.trans (congrArg Prod.snd e).le)
  rw [value,eq]
  change slice v _ = forward ε (L p).val
  have hf : first ε (L p).val = v * weight ε v := by
    unfold first
    rw [← coord]
    rcases rayL with ⟨e,m⟩|⟨m,e⟩
    · have z : weight ε (0-(L p).val.2) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
      rw [e,z]; simp
    rw [e,max_eq_right m,min_eq_left m,zero_add,sub_zero]
  unfold forward
  rw [hf,coord]
  change slice v _ = (_, _ - v)
  ext <;> simp only [RelativeTrace.Graph.slice,graph] <;> ring

open private leftIff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace

/-- Install the change on the whole quotient. The chart image remains
unchanged and the moving homeomorphism fixes its complement. -/
theorem install (B : Attachment X Y a)
    (he : 0 < ε) (hs : ε < B.rounding.support)
    (shape : B.rounding.domain = domain B.rounding.radius ε) (h : Straight B.rounding) :
    ∃ (D : Attachment X Y a) (F : Y.X ≃ₜ Y.X),
      LeftFixed D.rounding ∧ D.old = F ∘ B.old ∧ D.block = F ∘ B.block ∧
      range D.rounding.chart = range B.rounding.chart ∧
      (∀ y ∉ range B.rounding.chart, F y = y) ∧
      (∀ z (p : angle B.rounding.radius),
        ((p.val.1 = 0 ∧ p.val.2 ≤ 0) ∨ (p.val.1 ≤ 0 ∧ p.val.2 = 0)) →
        F (B.rounding.chart (z,B.rounding.change p)) = B.rounding.chart (z,B.rounding.change p)) := by
  let R := B.rounding
  have hr := hs.trans R.small
  obtain ⟨L,left,stay,right⟩ := negativeCorrection R h
  let J := L.trans ((change he hr).trans (Homeomorph.setCongr shape.symm))
  have fixedJ (p : angle R.radius) (hp : p.val ∉ square R.support) :
      (J p).val = p.val := by
    change (change he hr (L p)).val = _
    rw [stay p hp]
    exact change_fixed he hr p (fun m => hp ⟨m.1.trans hs,m.2.trans hs⟩)
  obtain ⟨F,onR,out⟩ := moveChange R J fixedJ
  obtain ⟨t,ht,lt⟩ := exists_between R.small
  let D := replaceChange B J R.pos ht lt fixedJ F onR out
  have lf : LeftFixed D.rounding := by
    intro p hu
    change (change he hr (L p)).val = _
    rw [left p hu]
    exact change_left he hr p hu
  refine ⟨D,F,lf,rfl,rfl,rfl,
    fun y h => out y (fun m => h (image_subset_range _ _ m)),?_⟩
  intro z p ray
  exact (onR z p).trans (congrArg R.chart (Prod.ext rfl
    (Subtype.ext (sameOnRays R he hr shape h L left right p ray).symm)))

theorem installMarked (S : Step Z.outgoing C.outgoing b)
    (he : 0 < ε) (hs : ε < S.glue.rounding.support)
    (shape : S.glue.rounding.domain = domain S.glue.rounding.radius ε)
    (h : Straight S.glue.rounding) :
    ∃ T : Step Z.outgoing C.outgoing b, T.endMap = S.endMap ∧ LeftFixed T.glue.rounding ∧
      range T.glue.rounding.chart = range S.glue.rounding.chart ∧
      ∀ x, S.glue.old x ∉ range S.glue.rounding.chart → T.glue.old x = S.glue.old x := by
  let R := S.glue.rounding
  obtain ⟨D,F,flat,old,blk,rng,out,ray⟩ := install S.glue he hs shape h
  refine ⟨⟨D,S.endMap,?_,?_⟩,rfl,flat,rng,fun x hx => (congrFun old x).trans (out _ hx)⟩
  · intro x
    rw [S.oldEnd,old,Function.comp_apply]
    symm
    by_cases hit : S.glue.old (Z.outgoing.map x.val) ∈ range R.chart
    · obtain ⟨p,hp⟩ := old_in_chart R _ hit
      have side := (leftIff S p).mp ⟨x,hp.symm⟩
      rw [← hp,R.oldChart]
      exact ray _ _ (.inl side)
    exact out _ hit
  · intro x
    rw [S.newEnd,blk,Function.comp_apply]
    symm
    by_cases hit : S.glue.block (free x) ∈ range R.chart
    · obtain ⟨p,hp⟩ := block_in_chart R S.glue.foot _ hit
      have side : p.2.val.2 = 0 := (R.rightFree p).mp (by
        rw [hp]; exact x.1.property)
      rw [← hp,R.blockChart]
      exact ray _ _ (.inr ⟨p.2.property.2.1,side⟩)
    exact out _ hit

theorem marked (S : Step Z.outgoing C.outgoing b) (h : Straight S.glue.rounding) :
    ∃ T : Step Z.outgoing C.outgoing b, T.endMap = S.endMap ∧ LeftFixed T.glue.rounding ∧
      range T.glue.rounding.chart = range S.glue.rounding.chart ∧
      ∀ x, S.glue.old x ∉ range S.glue.rounding.chart → T.glue.old x = S.glue.old x := by
  obtain ⟨D,ε,he,hs,old,blk,sh,rng,bd⟩ := prepare S.glue
  let V : Step Z.outgoing C.outgoing b :=
    ⟨D,S.endMap,fun x => (S.oldEnd x).trans (congrFun old _).symm,
      fun x => (S.newEnd x).trans (congrFun blk _).symm⟩
  obtain ⟨T,e,m,c,fix⟩ := installMarked V he hs sh (fun w hw => (congrFun bd w).trans (h w hw))
  refine ⟨T,e,m,c.trans rng,?_⟩
  intro x hx
  have hv : V.glue.old x = S.glue.old x := congrFun old x
  exact (fix x (fun hit => hx (by rw [← hv,← rng]; exact hit))).trans hv

end Flat
namespace Slide
open scoped ContDiff
open Lower

/-- The lower ramp will be chosen before the handle is compressed.
The upper ramp can then fit any available extension past height one. -/
theorem ramp (a b : ℝ) (h : a < b) :
    ∃ e : ℝ ≃ₜ ℝ, StrictMono e ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x ≤ a, e x = x) ∧ ∀ x ≥ b, e x = x + 1 := by
  let χ := fun x : ℝ => Real.smoothTransition ((x-a)/(b-a))
  have pos := sub_pos.mpr h
  have sm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have mon : Monotone χ := fun _ _ le => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right le _) pos.le)
  let f := fun x => x + χ x
  have sf : ContDiff ℝ ∞ f := contDiff_id.add sm
  have mf : StrictMono f := fun _ _ lt => add_lt_add_of_lt_of_le lt (mon lt.le)
  have sur : Function.Surjective f := by
    intro y
    have iv := intermediate_value_Icc (show y-1 ≤ y by linarith) sf.continuous.continuousOn
    have lo : χ (y-1) ≤ 1 := Real.smoothTransition.le_one _
    have hi : 0 ≤ χ y := Real.smoothTransition.nonneg _
    obtain ⟨x,_,hx⟩ := iv (show y ∈ Icc (f (y-1)) (f y) from
      ⟨by unfold f; linarith,le_add_of_nonneg_right hi⟩)
    exact ⟨x,hx⟩
  let e := (StrictMono.orderIsoOfRightInverse f mf _ (Function.rightInverse_surjInv sur)).toHomeomorph
  have inv : ContDiff ℝ ∞ e.symm := by
    apply e.contDiff_symm_deriv (f' := fun x => 1 + deriv χ x) _ _ sf
    · intro x
      exact (add_pos_of_pos_of_nonneg zero_lt_one mon.deriv_nonneg).ne'
    · intro x
      exact (hasDerivAt_id' x).add ((sm.differentiable (by simp) x).hasDerivAt)
  refine ⟨e,mf,sf,inv,fun x hx => ?_,fun x hx => ?_⟩
  · exact add_eq_left.mpr (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) pos.le))
  exact congrArg (x + ·) (Real.smoothTransition.one_of_one_le
    ((one_le_div pos).mpr (sub_le_sub_right hx _)))

theorem stretchLower {r : ℝ} (hr : 0 < r) :
    ∃ a : Stretch r, ∀ x ≥ 0, a.f x = x + 1 := by
  obtain ⟨e,m,s,i,l,h⟩ := ramp (-r/2) 0 (by linarith)
  exact ⟨⟨e,s,m,(h 0 le_rfl).trans (zero_add _),l,e.symm,i,e.symm_apply_apply,
    e.apply_symm_apply⟩,h⟩

theorem compactSlide {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (a : Stretch r) (high : ∀ x ≥ 0, a.f x = x + 1) :
    ∃ e : ℝ ≃ₜ ℝ, StrictMono e ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x ≤ 0, e x = a.f x) ∧ (∀ x ≤ -r/2, e x = x) ∧
      (∀ x ≥ 1+δ/2, e x = x) := by
  obtain ⟨u,m,s,i,l,h⟩ := ramp 1 (1+δ/2) (by linarith)
  obtain ⟨g,sg,li,ri⟩ := a.inverse
  let v : ℝ ≃ₜ ℝ := ⟨⟨a.f,g,li,ri⟩,a.smooth.continuous,sg.continuous⟩
  let e := v.trans u.symm
  have low (x : ℝ) (hx : x ≤ 0) : e x = a.f x :=
    u.symm_apply_eq.mpr (l _ ((a.mono.monotone hx).trans a.zero.le)).symm
  refine ⟨e,?_,i.comp a.smooth,sg.comp s,low,?_,?_⟩
  · intro x y hxy
    exact m.lt_iff_lt.mp (by
      change u (u.symm (a.f x)) < u (u.symm (a.f y))
      rw [u.apply_symm_apply,u.apply_symm_apply]
      exact a.mono hxy)
  · intro x hx
    exact (low x (by linarith)).trans (a.fixed x hx)
  intro x hx
  exact u.symm_apply_eq.mpr ((high x (by linarith)).trans (h x hx).symm)

abbrev Window (r δ : ℝ) := Ioo (-r) (1+δ)
abbrev Wide (M : HandleData.Closed d) (r δ : ℝ) := M.X × Window r δ

/-- A two-sided open band through the composite embedding. -/
structure Extended {s : Layer X Z.W M} (p : Signed s) (E : Z.W.X → C.W.X) where
  δ : ℝ
  pos : 0 < δ
  j : Wide M p.r δ → C.W.X
  product : openProduct (pair (charts M.smooth) (ambient Subtype.val)) (charts C.W.smooth) j
  agree : ∀ x t u, t.val = u.val → j (x,t) = E (p.j (x,u))
  extra : ∀ q, 1 < q.2.val → j q ∉ range E
  interior : Disjoint (range C.outgoing.map) (range j)

variable {s : Layer X Z.W M} {p : Signed s} {E : Z.W.X → C.W.X}

theorem moveBand (U : Extended p E) (inj : Function.Injective E)
    (a : Stretch p.r) (high : ∀ x ≥ 0, a.f x = x + 1) :
    ∃ g : C.W.X ≃ₜ C.W.X, openProduct (charts C.W.smooth) (charts C.W.smooth) g ∧
      (∀ y ∉ range U.j, g y = y) ∧
      ∀ x, g (E (s.old x)) = E (p.push a (s.old x)) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := M.closed.1
  obtain ⟨e,m,se,si,low,lo,hi⟩ := compactSlide p.pos U.pos a high
  have window (x : ℝ) : x ∈ Window p.r U.δ ↔ e x ∈ Window p.r U.δ := by
    change -p.r < x ∧ x < 1+U.δ ↔ -p.r < e x ∧ e x < 1+U.δ
    have l : e (-p.r) = -p.r := lo _ (by linarith [p.pos])
    have h : e (1+U.δ) = 1+U.δ := hi _ (by linarith [U.pos])
    exact and_congr (by simpa only [l] using (m.lt_iff_lt (a := -p.r) (b := x)).symm)
      (by simpa only [h] using (m.lt_iff_lt (a := x) (b := 1+U.δ)).symm)
  let w := e.subtype window
  let v := (Homeomorph.refl M.X).prodCongr w
  have sm : openProduct (pair (charts M.smooth) (ambient Subtype.val))
      (pair (charts M.smooth) (ambient Subtype.val)) v := by
    refine ⟨v.isOpenEmbedding,?_⟩
    intro u n D f x _
    constructor
    · rintro ⟨h,t⟩
      exact ⟨h,Surgery.Radial.ambient_comp t isOpen_univ (mem_univ _) se.contDiffOn⟩
    · rintro ⟨h,t⟩
      have b := Surgery.Radial.ambient_comp t isOpen_univ (mem_univ _) si.contDiffOn
      obtain ⟨V,o,hx,G,dG,eq⟩ := b
      exact ⟨h,V,o,hx,G,dG,eq.mono fun y hy => hy.trans (e.symm_apply_apply _)⟩
  let L : Set (Window p.r U.δ) := Subtype.val ⁻¹' Icc (-p.r/2) (1+U.δ/2)
  have cl : IsCompact L := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have sub : Icc (-p.r/2) (1+U.δ/2) ⊆ Window p.r U.δ := by
      rintro x ⟨l,h⟩
      exact ⟨by linarith [p.pos],by linarith [U.pos]⟩
    rw [show Subtype.val '' L = Icc (-p.r/2) (1+U.δ/2) from
      by ext x; exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy,fun h => ⟨⟨x,sub h⟩,h,rfl⟩⟩]
    exact isCompact_Icc
  have st (q : Wide M p.r U.δ) (hq : q ∉ univ ×ˢ L) : v q = q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    rcases le_or_gt q.2.val (-p.r/2) with h|h
    · exact lo _ h
    exact hi _ (le_of_not_gt fun gt => hq ⟨trivial,h.le,gt.le⟩)
  obtain ⟨g,hg,act,away⟩ := extendMotion (chartGerms C.W) U.product v sm
    (isCompact_univ.prod cl) st
  refine ⟨g,hg,away,?_⟩
  intro x
  by_cases h : s.old x ∈ range p.j
  · obtain ⟨q,hq⟩ := h
    have ho : p.j q ∈ range s.old := ⟨x,hq.symm⟩
    let u : Window p.r U.δ := ⟨q.2.val,q.2.property.1,
      q.2.property.2.trans_lt (by linarith [U.pos])⟩
    have eq : (w u).val = (p.move a q).2.val :=
      (low _ ((p.old_iff q).mp ho)).trans (p.formula a q ho).symm
    rw [← hq,p.push_j,← U.agree q.1 u q.2 rfl,act]
    exact U.agree q.1 (w u) (p.move a q).2 eq
  rw [p.outside a h]
  apply away
  rintro ⟨q,hq⟩
  rcases lt_or_ge 1 q.2.val with gt|le
  · exact U.extra q gt ⟨s.old x,hq.symm⟩
  let u : Ioc (-p.r) (1:ℝ) := ⟨q.2.val,q.2.property.1,le⟩
  have eq : E (p.j (q.1,u)) = E (s.old x) := (U.agree q.1 q.2 u rfl).symm.trans hq
  exact h ⟨(q.1,u),inj eq⟩

end Slide
/-- The incoming face is automatically outside the rounding chart, so it
can be added to the compact set during the intermediate modifications. -/
theorem enrich (R : Step Z.outgoing C.outgoing b) {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (R.glue.old '' K) (range R.glue.rounding.chart)) :
    ∃ D : Set Z.W.X, K ⊆ D ∧ range Z.incoming.map ⊆ D ∧ IsCompact D ∧
      Disjoint D (range Z.outgoing.map) ∧
      Disjoint (R.glue.old '' D) (range R.glue.rounding.chart) := by
  let := A.closed.1
  have c := isCompact_range (continuous_iff_continuousAt.mpr fun x =>
    ((faceParam Z.incoming).sm x).1)
  have sep : Disjoint (range Z.incoming.map) (range Z.outgoing.map) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp Z.separate (mem_range_self x) ⟨y,Subtype.ext e⟩
  refine ⟨K ∪ range Z.incoming.map,subset_union_left,subset_union_right,cp.union c,
    disjoint_union_left.mpr ⟨off,sep⟩,?_⟩
  rw [image_union,disjoint_union_left]
  refine ⟨avoid,disjoint_left.mpr ?_⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ hx
  obtain ⟨p,hp⟩ := RelativeTrace.Graph.old_in_chart R.glue.rounding _ hx
  have bd : R.glue.rounding.left p ∈ boundary Z.W.smooth := hp.symm ▸ (Z.incoming.incl x).property
  exact disjoint_left.mp sep (mem_range_self x) (hp ▸ Lower.leftBoundary R p bd)

/-- A marked flat rounding relative to the old chart complement. -/
def Flattening : Prop :=
  ∀ {d k q : ℕ} {A M N : HandleData.Closed.{0} d} {Z : Cobordism A M}
    {C : Cobordism A N} {b : Framing M k q}, 5 ≤ d → 2 ≤ k → 2 ≤ q →
    ∀ R : Step Z.outgoing C.outgoing b,
    R.glue.old ∘ Z.incoming.map = C.incoming.map →
    ∀ D : Set Z.W.X, IsCompact D → Disjoint D (range Z.outgoing.map) →
    Disjoint (R.glue.old '' D) (range R.glue.rounding.chart) →
    ∃ S : Step Z.outgoing C.outgoing b, S.endMap = R.endMap ∧ LeftFixed S.glue.rounding ∧
      EqOn S.glue.old R.glue.old D ∧ Disjoint (S.glue.old '' D) (range S.glue.rounding.chart)

theorem flattenStraight (R : Step Z.outgoing C.outgoing b) (straight : Flat.Straight R.glue.rounding)
    {D : Set Z.W.X} (avoid : Disjoint (R.glue.old '' D) (range R.glue.rounding.chart)) :
    ∃ S : Step Z.outgoing C.outgoing b, S.endMap = R.endMap ∧ LeftFixed S.glue.rounding ∧
      EqOn S.glue.old R.glue.old D ∧ Disjoint (S.glue.old '' D) (range S.glue.rounding.chart) := by
  obtain ⟨S,e,flat,rng,fix⟩ := Flat.marked R straight
  have same : EqOn S.glue.old R.glue.old D := fun x hx =>
    fix x (disjoint_left.mp avoid ⟨x,hx,rfl⟩)
  exact ⟨S,e,flat,same,by rw [same.image_eq,rng]; exact avoid⟩

def Slide.narrow {s : Layer X Z.W M} (p : Signed s) : Signed s := by
  have h : Ioc (-(p.r/2)) (1 : ℝ) ⊆ Ioc (-p.r) 1 :=
    fun x hx => ⟨by linarith [p.pos,hx.1],hx.2⟩
  have e : IsOpenEmbedding (inclusion h) := by
    apply IsOpenEmbedding.inclusion
    convert (isOpen_lt (continuous_const (y := -(p.r/2)))
      (continuous_subtype_val (p := fun x => x ∈ Ioc (-p.r) 1))) using 1
    ext x
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,x.property.2⟩⟩
  let v : Band M (p.r/2) → Band M p.r := Prod.map id (inclusion h)
  exact ⟨p.r/2,half_pos p.pos,p.j ∘ v,
    ⟨p.prod.1.comp (IsOpenEmbedding.id.prodMap e),
      fun _ n D f z _ => p.prod.2 _ n D (v ∘ f) z rfl⟩,
    fun q => p.interior (v q),fun x t => p.agree x t⟩

/-- Only the upper end of the signed band needs extending. Its whole
image lies in the interior, including the upper endpoint. -/
def BandContinuation : Prop :=
  ∀ {d : ℕ} {A M N : HandleData.Closed.{0} d}
    {Z : Cobordism A M} {C : Cobordism A N}
    {X : Body.{0} (d+1)} [CompactSpace X.X] {s : Layer X Z.W M}
    (p : Signed s) (E : Z.W.X → C.W.X),
    IsSmoothEmbedding Z.W.smooth C.W.smooth E →
    (∀ z, E (p.j z) ∉ boundary C.W.smooth) → Nonempty (Slide.Extended (Slide.narrow p) E)

set_option maxHeartbeats 1000000 in
theorem assembleAt (wide : BandContinuation) [CompactSpace X.X] (hk : 2 ≤ k) (hq : 2 ≤ q)
    (R : Step Z.outgoing C.outgoing b)
    (base : R.glue.old ∘ Z.incoming.map = C.incoming.map)
    (flatten : ∀ D : Set Z.W.X, IsCompact D → Disjoint D (range Z.outgoing.map) →
      Disjoint (R.glue.old '' D) (range R.glue.rounding.chart) →
      ∃ S : Step Z.outgoing C.outgoing b, S.endMap = R.endMap ∧ LeftFixed S.glue.rounding ∧
        EqOn S.glue.old R.glue.old D ∧ Disjoint (S.glue.old '' D) (range S.glue.rounding.chart))
    {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (R.glue.old '' K) (range R.glue.rounding.chart))
    (s : Layer X Z.W M) (bot : ∀ x, (s.foot x).val = H.map x)
    (top : ∀ x, s.strip (x,1) = Z.outgoing.map x)
    {B : Set X.X} (cb : IsCompact B) (miss : Disjoint B (range (H.map ∘ b.a))) :
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (T : Step H G b) (t : Layer Y C.W N),
      T.endMap = R.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = G.map x) ∧ (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ K → t.old (T.glue.old u) = R.glue.old (s.old u) := by
  obtain ⟨D,kd,inc,dc,doff,da⟩ := enrich R cp off avoid
  obtain ⟨V,ve,flat,keepV,va⟩ := flatten D dc doff da
  obtain ⟨p₀⟩ := signedExistence s
  let p := Slide.narrow p₀
  obtain ⟨a,high⟩ := Slide.stretchLower p.pos
  have face : (p.push a ∘ s.old) ∘ H.map = Z.outgoing.map := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,← bot,← s.bottom,p.push_bottom,top]
  obtain ⟨S,T,et,loc,old,keep,straight⟩ :=
    compressedRebase hk hq V dc doff va cb miss (p.diffeo a) face
  obtain ⟨t,foot,endT,fix⟩ := relativeLayer C _ (dc.image R.glue.oldEmb.continuous)
    (protectedImage R doff)
  let E := t.old ∘ S.glue.old
  have emb : IsSmoothEmbedding Z.W.smooth C.W.smooth E :=
    TransversePreimage.smoothEmbedding_comp _ _ _ _ _ (oldEmbedding S.glue (straight flat)) t.oldEmb
  have agree : EqOn E R.glue.old D := by
    intro u hu
    exact (congrArg t.old ((keep hu).trans (keepV hu))).trans (fix _ ⟨_,hu,rfl⟩)
  have inside (z) : E (p₀.j z) ∉ boundary C.W.smooth := by
    intro h
    let y : boundary C.W.smooth := ⟨_,h⟩
    have hy : y ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
      C.cover.symm ▸ mem_univ _
    rcases hy with ⟨x,e⟩|⟨x,e⟩
    · have eq : E (Z.incoming.map x) = E (p₀.j z) :=
        (agree (inc (mem_range_self x))).trans ((congrFun base x).trans (congrArg Subtype.val e))
      have bd : p₀.j z ∈ boundary Z.W.smooth := emb.2.1 eq ▸ (Z.incoming.incl x).property
      rcases lt_or_eq_of_le z.2.property.2 with lt|one
      · exact p₀.interior z lt bd
      have j1 : p₀.j z = Z.outgoing.map z.1 := by
        refine Eq.trans (congrArg p₀.j ?_) ((p₀.agree z.1 1).trans (top _))
        exact Prod.ext rfl (Subtype.ext one)
      exact disjoint_left.mp doff (inc (mem_range_self x)) ⟨_,j1.symm.trans (emb.2.1 eq).symm⟩
    · exact one_ne_zero ((t.meet (x,1)).mp ⟨S.glue.old (p₀.j z),
        ((endT x).trans (congrArg Subtype.val e)).symm⟩)
  obtain ⟨U⟩ := wide p₀ E emb inside
  obtain ⟨g,sm,away,move⟩ := Slide.moveBand U emb.2.1 a high
  have dg : IsDiffeomorphism C.W.smooth C.W.smooth g.symm :=
    ⟨DGlue.smoothOfMatches g.symm.continuous (Lower.inverseProduct sm).2,g,
      DGlue.smoothOfMatches g.continuous sm.2,g.apply_symm_apply,g.symm_apply_apply⟩
  refine finishAfterStrip R s T (et.trans ve) loc t foot endT dg
    (fun x => g.symm_apply_eq.mpr (away _ (disjoint_left.mp U.interior (mem_range_self x))).symm) ?_
  intro u hu
  rw [old,← agree (kd hu)]
  exact g.symm_apply_eq.mpr (move u).symm

namespace Continuation
open Surgery.Radial InteriorInverse ModelData
open scoped ContDiff
variable {l : ℝ}
abbrev Slab (M : HandleData.Closed d) (l : ℝ) := M.X × Icc l 1
abbrev time (q : Slab M l) : M.X × ℝ := (q.1,q.2.val)

structure Decoder (i : Slab M l → Y.X) where
  read : Y.X → M.X × ℝ
  good : Set Y.X
  op : IsOpen good
  mem : ∀ z, i z ∈ good
  inv : ∀ z, read (i z) = time z
  test : ∀ {n} {D : Set (ModelData.Euclidean n)} {f : D → Y.X} {z : D}, f z ∈ good →
    charts Y.smooth D f z → Readout.P M D (read ∘ f) z

variable {i : Slab M l → Y.X}

theorem decoder [Nonempty M.X] (hi : IsEmbedding i)
    (hm : ∀ x, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts Y.smooth) i x) : Nonempty (Decoder i) := by
  classical
  let := M.closed.1
  obtain ⟨P⟩ := presentation M
  obtain ⟨j,hj,test⟩ := ambientModel Y
  have lift {n} {D : Set (ModelData.Euclidean n)} {f : D → Slab M l} {x : D}
      (h : ambient (j ∘ i) D f x) :
      pair (charts M.smooth) (ambient Subtype.val) D f x :=
    (hm _ n D f x rfl).mpr ((test _ _ _ _).mpr h)
  have e := hj.comp hi
  obtain ⟨b,sb,ib⟩ := extendPlot _ e.continuous e.injective
    (fun p => P.j p.1) (fun _ _ _ _ h => P.push (lift h).1)
  obtain ⟨t,st,it⟩ := extendPlot _ e.continuous e.injective
    (fun p => p.2.val) (fun _ _ _ _ h => (lift h).2)
  let G := (b ∘ j) ⁻¹' P.W
  have o : IsOpen G := P.ho.preimage (sb.continuous.comp hj.continuous)
  let r := Function.extend (Subtype.val : P.W → _) P.r (fun _ => Classical.arbitrary M.X)
  have ret (z : P.W) : r z.val = P.r z := Subtype.val_injective.extend_apply _ _ _
  have incl (q : Slab M l) : i q ∈ G := by
    change b ((j ∘ i) q) ∈ P.W
    rw [ib]
    exact P.mem _
  refine ⟨⟨fun x => (r (b (j x)),t (j x)),G,o,incl,?_,?_⟩⟩
  · intro q
    refine Prod.ext ?_ (it q)
    change r (b ((j ∘ i) q)) = q.1
    rw [ib]
    exact (ret ⟨_,P.mem _⟩).trans (P.ret _)
  intro n D f z hz hf
  let v : D → P.W := fun x => if h : f x ∈ G then ⟨_,h⟩ else ⟨_,P.mem (Classical.arbitrary M.X)⟩
  have jh := (test _ _ _ _).mp hf
  have eq : (Subtype.val ∘ v) =ᶠ[𝓝 z] b ∘ j ∘ f := by
    filter_upwards [hf.1.eventually (o.eventually_mem hz)] with x hx
    simp only [Function.comp_apply,v,dite_eq_left hx]
  obtain ⟨U,ou,mu,g,sg,eg⟩ := ambient_comp jh isOpen_univ (mem_univ _) sb.contDiffOn
  refine ⟨?_,ambient_comp jh isOpen_univ (mem_univ _) st.contDiffOn⟩
  have h := P.pull (f := v) (x := z) ⟨U,ou,mu,g,sg,eg.trans eq.symm⟩
  exact (DGlue.chartsCongr M.smooth (eq.mono fun x hx =>
    (ret (v x)).symm.trans (congrArg r hx))).mp h

namespace Decoder
variable (R : Decoder i)
open Readout

/-- Coordinate expression of the reader near any point in its domain. -/
theorem expression {y : Y.X} (hy : y ∈ R.good)
    {a : ModelData.ModelChart (d+1) Y.kind Y.X} (ha : a ∈ Y.smooth.smoothStructure.val)
    (hay : y ∈ a.source) {c : ModelData.ModelChart d M.kind M.X}
    (hc : c ∈ M.smooth.smoothStructure.val) (hcy : (R.read y).1 ∈ c.source) :
    ContinuousAt R.read y ∧
    ∃ U : Set (ModelData.Euclidean (d+1)), IsOpen U ∧ ambientChart a y ∈ U ∧
      ∃ F : ModelData.Euclidean (d+1) → ModelData.Euclidean (d+1), ContDiffOn ℝ ∞ F U ∧
        (F ∘ ambientChart a) =ᶠ[𝓝 y] coords (L := M) c ∘ R.read := by
  have hp := CollarComparison.chart_symm_identity_plot (R := Y.smooth) ha (a.map_source hay)
  have eq := a.left_inv hay
  obtain ⟨ct,U,o,m,F,hF,e⟩ := encode hc (f := R.read ∘ a.symm) (z := a y)
    (by rw [Function.comp_apply,eq]; exact hcy) (R.test (eq.symm ▸ hy) hp)
  have inv : (R.read ∘ a.symm) ∘ a =ᶠ[𝓝 y] R.read :=
    (a.open_source.eventually_mem hay).mono fun _ hw => congrArg R.read (a.left_inv hw)
  refine ⟨(ct.comp (a.continuousAt hay)).congr inv,U,o,m,F,hF,?_⟩
  filter_upwards [(a.continuousAt hay).eventually e,inv] with w hw iw
  exact hw.trans (congrArg (coords (L := M) c) iw)

theorem probe (hl : l < 1) {c : ModelData.ModelChart d M.kind M.X}
    (hc : c ∈ M.smooth.smoothStructure.val) (x : Slab M l)
    (hx : x.1 ∈ (ambientChart c).source) :
    ∃ (D : Set (ModelData.Euclidean (d+1))) (z : D) (f : D → Slab M l),
      UniqueDiffOn ℝ D ∧ f z = x ∧
      pair (charts M.smooth) (ambient Subtype.val) D f z ∧
      ∀ᶠ w in 𝓝 z, coords (L := M) c (time (f w)) = w.val := by
  let e := ambientChart c
  let H := pack d
  let D := H.symm ⁻¹' ((univ : Set (ModelData.Euclidean d)) ×ˢ Icc l 1)
  let z : D := ⟨H (e x.1,x.2.val),by simp [D,x.2.property]⟩
  let v : D → ModelData.Euclidean d × ℝ := fun w => H.symm w.val
  let f : D → Slab M l := fun w => (e.symm (v w).1,⟨_,w.property.2⟩)
  have vz : v z = (e x.1,x.2.val) := H.symm_apply_apply _
  have hm : (v z).1 ∈ e.target := by rw [vz]; exact e.map_source hx
  have ct : Continuous (Prod.fst ∘ v) := (H.symm.continuous.comp continuous_subtype_val).fst
  have near := ct.continuousAt.eventually (e.open_target.eventually_mem hm)
  refine ⟨D,z,f,H.symm.uniqueDiffOn_preimage_iff.mpr
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hl)),?_,⟨?_,?_⟩,?_⟩
  · exact Prod.ext ((congrArg (e.symm ∘ Prod.fst) vz).trans (e.left_inv hx))
      (Subtype.ext (congrArg Prod.snd vz))
  · apply (DGlue.testChart M.smooth hc D (Prod.fst ∘ f) z (e.map_target hm).1).mpr
    exact ⟨(e.symm.continuousAt hm).comp (f := Prod.fst ∘ v) ct.continuousAt,univ,isOpen_univ,mem_univ _,
      _,H.symm.contDiff.fst.contDiffOn,near.mono fun _ h => (e.right_inv h).symm⟩
  · exact ⟨univ,isOpen_univ,mem_univ _,_,H.symm.contDiff.snd.contDiffOn,.rfl⟩
  filter_upwards [near] with w hw
  change H (e (e.symm (v w).1),(v w).2) = _
  change (v w).1 ∈ e.target at hw
  rw [e.right_inv hw,Prod.mk.eta]
  exact H.apply_symm_apply _

theorem injectiveDerivative (hl : l < 1)
    (hm : ∀ x, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts Y.smooth) i x) (x : Slab M l)
    {a : ModelData.ModelChart (d+1) Y.kind Y.X} (ha : a ∈ Y.smooth.smoothStructure.val)
    (hay : i x ∈ a.source) {c : ModelData.ModelChart d M.kind M.X}
    (hc : c ∈ M.smooth.smoothStructure.val) (hx : x.1 ∈ (ambientChart c).source)
    {F : ModelData.Euclidean (d+1) → ModelData.Euclidean (d+1)}
    (df : DifferentiableAt ℝ F (ambientChart a (i x)))
    (eq : (F ∘ ambientChart a) =ᶠ[𝓝 (i x)] coords (L := M) c ∘ R.read) :
    Function.Injective (fderiv ℝ F (ambientChart a (i x))) := by
  obtain ⟨D,z,f,uniq,fx,plot,inv⟩ := probe hl hc x hx
  have ip := (hm x _ D f z fx).mp plot
  have ez : (i ∘ f) z = i x := congrArg i fx
  obtain ⟨V,o,m,G,sg,eg⟩ := ip.2 a ha (ez.symm ▸ hay)
  have val : G z.val = ambientChart a (i x) := eg.eq_of_nhds.trans (congrArg (ambientChart a) ez)
  rw [← val] at df ⊢
  refine rightDerivative uniq z ((sg.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)) df ?_
  rw [← ez] at eq
  filter_upwards [eg,ip.1.eventually eq,inv] with w gw ew iw
  exact (congrArg F gw).trans (ew.trans ((congrArg (coords (L := M) c) (R.inv (f w))).trans iw))

def Regular (y : Y.X) : Prop :=
  y ∈ R.good ∧ y ∉ boundary Y.smooth ∧ map R.read (𝓝 y) = 𝓝 (R.read y) ∧
  (∃ V ∈ 𝓝 y, InjOn R.read V) ∧
  ∀ {n} (D : Set (ModelData.Euclidean n)) (f : D → Y.X) (z : D),
    f z = y → ContinuousAt f z → Readout.P M D (R.read ∘ f) z → charts Y.smooth D f z

theorem regularAround (hl : l < 1)
    (hm : ∀ x, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts Y.smooth) i x) (x : Slab M l) (bd : i x ∉ boundary Y.smooth) :
    ∀ᶠ y in 𝓝 (i x), R.Regular y := by
  obtain ⟨a,ha,hay⟩ := Y.smooth.smoothStructure.property.1.1 (i x)
  obtain ⟨c,hc,hcx⟩ := M.smooth.smoothStructure.property.1.1 x.1
  let A := ambientChart a
  let B := coords (L := M) c
  have ma : i x ∈ A.source :=
    ⟨hay,not_not.mp (mt (mem_modelFace_iff_not_mem_interior _).mpr
      (fun m => bd ⟨a,ha,hay,m⟩))⟩
  have mc : x.1 ∈ (ambientChart c).source :=
    ⟨hcx,not_not.mp (mt (mem_modelFace_iff_not_mem_interior _).mpr
      (fun m => M.closed.2.subset (show x.1 ∈ boundary M.smooth from ⟨c,hc,hcx,m⟩)))⟩
  have mb : R.read (i x) ∈ B.source := by
    rw [R.inv]; exact ⟨⟨mc,mem_univ _⟩,mem_univ _⟩
  obtain ⟨ct,U,o,m,F,sF,ef⟩ := R.expression (R.mem x) ha hay hc mb.1.1.1
  obtain ⟨e,me,fe,inv⟩ := smoothInverse o sF m (R.injectiveDerivative hl hm x ha hay hc mc
    ((sF.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)) ef)
  let T := (A.trans e).trans B.symm
  have near : ∀ᶠ y in 𝓝 (i x), y ∈ R.good ∧ y ∈ T.source ∧ R.read y ∈ B.source ∧
      e (A y) = B (R.read y) := by
    filter_upwards [R.op.eventually_mem (R.mem x),A.open_source.eventually_mem ma,
      (A.continuousAt ma).eventually (e.open_source.eventually_mem me),
      ct.eventually (B.open_source.eventually_mem mb),ef] with y hy hyA hyE hyB eq
    have h : e (A y) = B (R.read y) := by rw [fe]; exact eq
    exact ⟨hy,⟨⟨hyA,hyE⟩,show e (A y) ∈ B.target by rw [h]; exact B.map_source hyB⟩,hyB,h⟩
  filter_upwards [eventually_eventually_nhds.mpr near] with y hy
  obtain ⟨good,src,base,act⟩ := hy.self_of_nhds
  have same : T =ᶠ[𝓝 y] R.read := hy.mono fun w hw =>
    (congrArg B.symm hw.2.2.2).trans (B.left_inv hw.2.2.1)
  refine ⟨good,?_,(map_congr same.symm).trans ((T.map_nhds_eq src).trans
    (congrArg nhds same.eq_of_nhds)),⟨_,hy,?_⟩,?_⟩
  · intro hb
    exact (mem_modelFace_iff_not_mem_interior _).mp
      ((intrinsicBoundary_iff_chart Y.smooth a ha y src.1.1.1).mp hb) src.1.1.2
  · intro u hu v hv eq
    apply T.injOn hu.2.1 hv.2.1
    exact congrArg B.symm (hu.2.2.2.trans ((congrArg B eq).trans hv.2.2.2.symm))
  intro n D f z hz cf hp
  obtain ⟨_,plot⟩ := encode hc (show ((R.read ∘ f) z).1 ∈ c.source by
    rw [Function.comp_apply,hz]; exact base.1.1.1) hp
  have target : B ((R.read ∘ f) z) ∈ e.target := by
    rw [Function.comp_apply,hz,← act]
    exact e.map_source src.1.2
  obtain ⟨V,ov,mv,G,sG,eg⟩ := ambient_comp plot e.open_target target inv
  apply (DGlue.testChart Y.smooth ha D f z (hz.symm ▸ src.1.1.1)).mpr
  refine ⟨cf,V,ov,mv,G,sG,eg.trans ?_⟩
  rw [← hz] at hy
  filter_upwards [cf.eventually hy] with w hw
  exact (congrArg e.symm hw.2.2.2.symm).trans (e.left_inv hw.2.1.1.2)

theorem regularSet (hl : l < 1) (hi : IsEmbedding i)
    (hm : ∀ x, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts Y.smooth) i x) (bd : ∀ x, i x ∉ boundary Y.smooth) :
    ∃ V : Set Y.X, IsOpen V ∧ range i ⊆ V ∧ InjOn R.read V ∧ ∀ y ∈ V, R.Regular y := by
  let := M.closed.1
  let := Y.smooth.topologicalManifold.hausdorff
  have near (y) (hy : y ∈ range i) : ∀ᶠ z in 𝓝 y, R.Regular z := by
    obtain ⟨x,rfl⟩ := hy
    exact R.regularAround hl hm x (bd x)
  have inj : InjOn R.read (range i) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    rw [R.inv,R.inv] at eq
    have e1 : x.1 = y.1 := congrArg (fun z : M.X × ℝ => z.1) eq
    have e2 : x.2.val = y.2.val := congrArg Prod.snd eq
    exact congrArg i (Prod.ext e1 (Subtype.ext e2))
  let := M.smooth.topologicalManifold.hausdorff
  obtain ⟨W,o,sub,iw⟩ := inj.exists_isOpen_superset (isCompact_range hi.continuous)
    (fun y hy => (near y hy).self_of_nhds.2.2.1.le)
    (fun y hy => (near y hy).self_of_nhds.2.2.2.1)
  refine ⟨W ∩ interior {y | R.Regular y},o.inter isOpen_interior,
    subset_inter sub (fun y hy => mem_interior_iff_mem_nhds.mpr (near y hy)),
    iw.mono inter_subset_left,fun y hy => interior_subset (s := {w | R.Regular w}) hy.2⟩

variable {V : Set Y.X}
theorem readOpen (o : IsOpen V) (h : ∀ y ∈ V, R.Regular y) : IsOpen (R.read '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [← (h y hy).2.2.1]
  exact mem_map.mpr (mem_of_superset (o.mem_nhds hy) (subset_preimage_image _ _))

theorem widen (o : IsOpen V) (sub : range i ⊆ V) (reg : ∀ y ∈ V, R.Regular y)
    (B : Set Y.X) (near : ∀ x, ∀ᶠ y in 𝓝 (i x), x.2.val = 1 → y ∈ B → y ∈ range i)
    (hl : l < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : M.X × Ioo l (1+δ),
      ∃ y ∈ V, R.read y = (z.1,z.2.val) ∧ (1 < z.2.val → y ∉ B) := by
  let := M.closed.1
  let W := V ∩ interior (Bᶜ ∪ range i)
  have ow := R.readOpen (o.inter (isOpen_interior (s := Bᶜ ∪ range i)))
    (fun y hy => reg y hy.1)
  have incl : (univ : Set M.X) ×ˢ ({1} : Set ℝ) ⊆ R.read '' W := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 1 at ht
    subst t
    let p : Slab M l := (x,⟨1,hl.le,le_rfl⟩)
    refine ⟨i p,⟨sub (mem_range_self _),mem_interior_iff_mem_nhds.mpr ?_⟩,R.inv p⟩
    filter_upwards [near p] with y hy
    exact or_iff_not_imp_left.mpr (fun h => hy rfl (not_not.mp h))
  obtain ⟨A,T,_,ot,aa,tt,at'⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ow incl
  obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp (ot.mem_nhds (tt (mem_singleton 1)))
  refine ⟨δ,hd,fun z => ?_⟩
  by_cases upper : 1 < z.2.val
  · have m : z.2.val ∈ T := by
      apply ball
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr upper)]
      linarith [z.2.property.2]
    obtain ⟨y,hy,e⟩ := at' (a := (z.1,z.2.val)) ⟨aa (mem_univ _),m⟩
    refine ⟨y,hy.1,e,fun _ hb => ?_⟩
    obtain ⟨x,rfl⟩ := (show y ∈ Bᶜ ∪ range i from interior_subset hy.2).resolve_left
      (fun h => h hb)
    have et : x.2.val = z.2.val := congrArg Prod.snd ((R.inv x).symm.trans e)
    exact upper.not_ge (et ▸ x.2.property.2)
  let p : Slab M l := (z.1,⟨z.2.val,z.2.property.1.le,le_of_not_gt upper⟩)
  exact ⟨i p,sub (mem_range_self p),R.inv p,fun h => (upper h).elim⟩

theorem inverseProduct {δ : ℝ} (o : IsOpen V) (inj : InjOn R.read V)
    (reg : ∀ y ∈ V, R.Regular y) (j : M.X × Ioo l (1+δ) → Y.X)
    (mem : ∀ p, j p ∈ V) (eq : ∀ p, R.read (j p) = (p.1,p.2.val)) :
    openProduct (pair (charts M.smooth) (ambient Subtype.val)) (charts Y.smooth) j := by
  let v : M.X × Ioo l (1+δ) → M.X × ℝ := Prod.map id Subtype.val
  have emb : IsOpenEmbedding v :=
    IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  have maps (z) : map j (𝓝 z) = 𝓝 (j z) := by
    let := show Nonempty V from ⟨⟨_,mem z⟩⟩
    let g := Subtype.val ∘ Function.invFun (fun y : V => R.read y.val)
    have gi : ∀ y ∈ V, g (R.read y) = y := by
      intro y hy
      have ii : Function.Injective (fun y : V => R.read y.val) := fun x y e =>
        Subtype.ext (inj x.property y.property e)
      exact congrArg Subtype.val (Function.leftInverse_invFun ii ⟨y,hy⟩)
    have inv : g ∘ R.read =ᶠ[𝓝 (j z)] id := (o.eventually_mem (mem z)).mono gi
    have gv : g ∘ v = j := funext fun p =>
      (congrArg g (eq p).symm).trans (gi _ (mem p))
    calc
      _ = map g (map v (𝓝 z)) := by rw [map_map,gv]
      _ = map g (map R.read (𝓝 (j z))) := by
        rw [emb.map_nhds_eq,(reg _ (mem z)).2.2.1,eq]; rfl
      _ = _ := by rw [map_map,map_congr inv,map_id]
  have ej : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun z => (maps z).le)
    (fun p q e => emb.injective ((eq p).symm.trans ((congrArg R.read e).trans (eq q))))
    (isOpenMap_iff_nhds_le.mpr fun z => (maps z).ge)
  refine ⟨ej,?_⟩
  intro p n D f z _
  have e : R.read ∘ j ∘ f = v ∘ f := funext fun _ => eq _
  have r := reg _ (mem (f z))
  constructor
  · intro h
    have cf : ContinuousAt f z :=
      h.1.1.prodMk (IsInducing.subtypeVal.continuousAt_iff.mpr
        (CollarComparison.scalar_cont (f := Subtype.val ∘ Prod.snd ∘ f) h.2))
    apply r.2.2.2.2 D _ z rfl (ej.continuous.continuousAt.comp cf)
    rw [e]
    exact h
  intro h
  have test := R.test r.1 (f := j ∘ f) (z := z) h
  rw [e] at test
  exact test

end Decoder
theorem bandContinuation : BandContinuation := by
  intro d A M N Z C X _ s p E emb inside
  cases isEmpty_or_nonempty M.X with
  | inl h =>
    let j : Slide.Wide M (Slide.narrow p).r 1 → C.W.X := isEmptyElim
    exact ⟨⟨1,zero_lt_one,j,⟨IsOpenEmbedding.of_isEmpty j,fun q => isEmptyElim q⟩,
      fun x => isEmptyElim x,fun q => isEmptyElim q,
      disjoint_left.mpr (by rintro _ _ ⟨q,_⟩; exact isEmptyElim q)⟩⟩
  | inr h =>
    let l := -(p.r/2)
    have hl : l < 1 := by dsimp [l]; linarith [p.pos]
    have incl : Icc l 1 ⊆ Ioc (-p.r) 1 := by
      intro x hx
      exact ⟨lt_of_lt_of_le (by dsimp [l]; linarith [p.pos]) hx.1,hx.2⟩
    let v : Slab M l → Band M p.r := Prod.map id (inclusion incl)
    let i : Slab M l → C.W.X := E ∘ p.j ∘ v
    obtain ⟨ee,em⟩ := embeddingPlots (A := Z.W) (B := C.W) emb
    have hi : IsEmbedding i := ee.comp (p.prod.1.isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion incl)))
    have hm : ∀ x, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
        (charts C.W.smooth) i x := fun _ n D f z _ =>
      (p.prod.2 _ n D (v ∘ f) z rfl).trans (em _ n D (p.j ∘ v ∘ f) z rfl)
    obtain ⟨R⟩ := decoder hi hm
    obtain ⟨V,o,sub,inj,reg⟩ := R.regularSet hl hi hm (fun x => inside (v x))
    let U := {q : Band M p.r | l < q.2.val}
    have ou : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    obtain ⟨W,ow,inter⟩ := ee.isInducing.image_eq_isOpen_inter_range (p.prod.1.isOpenMap U ou)
    have near (x : Slab M l) : ∀ᶠ y in 𝓝 (i x), x.2.val = 1 → y ∈ range E → y ∈ range i := by
      by_cases hx : x.2.val = 1
      · have w : i x ∈ W ∩ range E := by
          rw [← inter]
          exact ⟨_,⟨v x,show l < x.2.val by rwa [hx],rfl⟩,rfl⟩
        filter_upwards [ow.eventually_mem w.1] with y hy _ he
        have e : y ∈ E '' (p.j '' U) := by rw [inter]; exact ⟨hy,he⟩
        obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩ := e
        exact ⟨(q.1,⟨q.2.val,(show l < q.2.val from hq).le,q.2.property.2⟩),rfl⟩
      exact Eventually.of_forall fun _ eq => (hx eq).elim
    obtain ⟨δ,hd,wide⟩ := R.widen o sub reg (range E) near hl
    choose j mem eq extra using wide
    refine ⟨⟨δ,hd,j,R.inverseProduct o inj reg j mem eq,?_,extra,?_⟩⟩
    · intro x t u hu
      let q : Slab M l := (x,⟨u.val,u.property.1.le,u.property.2⟩)
      apply inj (mem (x,t)) (sub (mem_range_self q))
      rw [eq,R.inv]
      exact Prod.ext rfl hu
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨z,e⟩
    exact (reg _ (mem z)).2.1 (e.symm ▸ (C.outgoing.incl x).property)

end Continuation

theorem ofFlattening (h : Flattening) : PairedStripInterchangeSpec.statement := by
  intro d k q A M N Z C b hd hk hq R base K cp off avoid X _ H s bot top _ B cb miss
  exact assembleAt Continuation.bandContinuation hk hq R base (h hd hk hq R base)
    cp off avoid s bot top cb miss

theorem interchangeStraight [CompactSpace X.X] (hk : 2 ≤ k) (hq : 2 ≤ q)
    (R : Step Z.outgoing C.outgoing b)
    (base : R.glue.old ∘ Z.incoming.map = C.incoming.map)
    (straight : Flat.Straight R.glue.rounding)
    {K : Set Z.W.X}
    (cp : IsCompact K) (off : Disjoint K (range Z.outgoing.map))
    (avoid : Disjoint (R.glue.old '' K) (range R.glue.rounding.chart))
    (s : Layer X Z.W M) (bot : ∀ x, (s.foot x).val = H.map x)
    (top : ∀ x, s.strip (x,1) = Z.outgoing.map x)
    {B : Set X.X} (cb : IsCompact B) (miss : Disjoint B (range (H.map ∘ b.a))) :
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (T : Step H G b) (t : Layer Y C.W N),
      T.endMap = R.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = G.map x) ∧ (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ K → t.old (T.glue.old u) = R.glue.old (s.old u) := by
  exact assembleAt Continuation.bandContinuation hk hq R base
    (fun _ _ _ h => flattenStraight R straight h) cp off avoid s bot top cb miss


end IndexGeometry.TOP08.PairedStripInterchange
end
noncomputable section
namespace IndexGeometry.TOP08.PairedStripInterchange
open JointTopology HandleData SurgeryData ReorderData Set SmoothManifolds
open Filter Topology RelativeTrace.Graph RelativeTrace.Graph.Scalar Surgery.Radial
open scoped ContDiff
variable {d k q : ℕ} {A M N : HandleData.Closed.{0} d}
  {Z : Cobordism A M} {C : Cobordism A N} {b : Framing M k q}
namespace Flat
open private slice_plot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction
open private leftIff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace

/-- Read the exposed old ray through the kept face of the marked replacement. -/
theorem positivePlots (S : Step Z.outgoing C.outgoing b) (z : Rim k q)
    {n} {D : Set (ModelData.Euclidean n)} (w : D → ℝ) (x : D)
    (hw : ∀ y, |w y| < S.glue.rounding.radius) (pos : ∀ y, 0 ≤ w y) :
    ambient id D w x ↔ ambient id D (boundaryOrder S.glue.rounding ∘ w) x := by
  let R := S.glue.rounding
  let p := fun y => sharp R (w y) (hw y)
  have eq (y) : (p y).val = (0,-w y) := by
    simp only [p,sharp,slice,abs_of_nonneg (pos y)]
    ext <;> ring
  let l := fun y => (z,show leftHalf R.radius from
    ⟨(p y).val,(p y).property.1,by rw [eq]⟩)
  have kept (y) : R.left (l y) ∈ range (fun a : SurgeryData.complement b => Z.outgoing.map a.val) :=
    (leftIff S _).mpr (by change (p y).val.1 = 0 ∧ (p y).val.2 ≤ 0
                          rw [eq]; exact ⟨rfl,neg_nonpos.mpr (pos y)⟩)
  choose a ha using kept
  let g := fun y => (z,R.change (p y))
  have e : Z.outgoing.map ∘ Subtype.val ∘ a = R.left ∘ l := funext ha
  have j : C.outgoing.map ∘ S.endMap.keep ∘ a = R.chart ∘ g := funext fun y =>
    (S.oldEnd _).trans ((congrArg S.glue.old (ha y)).trans (R.oldChart (l y)))
  have u := Lower.facePlots Z.outgoing _ n D (Subtype.val ∘ a) x rfl
  have v := Lower.facePlots C.outgoing _ n D (S.endMap.keep ∘ a) x rfl
  rw [e] at u
  rw [j] at v
  refine (slice_plot z w x (fun t => -t) contDiff_id.neg (Prod.snd ∘ l) (fun y => ?_)).trans
    ((R.leftProduct.2 _ n D l x rfl).trans (u.symm.trans
    ((S.endMap.keepSmooth _ n D a x rfl).trans (v.trans
    ((R.product.2 _ n D g x rfl).symm.trans (slice_plot z _ x R.graph R.smooth
      (fun y => R.change (p y)) (fun y => ?_)).symm)))))
  · change (p y).val = _
    simp only [p,sharp,abs_of_nonneg (pos y)]
  · simp only [Function.comp_apply,boundaryOrder_apply]
    exact boundary_image R _ (hw y)

theorem smoothPiece (S : Step Z.outgoing C.outgoing b) (z : Rim k q)
    {r : ℝ} (hr : 0 < r) (lt : r < S.glue.rounding.radius) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ EqOn f (boundaryOrder S.glue.rounding) (Icc 0 r) ∧
      ∀ x ∈ Icc 0 r, 0 < deriv f x := by
  let I := Icc 0 r
  let B := boundaryOrder S.glue.rounding
  let := isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0:ℝ)) (b := r))
  have plots {n} {D : Set (ModelData.Euclidean n)} (p : D → I) (x : D) :
      ambient Subtype.val D p x ↔ ambient (B ∘ Subtype.val) D p x :=
    positivePlots S z (Subtype.val ∘ p) x (fun y => by
      rw [Function.comp_apply,abs_of_nonneg (p y).property.1]
      exact (p y).property.2.trans_lt lt) (fun y => (p y).property.1)
  obtain ⟨f,hf,ef⟩ := extendPlot (Subtype.val : I → ℝ) continuous_subtype_val
    Subtype.val_injective (B ∘ Subtype.val) (fun _ _ p x => (plots p x).mp)
  obtain ⟨g,hg,eg⟩ := extendPlot (B ∘ (Subtype.val : I → ℝ))
    (B.continuous.comp continuous_subtype_val) (B.injective.comp Subtype.val_injective)
    Subtype.val (fun _ _ p x => (plots p x).mpr)
  have eq : EqOn f B I := fun x hx => ef ⟨x,hx⟩
  have inv : EqOn (g ∘ f) id I := fun x hx =>
    (congrArg g (eq hx)).trans (eg ⟨x,hx⟩)
  refine ⟨f,hf,eq,fun x hx => ?_⟩
  have u := uniqueDiffOn_Icc hr x hx
  have df := hf.differentiable (by simp) x
  have dg := hg.differentiable (by simp) (f x)
  have e := (dg.hasDerivAt.comp x df.hasDerivAt).hasDerivWithinAt.derivWithin u
  rw [derivWithin_congr inv (inv hx),derivWithin_id _ _ u] at e
  have nonneg : 0 ≤ derivWithin B I x := (B.monotone.monotoneOn I).derivWithin_nonneg
  rw [← derivWithin_congr eq (eq hx),df.derivWithin u] at nonneg
  exact lt_of_le_of_ne nonneg (by intro h; rw [← h,mul_zero] at e; exact one_ne_zero e)

theorem splice {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (order : ∀ x ∈ Icc a b, f x ≤ g x) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x ≤ a, F x = f x) ∧ (∀ x ≥ b, F x = g x) ∧ (∀ x, f x = g x → F x = f x) ∧
      ∀ x, (x ≤ b → 0 < deriv f x) → (a ≤ x → 0 < deriv g x) → 0 < deriv F x := by
  let χ := fun x => Real.smoothTransition ((x-a)/(b-a))
  have pos := sub_pos.mpr hab
  have sm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have mon : Monotone χ := fun _ _ le => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right le _) pos.le)
  let F := fun x => f x + χ x * (g x - f x)
  have left (x) (h : x ≤ a) : F x = f x := by
    have z : χ x = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pos.le)
    simp [F,z]
  have right (x) (h : b ≤ x) : F x = g x := by
    have e : χ x = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div pos).mpr (by linarith))
    simp [F,e]
  refine ⟨F,hf.add (sm.mul (hg.sub hf)),left,right,(by intro x e; simp [F,e]),fun x df dg => ?_⟩
  rcases lt_or_ge x a with h|h
  · have e : F =ᶠ[𝓝 x] f := (gt_mem_nhds h).mono fun y hy => left y (le_of_lt hy)
    rw [e.deriv_eq]; exact df (h.trans hab).le
  rcases lt_or_ge b x with k|k
  · have e : F =ᶠ[𝓝 x] g := (lt_mem_nhds k).mono fun y hy => right y (le_of_lt hy)
    rw [e.deriv_eq]; exact dg h
  have hd := (hf.differentiable (by simp) x).hasDerivAt
  have d := hd.add (((sm.differentiable (by simp) x).hasDerivAt).mul
    (((hg.differentiable (by simp) x).hasDerivAt).sub hd))
  have ne := mul_nonneg (show 0 ≤ deriv χ x from mon.deriv_nonneg)
    (sub_nonneg.mpr (order x ⟨h,k⟩))
  have lo : 0 ≤ χ x := Real.smoothTransition.nonneg _
  have hi : χ x ≤ 1 := Real.smoothTransition.le_one _
  change 0 < deriv (f + χ * (g - f)) x
  rw [d.deriv,Pi.sub_apply]
  rcases lo.eq_or_lt with z|z
  · rw [← z]; nlinarith [df k]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (df k).le,mul_pos z (dg h)]

/-- Choose a lower comparison map at zero. Ordered interpolation then retains
positive derivative throughout the join to the given smooth piece. -/
theorem positiveChange (S : Step Z.outgoing C.outgoing b) (z : Rim k q) :
    let R := S.glue.rounding
    ∃ g : Change R.support, ∀ x : ℝ, 0 ≤ x → g.f x = boundaryCoord R x := by
  let R := S.glue.rounding
  let B := boundaryOrder R
  have outside (x) (h : R.support ≤ |x|) : B x = x :=
    (boundaryOrder_apply _ _).trans (boundary_fixed R x h)
  obtain ⟨r,sr,lt⟩ := exists_between R.small
  obtain ⟨f,hf,eq,df⟩ := smoothPiece S z (R.pos.trans sr) lt
  have low := B.strictMono (neg_neg_of_pos R.pos)
  change B (-R.support) < B 0 at low
  rw [outside _ (by rw [abs_neg]; exact le_abs_self _)] at low
  have hi := B.strictMono R.pos
  rw [outside _ (le_abs_self _)] at hi
  obtain ⟨c,hc,cb⟩ := exists_between low
  obtain ⟨g,eg⟩ := move_zero c (abs_lt.mpr ⟨hc,cb.trans hi⟩)
  have m : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,(R.pos.trans sr).le⟩
  have gap : g.f 0 < f 0 := by rw [eg,eq m]; exact cb
  obtain ⟨δ,hd,nb⟩ := Metric.eventually_nhds_iff.mp
    ((g.smooth.continuous.continuousAt.eventually_lt hf.continuous.continuousAt gap).and
    (continuousAt_const.eventually_lt (hf.continuous_deriv (by simp)).continuousAt (df 0 m)))
  obtain ⟨a,ha,an⟩ := exists_between (max_lt (neg_neg_of_pos hd) (neg_neg_of_pos R.pos))
  have near (x) (hx : x ∈ Icc a 0) : g.f x < f x ∧ 0 < deriv f x := by
    apply nb
    rw [Real.dist_eq,sub_zero,abs_of_nonpos hx.2]
    linarith [(max_lt_iff.mp ha).1,hx.1]
  obtain ⟨F,sF,left,right,_,dF⟩ := splice an g.smooth hf (fun x hx => (near x hx).1.le)
  have tail (x) (h : x ∈ Icc R.support r) : F x = x := by
    have p := R.pos.le.trans h.1
    rw [right x p,eq ⟨p,h.2⟩]
    exact outside _ (h.1.trans (le_abs_self _))
  obtain ⟨G,sG,lft,rgt,same,dG⟩ := splice sr sF contDiff_id (fun x hx => (tail x hx).le)
  have mid (x) (hx : R.support ≤ x) : G x = x := by
    rcases le_total x r with h|h
    · -- use exact equality throughout the interpolation interval
      exact (same x (tail x ⟨hx,h⟩)).trans (tail x ⟨hx,h⟩)
    exact rgt _ h
  have out (x) (hx : R.support ≤ |x|) : G x = x := by
    rcases le_abs.mp hx with h|h
    · exact mid x h
    rw [lft x (by linarith [R.pos]),left x (by linarith [(max_lt_iff.mp ha).2]),g.outside _ hx]
  refine ⟨⟨G,sG,?_,out⟩,?_⟩
  · intro x
    apply dG
    · intro h
      apply dF _ (fun _ => g.pos _)
      intro u
      rcases le_total x 0 with t|t
      · exact (near x ⟨u,t⟩).2
      exact df x ⟨t,h⟩
    intro _
    simp
  intro x hx
  change G x = _
  rcases le_total x R.support with h|h
  · rw [lft x h,right x hx,eq ⟨hx,h.trans sr.le⟩,boundaryOrder_apply]
  rw [mid x h,boundary_fixed _ _ (h.trans (le_abs_self _))]

set_option maxHeartbeats 350000 in
/-- Extend the scalar diffeomorphism in a thin product neighborhood. -/
theorem shear {s δ : ℝ} (g : Change s) (hd : 0 < δ) :
    ∃ E : Plane ≃ₜ Plane, ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
      (∀ p, (E p).1 = p.1) ∧ (∀ w, E (0,w) = (0,g.f w)) ∧
      ∀ p, δ ≤ |p.1| ∨ s ≤ |p.2| → E p = p := by
  suffices aux : ∀ F : ℝ → ℝ ≃o ℝ, Continuous (fun p : Plane => F p.1 p.2) →
      (∀ x y, mix id g.f x y = F x y) →
      ∃ E : Plane ≃ₜ Plane, ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
        (∀ p, (E p).1 = p.1) ∧ (∀ w, E (0,w) = (0,g.f w)) ∧
        ∀ p, δ ≤ |p.1| ∨ s ≤ |p.2| → E p = p from
    aux _ (interp_cont (Base.identity s) g) (fun _ _ => rfl)
  intro F cf defF
  let t := fun x : ℝ => 1 - x^2 / δ^2
  have st : ContDiff ℝ ∞ t := contDiff_const.sub ((contDiff_id.pow 2).div_const _)
  let T := fun p : Plane => (t p.1,p.2)
  have sT : ContDiff ℝ ∞ T := (st.comp contDiff_fst).prodMk contDiff_snd
  have c : Continuous (fun p : Plane => (F p.1).symm p.2) :=
    inv_cont F cf
  let E : Plane ≃ₜ Plane := {
    toFun := fun p => (p.1,F (t p.1) p.2)
    invFun := fun p => (p.1,(F (t p.1)).symm p.2)
    left_inv := fun p => Prod.ext rfl ((F (t p.1)).symm_apply_apply p.2)
    right_inv := fun p => Prod.ext rfl ((F (t p.1)).apply_symm_apply p.2)
    continuous_toFun := continuous_fst.prodMk (cf.comp sT.continuous)
    continuous_invFun := continuous_fst.prodMk (c.comp sT.continuous) }
  have form (p : Plane) : E p = (p.1,mix id g.f (t p.1) p.2) := Prod.ext rfl (defF _ _).symm
  refine ⟨E,?_,?_,fun _ => rfl,?_,?_⟩
  · have h : ContDiff ℝ ∞ (fun p : Plane => mix id g.f p.1 p.2) := by
      have hg := g.smooth
      unfold mix
      fun_prop
    rw [show (E : Plane → Plane) = _ from funext form]
    exact contDiff_fst.prodMk (h.comp sT)
  · suffices H : ContDiff ℝ ∞ (fun p : Plane => (F p.1).symm p.2) from
      contDiff_fst.prodMk (H.comp sT)
    apply contDiff_iff_contDiffAt.mpr
    intro p
    let v := fun q : Plane => (q.1,(F q.1).symm q.2)
    obtain ⟨j,m,e,si⟩ := mix_inverse g (f := id) (t := p.1) (x := (v p).2)
      contDiff_id (by simp)
    have inv (q) : j (v q) = q := by
      rw [e]
      simp only [v,defF,OrderIso.apply_symm_apply]
    have mem : p ∈ j.target := inv p ▸ j.map_source (show v p ∈ j.source from m)
    apply (si.contDiffAt (j.open_target.mem_nhds mem)).snd.congr_of_eventuallyEq
    have cv : Continuous v := continuous_fst.prodMk c
    filter_upwards [cv.continuousAt.eventually (j.open_source.eventually_mem
      (show v p ∈ j.source from m))] with q hq
    exact congrArg Prod.snd ((j.left_inv hq).symm.trans (congrArg j.symm (inv q)))
  · intro w
    rw [form]
    simp [mix,t]
  intro p hp
  rw [form]
  rcases hp with h|h
  · have z : t p.1 ≤ 0 := sub_nonpos.mpr ((one_le_div (by positivity : 0 < δ^2)).mpr
      (by nlinarith [sq_abs p.1]))
    simp [mix,Real.smoothTransition.zero_of_nonpos z]
  simp only [mix,g.outside _ h,id_eq]
  exact Prod.ext rfl (by dsimp; ring)

variable {X Y : Body.{0} (d+1)} {a : Wall k q → X.X} {P : Pushout X Y a}

set_option maxHeartbeats 600000 in
theorem reparametrize (R : Rounding P) (g : Change R.support) :
    ∃ b : ℝ, R.support < b ∧ b < R.radius ∧
    ∃ F : Plane ≃ₜ Plane, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ p, p ∉ square b → F p = p) ∧ (∀ p, p ∈ R.domain ↔ F p ∈ R.domain) ∧
      ∀ w, F (slice (g.f w) (R.graph (g.f w))) = slice w (R.graph w) := by
  obtain ⟨r,_,lt,bound,tail,_⟩ := graphBounds R
  let m := max R.support r
  have sm : R.support ≤ m := le_max_left _ _
  have rm : r ≤ m := le_max_right _ _
  obtain ⟨b,mb,br⟩ := exists_between (show m < R.radius from max_lt R.small lt)
  have estimate (w) (hw : |w| < R.support) : |R.graph w| + |w| ≤ 2*m := by
    rcases le_total |w| r with h|h
    · linarith [bound w h]
    rw [tail w h (hw.trans R.small),abs_neg,abs_abs]
    linarith
  obtain ⟨E,se,si,fst,act,fix⟩ := shear g (sub_pos.mpr mb)
  let H : Plane ≃ₜ Plane := {
    toFun := fun p => (p.2 - R.graph p.1,p.1)
    invFun := fun p => (p.2,p.1 + R.graph p.2)
    left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
    right_inv := fun p => Prod.ext (add_sub_cancel_right _ _) rfl
    continuous_toFun := (continuous_snd.sub (R.smooth.continuous.comp continuous_fst)).prodMk continuous_fst
    continuous_invFun := continuous_snd.prodMk (continuous_fst.add (R.smooth.continuous.comp continuous_snd)) }
  let Q := sumDiff.trans H
  have dQ : ContDiff ℝ ∞ Q :=
    ((contDiff_snd.sub (R.smooth.comp contDiff_fst)).prodMk contDiff_fst).comp
      ((contDiff_fst.sub contDiff_snd).prodMk (contDiff_fst.add contDiff_snd))
  have iQ : ContDiff ℝ ∞ Q.symm := by
    have ds : ContDiff ℝ ∞ sumDiff.symm :=
      ((contDiff_snd.add contDiff_fst).div_const 2).prodMk
       ((contDiff_snd.sub contDiff_fst).div_const 2)
    exact ds.comp (contDiff_snd.prodMk (contDiff_fst.add (R.smooth.comp contDiff_snd)))
  let F := Q.trans (E.symm.trans Q.symm)
  have eq (p) : Q (F p) = E.symm (Q p) := Q.apply_symm_apply _
  have off (p) (hp : p ∉ square b) : F p = p := by
    apply Q.injective
    rw [eq]
    apply E.symm_apply_eq.mpr
    symm
    apply fix
    by_contra! bad
    have recov : slice (Q p).2 ((Q p).1 + R.graph (Q p).2) = p := Q.symm_apply_apply p
    apply hp
    exact recov ▸ (show slice (Q p).2 ((Q p).1 + R.graph (Q p).2) ∈ square b from
      (squareIff _ _ _).mpr (by linarith [estimate _ bad.2, abs_add_le (Q p).1 (R.graph (Q p).2),bad.1]))
  refine ⟨b,sm.trans_lt mb,br,F,iQ.comp (si.comp dQ),iQ.comp (se.comp dQ),off,?_,?_⟩
  · intro p
    have stay (x) (h : x ∉ square R.radius) : F x = x :=
      off x (fun u => h ⟨u.1.trans br,u.2.trans br⟩)
    have sq : p ∈ square R.radius ↔ F p ∈ square R.radius := by
      constructor
      · intro h
        by_contra hn
        exact hn ((F.injective (stay _ hn)).symm ▸ h)
      intro h
      by_contra hn
      exact hn (stay _ hn ▸ h)
    have level : (Q (F p)).1 = (Q p).1 := by
      rw [eq,← fst (E.symm (Q p)),E.apply_symm_apply]
    have test (x) : x ∈ R.domain ↔ x ∈ square R.radius ∧ 0 ≤ (Q x).1 := by
      rw [R.shape,mem_ofPred_eq]
      exact and_congr Iff.rfl sub_nonneg.symm
    rw [test,test,sq,level]
  intro w
  have line (x) : Q (slice x (R.graph x)) = (0,x) := by
    change H (sumDiff (sumDiff.symm (x,R.graph x))) = _
    rw [sumDiff.apply_symm_apply]
    exact Prod.ext (sub_self _) rfl
  apply Q.injective
  rw [eq,line,line,← act,E.symm_apply_apply]


/-- Straighten only the old ray. Recharting preserves both maps into the pushout. -/
theorem normalize (S : Step Z.outgoing C.outgoing b) (z : Rim k q) :
    ∃ T : Step Z.outgoing C.outgoing b, Straight T.glue.rounding ∧
      T.endMap = S.endMap ∧ T.glue.old = S.glue.old ∧
      range T.glue.rounding.chart = range S.glue.rounding.chart := by
  let B := S.glue
  let R := B.rounding
  obtain ⟨u,hu⟩ := positiveChange S z
  obtain ⟨t,st,tr,F,sf,si,stay,shape,onG⟩ := reparametrize R u
  let J := F.subtype shape
  let g := (Homeomorph.refl (Rim k q)).prodCongr J.symm
  have undo (z : Rim k q) (p : angle R.radius) :
      (R.chart ∘ g) (z,J (R.change p)) = R.chart (z,R.change p) :=
    congrArg R.chart (Prod.ext rfl (J.symm_apply_apply _))
  let T : Rounding B.toPushout := {
    R with
    support := t
    pos := R.pos.trans st
    small := tr
    change := R.change.trans J
    fixed := by
      intro p out
      change F (R.change p).val = _
      rw [R.fixed p (fun h => out ⟨h.1.trans st,h.2.trans st⟩),stay _ out]
    chart := R.chart ∘ g
    product := chartProduct R F sf si shape
    oldChart := fun p => (R.oldChart p).trans (undo _ _).symm
    blockChart := fun p => (R.blockChart p).trans (undo _ _).symm }
  have inc : R.zone ⊆ T.zone := by
    rintro _ ⟨⟨w,v⟩,hv,rfl⟩
    refine ⟨(w,J v),?_,congrArg R.chart (Prod.ext rfl (J.symm_apply_apply v))⟩
    change (R.change.symm (J.symm (J v))).val ∈ square t
    rw [J.symm_apply_apply]
    exact ⟨hv.1.trans st,hv.2.trans st⟩
  let D : Attachment Z.W C.W (Z.outgoing.map ∘ b.a) := {
    B with
    rounding := T
    original := fun x hx => B.original x (mt (@inc _) hx)
    added := fun x hx => B.added x (mt (@inc _) hx)
    glue := fun w hz => B.glue w (mt (@inc _) hz) }
  refine ⟨⟨D,S.endMap,S.oldEnd,S.newEnd⟩,?_,rfl,rfl,g.surjective.range_comp R.chart⟩
  intro w hw
  change boundaryCoord T w = w
  unfold boundaryCoord
  split
  next h =>
    change (sumDiff (F (R.change (sharp R w h)).val)).1 = w
    have he : u.f w = boundaryCoord R w := hu w hw
    rw [boundary_image,← he,onG]
    exact congrArg Prod.fst (sumDiff.apply_symm_apply (w,R.graph w))
  rfl

end Flat

theorem flattening : Flattening := by
  intro d k q A M N Z C b _ hk hq R _ D _ _ avoid
  let : NeZero k := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  let z : Rim k q := (⟨EuclideanSpace.single (0 : Fin k) (1 : ℝ),by simp⟩,
    ⟨EuclideanSpace.single (0 : Fin q) (1 : ℝ),by simp⟩)
  obtain ⟨T,h,e,old,rng⟩ := Flat.normalize R z
  have safe : Disjoint (T.glue.old '' D) (range T.glue.rounding.chart) := by
    rw [old,rng]; exact avoid
  obtain ⟨V,ev,fix,agree,dis⟩ := flattenStraight T h safe
  exact ⟨V,ev.trans e,fix,old ▸ agree,dis⟩

theorem interchange : PairedStripInterchangeSpec.statement := ofFlattening flattening

end IndexGeometry.TOP08.PairedStripInterchange
