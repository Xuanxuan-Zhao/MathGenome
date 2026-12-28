import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeReplacement
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set Topology Filter SmoothManifolds
open Surgery Surgery.TraceCharts Surgery.TraceCharts.Prepared C3_1
open scoped ContDiff
universe u
attribute [local instance] Radial.sphereCompact Radial.ballCompact
set_option maxHeartbeats 4000000

private lemma faceEmb {d : ℕ} {L : Closed.{u} d} {W : Body.{u} (d+1)}
    (F : Face W L) : IsEmbedding F.map := by
  have := L.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have h := faceParam F
  exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding

/-- Lift a germ into an open chart, choosing values on the same side even away from the germ. -/
private lemma liftGerm {X Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    {j : Z → Y} (ho : IsOpen (range j)) (i : X → Y) (f : T → X) {x : T}
    (hc : ContinuousAt (i ∘ f) x) (hx : i (f x) ∈ range j) :
    ∃ g : T → Z, (∀ t, j (g t) ∈ range i) ∧ (j ∘ g) =ᶠ[𝓝 x] i ∘ f := by
  classical
  have H (t : T) : ∃ z, j z ∈ range i ∧ (i (f t) ∈ range j → j z = i (f t)) := by
    by_cases h : i (f t) ∈ range j
    · obtain ⟨z,e⟩ := h
      exact ⟨z,⟨_,e.symm⟩,fun _ => e⟩
    obtain ⟨z,e⟩ := hx
    exact ⟨z,⟨_,e.symm⟩,fun k => (h k).elim⟩
  choose g hg he using H
  exact ⟨g,hg,(hc.eventually (ho.eventually_mem hx)).mono he⟩

theorem markedReplacement : markedReplacementType.{u} := by
  intro d _ A L N C D a B R oldEnd newEnd changeEq chartEnd
  have c := faceEmb C.outgoing
  have b := faceEmb D.outgoing
  have := N.closed.1
  have := L.smooth.topologicalManifold.hausdorff
  have : CompactSpace (complement a) :=
    isCompact_iff_compactSpace.mp (open_foot a).isClosed_compl.isCompact
  -- Lift both markings through the outgoing face and identify their common rim.
  choose keep hk using fun x : complement a => (oldEnd _).mpr ⟨x,rfl⟩
  choose ins hi using fun y : Wall d 1 => (newEnd (free y)).mpr y.1.property
  have ek : C.outgoing.map ∘ keep = B.old ∘ D.outgoing.map ∘ Subtype.val := funext hk
  have ei : C.outgoing.map ∘ ins = B.block ∘ free := funext hi
  have kept : IsEmbedding keep := by
    have h : IsEmbedding (C.outgoing.map ∘ keep) := by
      rw [ek]; exact B.oldEmb.comp (b.comp .subtypeVal)
    exact .of_comp (c.isInducing.continuous_iff.mpr h.continuous) c.continuous h
  have inserted : IsEmbedding ins := by
    have h : Continuous (C.outgoing.map ∘ ins) := by
      rw [ei]; exact B.blockEmb.continuous.comp (by unfold free wall; fun_prop)
    refine ((c.isInducing.continuous_iff.mpr h).isClosedEmbedding ?_).isEmbedding
    intro x y e
    have he := B.blockEmb.injective ((hi x).symm.trans ((congrArg C.outgoing.map e).trans (hi y)))
    exact Prod.ext (Subtype.ext (congrArg (fun p : Handle 1 d => p.2.val) he))
      (congrArg Prod.fst he)
  have meet (x : complement a) (y : Wall d 1) : keep x = ins y ↔
      ∃ z : Rim 1 d, x.val = a.a (rim z) ∧ y = rim z.swap := by
    rw [← c.injective.eq_iff,hk,hi,B.meet]
    constructor
    · rintro ⟨w,h,e⟩
      have e₁ := congrArg (fun p : Handle 1 d => p.1.val) e
      have e₂ := congrArg (fun p : Handle 1 d => p.2.val) e
      exact ⟨(w.1,y.1),(b.injective h).symm.trans (congrArg a.a (Prod.ext rfl (Subtype.ext e₂))),
        Prod.ext rfl (Subtype.ext e₁.symm)⟩
    · rintro ⟨z,h,rfl⟩
      exact ⟨rim z,congrArg D.outgoing.map h.symm,rfl⟩
  have quotient : IsQuotientMap (Sum.elim keep ins) := by
    have hc := kept.continuous.sumElim inserted.continuous
    refine hc.isClosedMap.isQuotientMap hc ?_
    intro y
    obtain ⟨x|p,e⟩ := B.quotientMap.surjective (C.outgoing.map y)
    · change B.old x = _ at e
      obtain ⟨v,rfl⟩ := (oldEnd x).mp ⟨y,e.symm⟩
      exact ⟨.inl v,c.injective ((hk v).trans e)⟩
    · change B.block p = _ at e
      have hp := (newEnd p).mp ⟨y,e.symm⟩
      let v : Wall d 1 := (⟨p.2.val,hp⟩,p.1)
      exact ⟨.inr v,c.injective ((hi v).trans e)⟩
  -- The full sharp edge maps onto the part of the outgoing face in the chart.
  have pos := R.pos.trans R.small
  let T := Rim 1 d × Both R.radius
  let j : T → Rim 1 d × R.domain := fun p => (p.1,R.change (edgePoint p.2))
  have edge (p : angle R.radius) (z : Rim 1 d) :
      R.chart (z,R.change p) ∈ range C.outgoing.map ↔
        p.val.1+p.val.2 = -|p.val.1-p.val.2| := by
    rw [chartEnd]
    dsimp
    rw [(changeEq p).1,eq_comm,(changeEq p).2]
  have hj (p : T) : R.chart (j p) ∈ range C.outgoing.map := by
    apply (edge _ _).mpr
    rw [(edgePoint_eq p.2).1]
    exact (edgePoint_eq p.2).2
  choose seam hs using hj
  have es : C.outgoing.map ∘ seam = R.chart ∘ j := funext hs
  have se : IsEmbedding seam := by
    have h : IsEmbedding (C.outgoing.map ∘ seam) := by
      rw [es]
      exact R.product.1.isEmbedding.comp (IsEmbedding.id.prodMap
        (R.change.isEmbedding.comp edgeEmbedding))
    exact .of_comp (c.isInducing.continuous_iff.mpr h.continuous) c.continuous h
  have sr : range seam = C.outgoing.map ⁻¹' range R.chart := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(hs p).symm⟩
    rintro ⟨⟨z,v⟩,hv⟩
    obtain ⟨p,rfl⟩ := R.change.surjective v
    obtain ⟨t,rfl⟩ := edgeRange p ((edge p z).mp ⟨y,hv.symm⟩)
    exact ⟨(z,t),c.injective ((hs _).trans hv)⟩
  have so : IsOpen (range seam) := sr ▸ R.product.1.isOpen_range.preimage c.continuous
  let zero : Both R.radius := ⟨0,neg_lt_zero.mpr pos,pos⟩

  let leftPt (p : T) (h : 0 ≤ p.2.val) : Rim 1 d × leftHalf R.radius :=
    (p.1,⟨(0,-p.2.val),⟨by simpa using pos,by simpa using abs_lt.mpr p.2.property⟩,le_rfl⟩)
  let rightPt (p : T) (h : p.2.val ≤ 0) : Rim 1 d × quadrant R.radius :=
    (p.1,⟨(p.2.val,0),⟨abs_lt.mpr p.2.property,by simpa using pos⟩,h,le_rfl⟩)
  have leftEq (p : T) (h : 0 ≤ p.2.val) :
      B.old (R.left (leftPt p h)) = C.outgoing.map (seam p) := by
    rw [hs,R.oldChart]
    have e : (edgePoint p.2).val = (0,-p.2.val) := by
      simp [edgePoint,min_eq_right h,min_eq_left (neg_nonpos.mpr h)]
    exact congrArg R.chart (Prod.ext rfl (congrArg R.change (Subtype.ext e.symm)))
  have rightEq (p : T) (h : p.2.val ≤ 0) :
      B.block (R.right (rightPt p h)) = C.outgoing.map (seam p) := by
    rw [hs,R.blockChart]
    have e : (edgePoint p.2).val = (p.2.val,0) := by
      simp [edgePoint,min_eq_left h,min_eq_right (neg_nonneg.mpr h)]
    exact congrArg R.chart (Prod.ext rfl (congrArg R.change (Subtype.ext e.symm)))
  have center (p : T) (h : p.2.val = 0) : seam p = ins (rim p.1.swap) := by
    apply c.injective
    rw [← rightEq p h.le,hi,R.center _ (Prod.ext h rfl)]
    rfl
  have overlap (x : complement a) (y : Wall d 1) (h : keep x = ins y) :
      ∃ z : Rim 1 d, seam (z,zero) = ins y := by
    obtain ⟨z,_,rfl⟩ := (meet x y).mp h
    exact ⟨z,center _ rfl⟩
  -- A point in both sides is already represented at signed parameter zero.
  have both (p : T) (h : seam p ∈ range keep) (k : seam p ∈ range ins) :
      p.2.val = 0 := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    obtain ⟨z,hz⟩ := overlap x y (hx.trans hy.symm)
    exact congrArg (fun v : T => v.2.val) (se.injective (hz.trans hy).symm)
  have leftMem (p : T) (h : 0 ≤ p.2.val) : seam p ∈ range keep := by
    obtain ⟨x,hx⟩ := (oldEnd _).mp ⟨_,(leftEq p h).symm⟩
    exact ⟨x,c.injective ((hk x).trans ((congrArg B.old hx).trans (leftEq p h)))⟩
  have rightMem (p : T) (h : p.2.val ≤ 0) : seam p ∈ range ins := by
    have hf := (newEnd _).mp ⟨_,(rightEq p h).symm⟩
    let v := R.right (rightPt p h)
    let y : Wall d 1 := (⟨v.2.val,hf⟩,v.1)
    exact ⟨y,c.injective ((hi y).trans (rightEq p h))⟩
  have sides (p : T) : (seam p ∈ range keep ↔ 0 ≤ p.2.val) ∧
      (seam p ∈ range ins ↔ p.2.val ≤ 0) := by
    refine ⟨⟨fun h => ?_,leftMem p⟩,⟨fun h => ?_,rightMem p⟩⟩
    · exact (le_total 0 p.2.val).elim id fun k => (both p h (rightMem p k)).ge
    · exact (le_total p.2.val 0).elim id fun k => (both p (leftMem p k) h).le
  -- Only the restriction of the rounding to the edge needs a smooth formula.
  let line := fun w : ℝ => ((R.graph w+w)/2,(R.graph w-w)/2)
  have lineEq (t : Both R.radius) : (R.change (edgePoint t)).val = line t.val := by
    obtain ⟨h,k⟩ := changeEq (edgePoint t)
    rw [(edgePoint_eq t).1] at h k
    have e := k.mp (edgePoint_eq t).2
    exact Prod.ext (by dsimp [line]; linarith) (by dsimp [line]; linarith)
  have test {n : ℕ} {s : Set (ModelData.Euclidean n)} (g : s → T) (x : s) :
      Good x (fun t => ((g t).1.1.val,(g t).1.2.val,(g t).2.val)) ↔
      charts L.smooth s (seam ∘ g) x := by
    rw [paramPlots (faceParam C.outgoing) c,← Function.comp_assoc,es,Function.comp_assoc]
    refine Iff.trans ?_ (R.product.2 _ n s (j ∘ g) x rfl)
    change _ ↔ Good x (fun t => ((g t).1.1.val,(g t).1.2.val,
      (R.change (edgePoint (g t).2)).val))
    simp only [lineEq]
    rw [goodPair,goodPair,goodPair,goodPair]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h
      have sm : ContDiff ℝ ∞ line := ((R.smooth.add contDiff_id).div_const _).prodMk
        ((R.smooth.sub contDiff_id).div_const _)
      exact Radial.ambient_comp (i := id) h isOpen_univ (mem_univ _) sm.contDiffOn
    · intro h
      have e : (fun t => (g t).2.val) = fun t =>
          (line (g t).2.val).1 - (line (g t).2.val).2 := by
        funext t; dsimp [line]; ring
      rw [e]
      exact Radial.ambient_comp (i := id) h isOpen_univ (mem_univ _)
        (g := fun z : Plane => z.1-z.2) (contDiff_fst.sub contDiff_snd).contDiffOn
  -- In the chart, lift plots to the appropriate half. Elsewhere use the unchanged germs.
  have outside (y : L.X) (h : y ∉ range seam) : C.outgoing.map y ∉ R.zone := by
    rintro ⟨p,_,e⟩
    apply h
    rw [sr]
    exact ⟨p,e⟩
  have keepTest {n : ℕ} {s : Set (ModelData.Euclidean n)} (f : s → complement a) (x : s) :
      charts N.smooth s (Subtype.val ∘ f) x ↔ charts L.smooth s (keep ∘ f) x := by
    rw [paramPlots (faceParam D.outgoing) b]
    by_cases hx : keep (f x) ∈ range seam
    · by_cases hf : ContinuousAt (keep ∘ f) x
      · obtain ⟨g,hg,eg⟩ := liftGerm so keep f hf hx
        let l := fun t => leftPt (g t) ((sides _).1.mp (hg t))
        have el : R.left ∘ l =ᶠ[𝓝 x] D.outgoing.map ∘ Subtype.val ∘ f := by
          filter_upwards [eg] with t ht
          exact B.oldEmb.injective ((leftEq (g t) ((sides _).1.mp (hg t))).trans
            ((congrArg C.outgoing.map ht).trans (hk (f t))))
        refine (DGlue.chartsCongr D.W.smooth el).symm.trans ?_
        refine (R.leftProduct.2 _ n s l x rfl).symm.trans ?_
        refine Iff.trans ?_ ((test g x).trans (DGlue.chartsCongr L.smooth eg))
        refine (goodSeam l).trans ?_
        dsimp only [l,leftPt]
        rw [goodNeg,goodPair,goodPair]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          ⟨And.right,fun h => ⟨goodZero,h⟩⟩
      exact iff_of_false (fun h => hf (kept.continuous.continuousAt.comp
        (IsInducing.subtypeVal.continuousAt_iff.mpr (b.isInducing.continuousAt_iff.mpr h.1))))
        (fun h => hf h.1)
    have hz := outside _ hx
    rw [hk] at hz
    have ha : D.outgoing.map (f x).val ∉ range (D.outgoing.map ∘ a.a) := by
      rintro ⟨w,hw⟩
      have ew := b.injective hw
      have hn : ‖w.2.val‖ = 1 := le_antisymm w.2.property
        (le_of_not_gt fun h => (f x).property ⟨w,h,ew⟩)
      let z : Rim 1 d := (w.1,⟨w.2.val,hn⟩)
      exact hx ⟨(z,zero),(center _ rfl).trans ((meet _ _).mpr ⟨z,ew.symm,rfl⟩).symm⟩
    rw [paramPlots (faceParam C.outgoing) c,← Function.comp_assoc C.outgoing.map keep f,ek]
    exact B.original _ hz ha n s _ x rfl
  have insertTest {n : ℕ} {s : Set (ModelData.Euclidean n)} (f : s → Wall d 1) (x : s) :
      wallPlots d 1 s f x ↔ charts L.smooth s (ins ∘ f) x := by
    by_cases hx : ins (f x) ∈ range seam
    · by_cases hf : ContinuousAt (ins ∘ f) x
      · obtain ⟨g,hg,eg⟩ := liftGerm so ins f hf hx
        let l := fun t => rightPt (g t) ((sides _).2.mp (hg t))
        have el : R.right ∘ l =ᶠ[𝓝 x] free ∘ f := by
          filter_upwards [eg] with t ht
          exact B.blockEmb.injective ((rightEq (g t) ((sides _).2.mp (hg t))).trans
            ((congrArg C.outgoing.map ht).trans (hi (f t))))
        refine (handleSwap f).symm.trans ((handleCongr el).symm.trans ?_)
        refine (R.rightProduct.2 _ n s l x rfl).symm.trans ?_
        refine Iff.trans ?_ ((test g x).trans (DGlue.chartsCongr L.smooth eg))
        refine (goodSeam l).trans ?_
        dsimp only [l,rightPt]
        rw [goodPair,goodPair]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          ⟨And.left,fun h => ⟨h,goodZero⟩⟩
      refine iff_of_false ?_ (fun h => hf h.1)
      rintro ⟨U,ho,hu,G,hG,he⟩
      have ee : IsEmbedding (fun p : Wall d 1 => (p.1.val,p.2.val)) :=
        IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
      apply hf
      apply inserted.continuous.continuousAt.comp
      exact ee.isInducing.continuousAt_iff.mpr
        (((hG.contDiffAt (ho.mem_nhds hu)).continuousAt.comp continuous_subtype_val.continuousAt).congr he)
    have hz := outside _ hx
    rw [hi] at hz
    have ha : free (f x) ∉ range wall := by
      rintro ⟨w,hw⟩
      let z : Rim 1 d := (w.1,(f x).1)
      have e : f x = rim z.swap := Prod.ext rfl
        (Subtype.ext (congrArg (fun p : Handle 1 d => p.1.val) hw.symm))
      apply hx
      rw [e]
      exact ⟨(z,zero),center _ rfl⟩
    rw [paramPlots (faceParam C.outgoing) c,← Function.comp_assoc,ei]
    exact (handleSwap f).symm.trans (B.added _ hz ha n s (free ∘ f) x rfl)
  exact ⟨⟨keep,ins,kept,inserted,fun _ _ _ f x _ => keepTest f x,
    fun _ _ _ f x _ => insertTest f x,meet,quotient,R.radius,pos,seam,
    ⟨⟨se,so⟩,fun _ _ _ f x _ => test f x⟩,center,sides⟩,hk,hi⟩

end JointTopology.BallTube
