import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBandSingleLocal
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSingleLevel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleBatchData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSchedule
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleCollarProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleOrder

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
open Classical
namespace Single
open Stages C3_1 JointTopology.Surgery.TraceCharts.Prepared Reorder.Sort
variable {X : Type} [TopologicalSpace X] {d k q : ℕ} {A : Atlas X (d+1)}
  {M N : Closed.{0} d} {C : Cobordism M N} {a : SurgeryData.Framing M k q}
  (S : SurgeryData.Trace a C) (E : Place A C)

def cyl := E.e ∘ S.step.glue.old ∘ S.parametrization
def block := E.e ∘ S.step.glue.block

theorem bottom (x) : cyl S E (x,0) = E.e (C.incoming.map x) :=
  congrArg E.e (S.bottom x)

theorem meet (p z) : cyl S E p = block S E z ↔ ∃ w, p = (a.a w,1) ∧ wall w = z := by
  unfold cyl block
  simp only [Function.comp_apply,E.emb.injective.eq_iff,S.step.glue.meet]
  exact exists_congr fun w => and_congr (by
    rw [S.level,S.product.1.1.injective.eq_iff,eq_comm]) Iff.rfl

theorem old (x : SurgeryData.complement a) :
    E.e (C.outgoing.map (S.step.endMap.keep x)) = cyl S E (x.val,1) := by
  rw [S.step.oldEnd, S.level]; rfl

theorem newFace (w) :
    E.e (C.outgoing.map (S.step.endMap.insert w)) = block S E (SurgeryData.free w) :=
  congrArg E.e (S.step.newEnd w)

theorem original (p) (hz : S.step.glue.old (S.parametrization p) ∉ S.step.glue.rounding.zone)
    (ha : ∀ w, p ≠ (a.a w,1)) :
    matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (tests A) (cyl S E) p := by
  have h : S.parametrization p ∉ range (S.top.map ∘ a.a) := by
    rintro ⟨w,e⟩
    apply ha w
    rw [Function.comp_apply,S.level] at e
    exact S.product.1.1.injective e.symm
  intro n s f x hx
  exact (S.product.1.2 p n s f x hx).trans
    ((S.step.glue.original _ hz h n s (S.parametrization ∘ f) x (congrArg _ hx)).trans
      (E.plots _ n s (S.step.glue.old ∘ S.parametrization ∘ f) x rfl))

def Regular : Prop := ∀ p : M.X × I, p.1 ∉ range a.a →
    matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (tests A) (cyl S E) p

theorem emptyZone [IsEmpty (Rim k q)] : S.step.glue.rounding.zone = ∅ := by
  ext x
  exact ⟨fun ⟨p,_⟩ => isEmptyElim p.1,False.elim⟩

theorem regularExtreme [IsEmpty (Rim k q)] : Regular S E := by
  intro p hp
  exact original S E p (by rw [emptyZone]; simp) fun w e =>
    hp ⟨w,(congrArg Prod.fst e).symm⟩

variable (h : Regular S E)

def trace (h : Regular S E) : Trace A ∅ k q 1 where
  N := M.toBody
  compact := M.closed.1
  cyl := cyl S E
  cylinder := E.emb.comp (S.step.glue.oldEmb.comp S.product.1.1.isEmbedding)
  foot _ := a.a
  framed _ := ⟨a.emb,a.smooth⟩
  apart := fun i j h => (h (Subsingleton.elim i j)).elim
  interiorFeet _ := by rw [M.closed.2]; exact disjoint_empty _
  disk _ := block S E
  disks _ := E.emb.comp S.step.glue.blockEmb
  separate := fun i j h => (h (Subsingleton.elim i j)).elim
  glue _ := meet S E
  fixed := by intro p; rw [M.closed.2]; exact Iff.rfl
  away _ := disjoint_empty _
  product := by intro z hz; exact h z (fun hx => hz (mem_iUnion.mpr ⟨0,hx⟩))
  bottom := by
    intro y n s f x _
    rw [show (fun z => cyl S E (z,0)) = E.e ∘ C.incoming.map from funext (bottom S E)]
    exact (paramPlots (faceParam C.incoming) (faceEmb C.incoming) f x).trans
      (E.plots _ n s (C.incoming.map ∘ f) x rfl)

theorem low : (trace S E h).low = E.low :=
  congrArg range (funext (bottom S E))

theorem region : (trace S E h).region = range E.e := by
  simp only [Trace.region,trace,iUnion_const]
  refine Subset.antisymm (union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _)) ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨z|p,rfl⟩ := S.step.glue.quotientMap.surjective x
  · obtain ⟨y,rfl⟩ := S.product.2 z
    exact Or.inl ⟨y,rfl⟩
  exact Or.inr ⟨p,rfl⟩

theorem kept : (trace S E h).keptSet = SurgeryData.complement a := by
  simp only [Trace.keptSet,trace,iUnion_const,SurgeryData.complement]; rfl

theorem high : (trace S E h).high = E.high := by
  simp only [Trace.high,trace,iUnion_const]
  ext x
  constructor
  · rintro (⟨⟨y,t⟩,⟨ht,hy⟩,rfl⟩|⟨⟨p,z⟩,hz,rfl⟩)
    · change t = 1 at ht
      subst t
      exact ⟨_,old S E ⟨y,hy⟩⟩
    exact ⟨_,newFace S E (⟨z.val,hz⟩,p)⟩
  rintro ⟨y,rfl⟩
  obtain ⟨z|w,rfl⟩ := S.step.endMap.quotientMap.surjective y
  · exact Or.inl ⟨(z.val,1),⟨rfl,z.property⟩,(old S E z).symm⟩
  exact Or.inr ⟨SurgeryData.free w,w.1.property,(newFace S E w).symm⟩


theorem upperPlots (x) : matchesAt (charts N.smooth) (tests A) (E.e ∘ C.outgoing.map) x := by
  intro n s f y _
  exact (paramPlots (faceParam C.outgoing) (faceEmb C.outgoing) f y).trans
    (E.plots _ n s (C.outgoing.map ∘ f) y rfl)

def replacement : (trace S E h).Replacement :=
  let R := S.step.endMap
  let e := Homeomorph.setCongr (kept S E h)
  { M := N.toBody
    compact := N.closed.1
    upper := E.e ∘ C.outgoing.map
    emb := E.emb.comp (faceEmb C.outgoing)
    image := (high S E h).symm
    smooth := upperPlots E
    side := N.closed.2.symm
    keep := R.keep ∘ e
    insert := fun _ => R.insert
    kept := R.kept.comp e.isEmbedding
    inserted := fun _ => R.inserted
    apart := fun i j hij => (hij (Subsingleton.elim i j)).elim
    keepSmooth := fun z n s f x hx => R.keepSmooth _ n s (e ∘ f) x rfl
    insertSmooth := fun _ => R.insertSmooth
    meet := fun x _ y => R.meet (e x) y
    quotientMap := by
      let g : SurgeryData.complement a ⊕ Wall q k → ↥(trace S E h).keptSet ⊕ Fin 1 × Wall q k :=
        Sum.map e.symm (fun w => (0,w))
      apply IsQuotientMap.of_comp (f := g) (e.symm.continuous.sumMap (continuous_const.prodMk continuous_id))
      · exact (R.kept.continuous.comp e.continuous).sumElim (R.inserted.continuous.comp continuous_snd)
      refine (congrArg (fun f : SurgeryData.complement a ⊕ Wall q k → N.X => IsQuotientMap f)
        (show (Sum.elim (R.keep ∘ e) (fun z : Fin 1 × Wall q k => R.insert z.2)) ∘ g =
          Sum.elim R.keep R.insert from ?_)).mpr R.quotientMap
      funext x
      cases x with
      | inl z => exact congrArg R.keep (e.apply_symm_apply z)
      | inr z => rfl
    oldEnd := fun x => old S E (e x)
    newEnd := fun _ => newFace S E
    width := R.width
    pos := R.pos
    seam := fun _ => R.seam
    product := fun _ => R.product
    center := fun _ => R.center
    sides := by
      intro i p
      have er : range (R.keep ∘ e) = range R.keep := by
        exact (range_comp R.keep e).trans ((congrArg (fun s => R.keep '' s) e.surjective.range_eq).trans image_univ)
      apply And.intro _ (R.sides p).2
      exact (iff_of_eq (congrArg (fun s => R.seam p ∈ s) er)).trans (R.sides p).1
    }

open Labels in
theorem exactLabels :
    let lo := E.e ∘ C.incoming.map
    let hi := E.e ∘ C.outgoing.map
    let V := range E.e
    let T := trace S E h
    moves V (E.e ∘ C.incoming.map) lo ∧ moves V (E.e ∘ C.outgoing.map) hi ∧
    range lo = T.low ∧ range hi = T.high ∧
    (∀ x, matchesAt (charts M.smooth) (tests A) lo x) ∧
    (∀ y, matchesAt (charts N.smooth) (tests A) hi y) ∧
    (∀ x y, HandleOrder.exterior S.step.endMap x y ↔ ∃ z, z ∉ ⋃ i, range (T.foot i) ∧
      lo x = T.cyl (z,0) ∧ hi y = T.cyl (z,1)) ∧
    ∃ a : Fin 1 → Mark X M N k q, List.ofFn a = marks (.single S) E.e ∧
      ∀ i, moves V (a i).disk (T.disk i) ∧
        (∀ w x, (a i).foot w x ↔ lo x = T.cyl (T.foot i w,0)) ∧
        (∀ w y, (a i).free w y ↔ hi y = T.disk i (SurgeryData.free w)) := by
  dsimp only
  refine ⟨
    Labels.moves.const (E.emb.comp (faceEmb C.incoming)) E.low_sub,
    Labels.moves.const (E.emb.comp (faceEmb C.outgoing)) E.high_sub,
    (low S E h).symm,(high S E h).symm,?_,upperPlots E,?_,fun _ =>
      ⟨fun w x => a.a w = x,fun w y => S.step.endMap.insert w = y,block S E⟩,
    by rw [List.ofFn_succ,List.ofFn_zero]; rfl,fun _ => ⟨Labels.moves.const
      (E.emb.comp S.step.glue.blockEmb) (range_comp_subset_range S.step.glue.block E.e),?_,?_⟩⟩
  · intro z n s f x _
    exact (paramPlots (faceParam C.incoming) (faceEmb C.incoming) f x).trans
      (E.plots _ n s (C.incoming.map ∘ f) x rfl)
  · intro x y
    simp only [trace,iUnion_const,Function.comp_apply,bottom,E.emb.injective.eq_iff,
      (faceEmb C.incoming).injective.eq_iff]
    constructor
    · rintro ⟨hx,_,z,rfl,rfl⟩
      exact ⟨z.val,hx,rfl,old S E z⟩
    rintro ⟨z,hz,rfl,eq⟩
    obtain ⟨v,p⟩ := (exterior_domain S.step.endMap x).mpr hz
    obtain ⟨w,hw,hw'⟩ := p.2.2
    have e := old S E w
    rw [hw,hw'] at e
    have yv := (faceEmb C.outgoing).injective (E.emb.injective (eq.trans e.symm))
    exact yv.symm ▸ p
  · intro w x
    change a.a w = x ↔ E.e (C.incoming.map x) = cyl S E (a.a w,0)
    rw [bottom,E.emb.injective.eq_iff,(faceEmb C.incoming).injective.eq_iff,eq_comm]
  intro w y
  change S.step.endMap.insert w = y ↔ E.e (C.outgoing.map y) = block S E (SurgeryData.free w)
  rw [← newFace,E.emb.injective.eq_iff,(faceEmb C.outgoing).injective.eq_iff,eq_comm]

theorem labels : Labels.batch (.single S) E.e (range E.e) (trace S E h) :=
  ⟨_,_,exactLabels S E h⟩

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- Open half of an exterior band with its closed support in the prescribed set. -/
theorem localTube (a : SurgeryData.Framing M k q) (O : Set M.X)
    (op : IsOpen O) (ha : range a.a ⊆ O) :
    ∃ U : Set M.X, IsOpen U ∧ range a.a ⊆ U ∧ closure U ⊆ O ∧
      ∃ f : Rim k q × Ico (0:ℝ) 1 → M.X, IsEmbedding f ∧
        (∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
          (charts M.smooth) f z) ∧
        (∀ z, z.2.val = 0 → f z = a.a (rim z.1)) ∧
        (∀ z, f z ∈ range a.a ↔ z.2.val = 0) ∧
        U = range a.a ∪ range f := by
  obtain ⟨B⟩ := Widen.closed_band a O op ha
  letI : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  let j : Ico (0:ℝ) 1 → I := Set.inclusion Ico_subset_Icc_self
  let g : Rim k q × Ico (0:ℝ) 1 → Rim k q × I := Prod.map id j
  let K := range a.a ∪ range B.b
  have cl : IsClosed K :=
    ((isCompact_range a.emb.continuous).union (isCompact_range B.emb.continuous)).isClosed
  have eq : interior K = range a.a ∪ range (B.b ∘ g) := by
    rw [← self_sdiff_frontier,show frontier K = _ from B.edge]
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      rcases hx with hx|⟨⟨w,t⟩,rfl⟩
      · exact Or.inl hx
      have ht : t.val < 1 := lt_of_le_of_ne t.property.2 fun e =>
        hn ⟨w,by rw [show t = 1 from Subtype.ext e]⟩
      exact Or.inr ⟨(w,⟨t.val,t.property.1,ht⟩),rfl⟩
    rintro (hx|⟨⟨w,t⟩,rfl⟩)
    · refine ⟨Or.inl hx,?_⟩
      rintro ⟨w,rfl⟩
      exact one_ne_zero ((B.meets (w,1)).mp hx)
    refine ⟨Or.inr ⟨_,rfl⟩,?_⟩
    rintro ⟨v,e⟩
    exact t.property.2.ne (congrArg (fun p : Rim k q × I => p.2.val) (B.emb.injective e).symm)
  refine ⟨interior K,isOpen_interior,eq.symm ▸ subset_union_left,
    (closure_minimal interior_subset cl).trans (union_subset ha B.small),
    B.b ∘ g,B.emb.comp (IsEmbedding.id.prodMap ?_),?_,?_,?_,eq⟩
  · exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  · intro z n s f x hx
    exact B.smooth _ n s (g ∘ f) x rfl
  · intro z hz
    change B.b (z.1,j z.2) = _
    rw [show j z.2 = 0 from Subtype.ext hz,B.base]
  · intro z
    exact (B.meets (g z)).trans ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

def halfBox (w : ℝ) := Ioo (-w) w ×ˢ Ico (0:ℝ) 1

/-- Use maximum height and normalized difference on each horizontal slice. -/
def flatten (w : ℝ) (hw : 0 < w) : angle 1 ≃ₜ halfBox w := by
  let F : Plane → Plane := fun p =>
    (w * ((p.1-p.2)/(1+max p.1 p.2)),max p.1 p.2)
  let G : Plane → Plane := fun p =>
    (p.2 + min (p.1/w*(1+p.2)) 0,p.2 - max (p.1/w*(1+p.2)) 0)
  have bounds (p : angle 1) : 0 ≤ max p.val.1 p.val.2 ∧ max p.val.1 p.val.2 < 1 :=
    ⟨le_max_iff.mpr p.property.2,max_lt (abs_lt.mp p.property.1.1).2
      (abs_lt.mp p.property.1.2).2⟩
  have fm (p : angle 1) : F p.val ∈ halfBox w := by
    have h := bounds p
    have a := abs_lt.mp p.property.1.1
    have b := abs_lt.mp p.property.1.2
    have l := le_max_left p.val.1 p.val.2
    have r := le_max_right p.val.1 p.val.2
    have c : 0 < 1 + max p.val.1 p.val.2 := by linarith
    refine ⟨⟨?_,?_⟩,h⟩
    · simpa using mul_lt_mul_of_pos_left
        (show -1 < (p.val.1-p.val.2)/(1+max p.val.1 p.val.2) from
          (lt_div_iff₀ c).mpr (by linarith)) hw
    · simpa using mul_lt_mul_of_pos_left
        (show (p.val.1-p.val.2)/(1+max p.val.1 p.val.2) < 1 from
          (div_lt_iff₀ c).mpr (by linarith)) hw
  have gm (p : halfBox w) : G p.val ∈ angle 1 := by
    obtain ⟨⟨a,b⟩,c,d⟩ := p.property
    have e : 0 < 1 + p.val.2 := by linarith
    have l := mul_lt_mul_of_pos_right ((lt_div_iff₀ hw).mpr
      (show -1 * w < p.val.1 by linarith)) e
    have r := mul_lt_mul_of_pos_right ((div_lt_iff₀ hw).mpr
      (show p.val.1 < 1 * w by linarith)) e
    simp only [G,angle,square,mem_setOf_eq,abs_lt,min_def,max_def]
    split_ifs <;> grind
  refine { toFun := fun p => ⟨_,fm p⟩
           invFun := fun p => ⟨_,gm p⟩
           left_inv := ?_
           right_inv := ?_
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · intro p
    have h := bounds p
    have c : 1 + max p.val.1 p.val.2 ≠ 0 := by linarith
    apply Subtype.ext
    change G (F p.val) = p.val
    simp only [G,F,mul_div_cancel_left₀ _ hw.ne',div_mul_cancel₀ _ c]
    ext <;> simp only [min_def,max_def] <;> split_ifs <;> linarith
  · intro p
    have c := p.property.2.1
    have e : 1+p.val.2 ≠ 0 := by linarith
    apply Subtype.ext
    change F (G p.val) = p.val
    have m : max (G p.val).1 (G p.val).2 = p.val.2 := by
      simp only [G,min_def,max_def]
      split_ifs <;> linarith
    have diff : (G p.val).1 - (G p.val).2 = p.val.1/w*(1+p.val.2) := by
      simp only [G,min_def,max_def]
      split_ifs <;> linarith
    simp only [F,m,diff,mul_div_cancel_right₀ _ e,mul_div_cancel₀ _ hw.ne']
  · apply Continuous.subtype_mk
    have hc (x : angle 1) : 1 + max x.val.1 x.val.2 ≠ 0 := by
      have := bounds x
      linarith
    unfold F
    fun_prop (disch := exact hc _)
  · apply Continuous.subtype_mk
    unfold G
    fun_prop (disch := exact hw.ne')

def emptyChart {T : Trace A ∅ k q 1} (H : T.Replacement) (i : Fin 1)
    [IsEmpty (Rim k q)] : T.RimChart H i where
  radius := 1
  support := 1/2
  pos := by norm_num
  small := by norm_num
  domain := halfBox H.width
  half := fun _ hp => hp.2.1
  openHalf := by
    refine ⟨Ioo (-H.width) H.width ×ˢ Iio 1,isOpen_Ioo.prod isOpen_Iio,?_⟩
    ext p
    simp only [halfBox,mem_prod,mem_Ico,mem_inter_iff,mem_Iio,mem_setOf_eq]
    tauto
  change := flatten H.width H.pos
  chart := isEmptyElim
  emb := (IsOpenEmbedding.of_isEmpty _).isEmbedding
  product := fun z => isEmptyElim z.1
  neighborhood := fun z => isEmptyElim z.1
  edge := fun z => isEmptyElim z.1
  collar := ⟨1,one_pos,Subset.rfl⟩
  signed := fun z => isEmptyElim z
  left := isEmptyElim
  right := isEmptyElim
  leftProduct := ⟨IsOpenEmbedding.of_isEmpty _,fun z => isEmptyElim z.1⟩
  rightProduct := ⟨IsOpenEmbedding.of_isEmpty _,fun z => isEmptyElim z.1⟩
  leftFace := fun z => isEmptyElim z.1
  rightWall := fun z => isEmptyElim z.1
  rightFree := fun z => isEmptyElim z.1
  center := fun z => isEmptyElim z.1
  oldChart := fun z => isEmptyElim z.1
  blockChart := fun z => isEmptyElim z.1

/-- Transfer the signed patch, pulling its old half back through the
given cylinder parametrization. Only openness of the placed patch
requires information beyond the plot and embedding laws. -/
theorem signed (i : Fin 1) (z : Wall k q)
    (hz : S.step.glue.old (S.top.map (a.a z)) ∉ S.step.glue.rounding.zone)
    (op : ∀ (U : Set (Wall k q)) (r : ℝ) (j : Band U r → C.W.X),
      IsOpen U → U ⊆ {p | ‖p.2.val‖ < 1} → openProduct (bandPlots U r) (charts C.W.smooth) j → IsOpen (range (E.e ∘ j))) :
    (trace S E h).signedWall i z := by
  obtain ⟨U,r,o,m,p,b,j,l,g,J,L,G,c,d⟩ := S.step.glue.glue z hz
  let e := S.product.1.1.isEmbedding.toHomeomorphOfSurjective S.product.2
  have inv (x) : S.parametrization (e.symm x) = x := e.apply_symm_apply x
  refine ⟨U,r,o,m,p,b,E.e ∘ j,e.symm ∘ l,g,
    ⟨⟨E.emb.comp J.1.isEmbedding,op U r j o b J⟩,?_⟩,
    ⟨e.symm.isOpenEmbedding.comp L.1,?_⟩,G,?_,?_⟩
  · intro y n s f x hx
    exact (J.2 y n s f x hx).trans (E.plots _ n s (j ∘ f) x rfl)
  · intro y n s f x hx
    have eq : S.parametrization ∘ ((e.symm ∘ l) ∘ f) = l ∘ f := funext fun _ => inv _
    have a1 := S.product.1.2 _ n s ((e.symm ∘ l) ∘ f) x rfl
    rw [eq] at a1
    exact (L.2 y n s f x hx).trans a1.symm
  · intro y hy
    refine ⟨S.product.1.1.injective ?_,(c y hy).2⟩
    change S.parametrization (e.symm (l y)) = S.parametrization (a.a y.1.val,1)
    rw [inv,(c y hy).1,Function.comp_apply,S.level]
  · intro y t ht
    refine ⟨?_,fun s hs => congrArg E.e ((d y t ht).2 s hs)⟩
    change E.e (j _) = E.e (S.step.glue.old (S.parametrization (e.symm (l y))))
    rw [inv,(d y t ht).1]

open Quadratic SmoothManifolds.ModelData in
theorem bandOpen {W : Body.{0} (d+1)} {U : Set (Wall k q)} {r : ℝ}
    (dim : k + q = d+1) (o : IsOpen U) (b : U ⊆ {p | ‖p.2.val‖ < 1})
    {j : Band U r → W.X} (emb : IsEmbedding j) : IsOpen (range j) := by
  let D := Quadratic.tube k q 1
  let t : D → ℝ := fun z => ‖z.val.1‖ - r
  have ct : Continuous t := continuous_subtype_val.fst.norm.sub continuous_const
  let B := (Quadratic.project ⁻¹' U : Set D) ∩ t ⁻¹' Ioo (-r) r
  have ob : IsOpen B := (o.preimage continuous_project).inter (isOpen_Ioo.preimage ct)
  let g : B → Band U r := fun z =>
    (⟨Quadratic.project z.val,z.property.1⟩,⟨t z.val,z.property.2⟩)
  have cg : Continuous g :=
    ((continuous_project.comp continuous_subtype_val).subtype_mk _).prodMk
      ((ct.comp continuous_subtype_val).subtype_mk _)
  have ig : Function.Injective g := by
    intro x y e
    have eq : ‖x.val.val.1‖ - r = ‖y.val.val.1‖ - r := congrArg (fun z => z.2.val) e
    exact Subtype.ext (project_inj _ _ (by linarith only [eq])
      (congrArg (fun z => z.1.val) e))
  have sg : Function.Surjective g := by
    rintro ⟨⟨p,hp⟩,⟨s,hs⟩⟩
    have pos : 0 < s + r := by linarith [hs.1]
    have eq : ‖(s+r) • p.1.val‖ = s+r := by
      rw [norm_smul,p.1.property,Real.norm_eq_abs,abs_of_pos pos,mul_one]
    let z : D := ⟨((s+r) • p.1.val,p.2.val),norm_ne_zero_iff.mp (eq.symm ▸ pos.ne'),b hp⟩
    have ep : Quadratic.project z = p := by
      apply Prod.ext
      · apply Subtype.ext
        change ‖(s+r) • p.1.val‖⁻¹ • (s+r) • p.1.val = _
        rw [eq,inv_smul_smul₀ pos.ne']
      · rfl
    have et : t z = s := by change ‖(s+r) • p.1.val‖ - r = s; rw [eq,add_sub_cancel_right]
    exact ⟨⟨z,show Quadratic.project z ∈ U from ep.symm ▸ hp,
      show t z ∈ Ioo (-r) r from et.symm ▸ hs⟩,Prod.ext (Subtype.ext ep) (Subtype.ext et)⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,rfl⟩
  obtain ⟨z,rfl⟩ := sg p
  obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 (j (g z))
  let F := j ∘ g
  have cf := emb.continuous.comp cg
  let v : B → V k × V q := fun x => x.val.val
  have ev : IsOpenEmbedding v :=
    (IsOpen.isOpenEmbedding_subtypeVal Quadratic.openTube).comp ob.isOpenEmbedding_subtypeVal
  let Y := v '' (F ⁻¹' c.source)
  have oy : IsOpen Y := ev.isOpenMap _ (c.open_source.preimage cf)
  let e := ev.isEmbedding.homeomorphImage (F ⁻¹' c.source)
  let l : Y → B := Subtype.val ∘ e.symm
  have hl (x) : F (l x) ∈ c.source := (e.symm x).property
  let H : Y → Euclidean (d+1) := fun x => (c (F (l x))).val
  have ch : Continuous H := continuous_subtype_val.comp
    (c.continuousOn.comp_continuous (cf.comp (continuous_subtype_val.comp e.symm.continuous)) hl)
  have ih : Function.Injective H := fun x y h => e.symm.injective (Subtype.ext
    (ig (emb.injective (c.injOn (hl x) (hl y) (Subtype.ext h)))))
  let a : (V k × V q) ≃ₜ V (d+1) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [V,Module.finrank_prod,dim])).toHomeomorph
  let u : Euclidean (d+1) ≃ₜ V (d+1) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [V,Euclidean])).toHomeomorph
  have op := (P202.InvarianceDomain.invarianceDomain (d+1) (by omega) _
    (a.isOpenMap _ oy) (u ∘ H ∘ (a.image Y).symm)
    (u.continuous.comp (ch.comp (a.image Y).symm.continuous))
    (u.injective.comp (ih.comp (a.image Y).symm.injective))).2.1
  rw [range_comp,(a.image Y).symm.surjective.range_comp] at op
  have hm : (c (j (g z))).val ∈ range H := by
    refine ⟨e ⟨z,hx⟩,?_⟩
    simp [H,l,F]
  have ct' := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  filter_upwards [c.open_source.mem_nhds hx,ct'.preimage_mem_nhds
    ((u.isOpen_image.mp op).mem_nhds hm)] with y hy he
  obtain ⟨x,hx'⟩ := he
  exact ⟨_,c.injOn (hl x) hy (Subtype.ext hx')⟩

theorem placedSigned {W : Body.{0} (d+1)}
    (E : Place (patches W.smooth.smoothStructure.val) C)
    (h : Regular S E) (i : Fin 1) (z : Wall k q)
    (hz : S.step.glue.old (S.top.map (a.a z)) ∉ S.step.glue.rounding.zone) :
    (trace S E h).signedWall i z :=
  signed S E h i z hz fun _ _ _ o b J =>
    bandOpen (W := W) a.dim o b (E.emb.comp J.1.isEmbedding)

theorem added (p : Handle k q) (hz : S.step.glue.block p ∉ S.step.glue.rounding.zone)
    (hp : p ∉ range wall) :
    matchesAt (handlePlots k q) (tests A) (block S E) p := by
  intro n s f x hx
  exact (S.step.glue.added p hz hp n s f x hx).trans
    (E.plots _ n s (S.step.glue.block ∘ f) x rfl)

/-- For an empty rim the remaining data are the two compatible end collars. -/
theorem extremeOfEnds [IsEmpty (Rim k q)]
    (ends : ∀ (W : Body.{0} (d+1)) (E : Place (patches W.smooth.smoothStructure.val) C),
      ∃ P Q : ProductRegion W.X,
        IsEnd (patches W.smooth.smoothStructure.val) ∅ E.low (range E.e) P ∧
        IsEnd (patches W.smooth.smoothStructure.val) ∅ E.high (range E.e) Q ∧
        ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧
        ∀ x ∉ range a.a, ∀ t : I,
          (∃ y : ↥P.base, y.val = cyl S E (x,0) ∧
            ∀ u : I, u.val = r*t.val → P.map (y,t) = cyl S E (x,u)) ∧
          (∃ y : ↥Q.base, y.val = cyl S E (x,1) ∧
            ∀ u : I, u.val = 1-r*t.val → Q.map (y,t) = cyl S E (x,u))) :
    Place.BatchModel (.single S) := by
  intro W E O op sub
  have ha : range a.a ⊆ O := fun x hx => sub fun ⟨_,hy⟩ => hy.1 hx
  obtain ⟨U,ou,au,cl,band⟩ := localTube a O op ha
  obtain ⟨P,Q,hP,hQ,r,hr,sr,ext⟩ := ends W E
  let h := regularExtreme S E
  let T := trace S E h
  let H := replacement S E h
  let R : ∀ i, T.RimChart H i := fun i => emptyChart H i
  have ez (i) : (R i).zone = ∅ := by
    ext x
    exact ⟨fun ⟨p,_⟩ => isEmptyElim p.1,False.elim⟩
  have out (x) : x ∉ S.step.glue.rounding.zone := by rw [emptyZone]; simp
  refine ⟨T,low S E h,high S E h,region S E h,
    { dim := a.dim
      H := H
      rimChart := R
      original := fun z _ hz => original S E z (out _) (hz 0)
      added := fun _ p _ hp => added S E p (out _) hp
      glue := fun i z _ => placedSigned S E h i z (out _)
      tube := fun _ => U
      room := fun _ => ⟨ou,au⟩
      collared := fun _ => band
      apart := fun i j hij => (hij (Subsingleton.elim i j)).elim
      inside := ?_
      localize := ?_
      separate := fun i j hij => (hij (Subsingleton.elim i j)).elim
      start := P
      finish := Q
      bottom := ?_
      top := ?_
      exterior := ⟨r,hr,sr,fun x hx => ext x fun ha => hx (mem_iUnion.mpr ⟨0,au ha⟩)⟩ },
    ?_,exactLabels S E h⟩
  · intro i
    change Disjoint (closure U) (boundary M.smooth)
    rw [M.closed.2]; exact disjoint_empty _
  · intro i z hz
    rw [ez,closure_empty] at hz
    exact False.elim hz
  · rw [show T.low = _ from low S E h,show T.region = _ from region S E h]
    exact hP
  · rw [show T.high = _ from high S E h,show T.region = _ from region S E h]
    exact hQ
  · intro i z hz
    exact ⟨z,cl hz,(bottom S E z).symm⟩

open Filter
open scoped Topology
namespace EndPiece
variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D] {V : Set X}

def valid (A : Atlas X (d+1)) (V : Set X) (j : B × I → X) : Prop :=
  IsEmbedding j ∧ range j ⊆ V ∧
  (∀ y, range j ∈ nhdsWithin (j (y,0)) V) ∧
  ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (f : s → B) (t : s → I) (x : s),
    (tests A s (fun z => j (f z,0)) x ∧ ambient Subtype.val s t x ↔
      tests A s (fun z => j (f z,t z)) x)

theorem realize {j : B × I → X} (h : valid A V j) {Y : Set X}
    (eq : range (fun y => j (y,0)) = Y) :
    ∃ R, IsEnd A ∅ Y V R ∧ ∀ b t, ∃ z : ↥R.base, z.val = j (b,0) ∧
      R.map (z,t) = j (b,t) := by
  let u := (h.1.comp (isEmbedding_graph (continuous_const (y := (0:I))))).toHomeomorph
  let R : ProductRegion X := {
    base := range (fun b => j (b,0))
    map p := j (u.symm p.1,p.2)
    emb := h.1.comp (u.symm.isEmbedding.prodMap IsEmbedding.id)
    zero y := congrArg Subtype.val (u.apply_symm_apply y) }
  have atTime (b : B) (t : I) : R.map (u b,t) = j (b,t) := by
    change j (u.symm (u b),t) = _
    rw [u.symm_apply_apply]
  refine ⟨R,⟨eq,?_,?_,?_,fun _ => Iff.rfl⟩,fun b t => ⟨u b,rfl,atTime b t⟩⟩
  · intro p n s f x _
    have e := h.2.2.2 n s (fun z => u.symm (f z).1) (Prod.snd ∘ f) x
    rw [show (fun z => j (u.symm (f z).1,0)) = Subtype.val ∘ Prod.fst ∘ f from
      funext fun z => congrArg Subtype.val (u.apply_symm_apply (f z).1)] at e
    exact e
  · rintro _ ⟨p,rfl⟩
    exact h.2.1 ⟨(u.symm p.1,p.2),rfl⟩
  rw [← eq]
  rintro _ ⟨b,rfl⟩
  apply mem_of_superset (h.2.2.1 b)
  rintro _ ⟨⟨y,t⟩,rfl⟩
  exact ⟨(u y,t),atTime y t⟩

private theorem changeTest {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    {x : s} {f g : s → X} (e : f =ᶠ[𝓝 x] g) (h : tests A s f x) : tests A s g x := by
  refine ⟨h.1.congr e,fun c hc hg => ?_⟩
  obtain ⟨U,o,m,a,ha,ea⟩ := h.2 c hc (e.eq_of_nhds.symm ▸ hg)
  exact ⟨U,o,m,a,ha,ea.trans (e.mono fun _ he => congrArg c.coord he)⟩

private theorem localPlots {j : B × I → X} {l : D × I → X}
    (h : valid A V j) (el : IsEmbedding l)
    (i : B → D) (oi : IsOpenEmbedding i) (eq : ∀ b t, l (i b,t) = j (b,t))
    {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} (f : s → D) (t : s → I)
    (x : s) (b : B) (hb : f x = i b) :
    (tests A s (fun z => l (f z,0)) x ∧ ambient Subtype.val s t x ↔
      tests A s (fun z => l (f z,t z)) x) := by
  have lift (c : ContinuousAt f x) :
      ∃ g : s → B, ∀ u : s → I, (fun z => l (f z,u z)) =ᶠ[𝓝 x] fun z => j (g z,u z) := by
    letI : Nonempty B := ⟨b⟩
    refine ⟨Function.invFun i ∘ f,fun u => ?_⟩
    filter_upwards [c.preimage_mem_nhds (oi.isOpen_range.mem_nhds ⟨b,hb.symm⟩)] with z hz
    rw [← eq,Function.comp_apply,Function.invFun_eq hz]
  constructor
  · rintro ⟨h0,ht⟩
    have c : ContinuousAt (fun z => (f z,(0:I))) x := el.isInducing.continuousAt_iff.mpr h0.1
    obtain ⟨g,e⟩ := lift c.fst
    exact changeTest (e t).symm ((h.2.2.2 n s g t x).mp ⟨changeTest (e fun _ => 0) h0,ht⟩)
  intro ht
  have c : ContinuousAt (fun z => (f z,t z)) x := el.isInducing.continuousAt_iff.mpr ht.1
  obtain ⟨g,e⟩ := lift c.fst
  obtain ⟨h0,hu⟩ := (h.2.2.2 n s g t x).mpr (changeTest (e t) ht)
  exact ⟨changeTest (e fun _ => 0).symm h0,hu⟩

def combine (j : B × I → X) (l : D × I → X) : (B ⊕ D) × I → X :=
  Sum.elim j l ∘ (Homeomorph.sumProdDistrib)

theorem union {j : B × I → X} {l : D × I → X} (h : valid A V j) (g : valid A V l)
    (sep : Disjoint (closure (range j)) (range l))
    (sep' : Disjoint (range j) (closure (range l))) : valid A V (combine j l) := by
  have emb : IsEmbedding (combine j l) :=
    (h.1.sumElim g.1 sep sep').comp (Homeomorph.sumProdDistrib).isEmbedding
  refine ⟨emb,?_,?_,?_⟩
  · rintro _ ⟨⟨b|d,t⟩,rfl⟩
    · exact h.2.1 ⟨(b,t),rfl⟩
    · exact g.2.1 ⟨(d,t),rfl⟩
  · rintro (b|d)
    · apply mem_of_superset (h.2.2.1 b)
      rintro _ ⟨⟨y,t⟩,rfl⟩
      exact ⟨(.inl y,t),rfl⟩
    · apply mem_of_superset (g.2.2.1 d)
      rintro _ ⟨⟨y,t⟩,rfl⟩
      exact ⟨(.inr y,t),rfl⟩
  intro n s f t x
  cases e : f x with
  | inl b => exact localPlots h emb Sum.inl .inl (fun _ _ => rfl) f t x b e
  | inr y => exact localPlots g emb Sum.inr .inr (fun _ _ => rfl) f t x y e

theorem restrict {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {P : Plots Y} {Q : Plots Z} {j : Y × Z → X} (ej : IsEmbedding j)
    (sub : range j ⊆ V) {b : B → Y} (ob : IsOpenEmbedding b)
    {u : I → Z} (eu : IsEmbedding u) (nu : range u ∈ 𝓝 (u 0))
    (sm : ∀ z, matchesAt (ambient Subtype.val) Q u z)
    (near : ∀ y, range j ∈ nhdsWithin (j (b y,u 0)) V)
    (plots : ∀ y t, matchesAt (pair P Q) (tests A) j (b y,u t)) :
    valid A V (j ∘ Prod.map b u) := by
  refine ⟨ej.comp (ob.isEmbedding.prodMap eu),(range_comp_subset_range _ _).trans sub,?_,?_⟩
  · intro y
    have h : range (j ∘ Prod.map b u) ∈ nhdsWithin (j (b y,u 0)) (range j) := by
      rw [← ej.map_nhds_eq,range_comp]
      apply image_mem_map
      rw [range_prodMap]
      exact prod_mem_nhds (ob.isOpen_range.mem_nhds (mem_range_self y)) nu
    exact nhdsWithin_le_of_mem (near y) h
  intro n s f t x
  have c : ambient Subtype.val s (fun _ => (0:I)) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
  have ht := (sm 0 n s (fun _ => 0) x rfl).mp c
  have e := plots (f x) 0 n s (fun z => (b (f z),u 0)) x rfl
  exact (and_congr (e.symm.trans (and_iff_left ht)) (sm _ n s t x rfl)).trans
    (plots (f x) (t x) n s (fun z => (b (f z),u (t z))) x rfl)

def quarter (t : I) : I :=
  ⟨t.val / 4, by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem quarterPlots (t) : matchesAt (ambient Subtype.val) (ambient Subtype.val) quarter t := by
  intro n s f x _
  constructor
  · rintro ⟨U,ho,hx,g,hg,e⟩
    exact ⟨U,ho,hx,fun y => g y/4,hg.div_const _,
      e.mono fun _ h => congrArg (fun a : ℝ => a/4) h⟩
  rintro ⟨U,ho,hx,g,hg,e⟩
  refine ⟨U,ho,hx,fun y => g y*4,hg.mul contDiffOn_const,e.mono fun y h => ?_⟩
  change g y.val = (f y).val/4 at h
  change g y.val*4 = (f y).val
  linarith

theorem quarterEmb : IsEmbedding quarter := by
  have h : Continuous quarter := by unfold quarter; fun_prop
  exact (h.isClosedEmbedding fun x y e => Subtype.ext (by
    have he : x.val/4 = y.val/4 := congrArg Subtype.val e
    linarith)).isEmbedding

theorem quarterNear : range quarter ∈ 𝓝 (quarter 0) := by
  have o : IsOpen {u : I | u.val < 1/4} := isOpen_lt continuous_subtype_val continuous_const
  apply mem_of_superset (o.mem_nhds (show quarter 0 ∈ _ by simp [quarter]))
  intro t ht
  change t.val < 1/4 at ht
  exact ⟨⟨4*t.val,by constructor <;> linarith [t.property.1]⟩,
    Subtype.ext (show 4*t.val/4 = t.val by ring)⟩

def backwards := unitInterval.symm ∘ quarter

theorem backPlots (t) : matchesAt (ambient Subtype.val) (ambient Subtype.val) backwards t := by
  intro n s f x hx
  refine (quarterPlots t n s f x hx).trans ⟨ProductRegion.symm_plot,fun v => ?_⟩
  simpa [backwards,Function.comp_def] using ProductRegion.symm_plot v

theorem backNear : range backwards ∈ 𝓝 (backwards 0) := by
  rw [backwards,range_comp]
  exact unitInterval.symmHomeomorph.isOpenMap.image_mem_nhds quarterNear

end EndPiece
open EndPiece
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

theorem cylinderEmb : IsEmbedding (cyl S E) :=
  E.emb.comp (S.step.glue.oldEmb.comp S.product.1.1.isEmbedding)

theorem cover : range E.e = range (cyl S E) ∪ range (block S E) := by
  refine Subset.antisymm ?_ (union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _))
  rintro _ ⟨x,rfl⟩
  obtain ⟨z|p,rfl⟩ := S.step.glue.quotientMap.surjective x
  · obtain ⟨y,rfl⟩ := S.product.2 z
    exact Or.inl ⟨y,rfl⟩
  exact Or.inr ⟨p,rfl⟩

theorem nearCylinder [T2Space X] (p : M.X × I) (hp : ∀ w, p ≠ (a.a w,1)) :
    range (cyl S E) ∈ 𝓝[range E.e] (cyl S E p) := by
  have cl := (isCompact_range (E.emb.comp S.step.glue.blockEmb).continuous).isClosed
  have out : cyl S E p ∉ range (block S E) := by
    rintro ⟨z,e⟩
    obtain ⟨w,hw,_⟩ := (meet S E p z).mp e.symm
    exact hp w hw
  rw [cover S E]
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
    (cl.isOpen_compl.mem_nhds out)) self_mem_nhdsWithin)
    (fun _ h => h.2.resolve_right h.1)

variable [IsEmpty (Rim k q)]

def lowerMap := cyl S E ∘ Prod.map id quarter

theorem lowerValid [T2Space X] : valid A (range E.e) (lowerMap S E) := by
  have lt (t : I) : quarter t ≠ 1 := by
    intro e
    have : t.val/4 = 1 := congrArg Subtype.val e
    linarith [t.property.2]
  refine EndPiece.restrict (P := charts M.smooth) (cylinderEmb S E)
    (range_comp_subset_range _ _) .id quarterEmb quarterNear quarterPlots ?_ ?_
  · exact fun x => nearCylinder S E _ fun _ e => lt 0 (congrArg Prod.snd e)
  exact fun x t => original S E _ (by rw [emptyZone]; simp) fun _ e => lt t (congrArg Prod.snd e)

theorem outside (y : SurgeryData.complement a) : y.val ∉ range a.a := by
  rintro ⟨w,e⟩
  refine y.property ⟨w,?_,e⟩
  exact lt_of_le_of_ne w.2.property fun he =>
    isEmptyElim (show Rim k q from (w.1,⟨w.2.val,he⟩))

def retainedMap := cyl S E ∘ Prod.map (Subtype.val : SurgeryData.complement a → M.X) backwards

theorem retainedValid [T2Space X] : valid A (range E.e) (retainedMap S E) := by
  letI : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  have op : IsOpen (SurgeryData.complement a) := by
    have eq : SurgeryData.complement a = (range a.a)ᶜ := by
      ext x
      exact ⟨fun h => outside (a := a) ⟨x,h⟩,fun h hy => h (image_subset_range _ _ hy)⟩
    rw [eq]
    exact (isCompact_range a.emb.continuous).isClosed.isOpen_compl
  refine EndPiece.restrict (P := charts M.smooth) (cylinderEmb S E)
    (range_comp_subset_range _ _) op.isOpenEmbedding_subtypeVal
    (unitInterval.symmHomeomorph.isEmbedding.comp quarterEmb) backNear backPlots ?_ ?_
  · exact fun x => nearCylinder S E _ fun w e => outside x ⟨w,(congrArg Prod.fst e).symm⟩
  exact fun x t => regularExtreme S E _ (outside x)


theorem insertOpen : IsOpenEmbedding S.step.endMap.insert := by
  letI : T2Space N.X := N.smooth.topologicalManifold.hausdorff
  let R := S.step.endMap
  have eq : range R.insert = (range R.keep)ᶜ := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩ ⟨x,e⟩
      obtain ⟨z,_⟩ := (R.meet x w).mp e
      exact isEmptyElim z
    intro h
    obtain ⟨x|w,rfl⟩ := R.quotientMap.surjective y
    · exact (h ⟨x,rfl⟩).elim
    exact ⟨w,rfl⟩
  exact ⟨R.inserted,eq.symm ▸ (isCompact_range R.kept.continuous).isClosed.isOpen_compl⟩

open Ends
variable {r : ℝ}

def insertedMap (hr : r ∈ Ioo 0 S.collars.right.width) :=
  (E.e ∘ S.collars.right.j) ∘ Prod.map S.step.endMap.insert (time S.collars.right hr)

theorem insertedZero (hr : r ∈ Ioo 0 S.collars.right.width) (w) :
    insertedMap S E hr (w,0) = E.e (C.outgoing.map (S.step.endMap.insert w)) := by
  let J := S.collars.right
  change E.e (J.j (_,time J hr 0)) = _
  rw [show time J hr 0 = ⟨0,le_rfl,J.pos⟩ from Subtype.ext (mul_zero _),J.base]

theorem insertedValid (hr : r ∈ Ioo 0 S.collars.right.width) :
    valid A (range E.e) (insertedMap S E hr) := by
  let J := S.collars.right
  have near : range (time J hr) ∈ 𝓝 (time J hr 0) := by
    have op : IsOpen {t : Ico (0:ℝ) J.width | t.val < r} :=
      isOpen_lt continuous_subtype_val continuous_const
    refine mem_of_superset (op.mem_nhds (show time J hr 0 ∈ _ by
      change r*0 < r; rw [mul_zero]; exact hr.1)) ?_
    intro t ht
    exact ⟨⟨t.val/r,div_nonneg t.property.1 hr.1.le,(div_le_one hr.1).mpr
      (show t.val < r from ht).le⟩,Subtype.ext (mul_div_cancel₀ _ hr.1.ne')⟩
  refine EndPiece.restrict (P := charts N.smooth) (E.emb.comp J.product.1.isEmbedding)
    (range_comp_subset_range _ _) (insertOpen S) (time_emb J hr) near (time_smooth J hr) ?_ ?_
  · intro w
    rw [Function.comp_apply,← E.emb.map_nhds_eq,range_comp]
    exact image_mem_map (J.product.1.isOpenMap.range_mem_nhds _)
  intro w t n s f x hx
  exact (J.product.2 _ n s f x hx).trans (E.plots _ n s (J.j ∘ f) x rfl)

theorem piecesApart [T2Space X] (hr : r ∈ Ioo 0 S.collars.right.width) :
    Disjoint (range (retainedMap S E)) (range (insertedMap S E hr)) := by
  by_cases ne : Nonempty (Wall q k)
  · letI := M.closed.1
    have no (w : Wall k q) : False := isEmptyElim (show Rim k q from (w.1,ne.some.1))
    have apart : Disjoint (range (cyl S E)) (range (block S E)) := by
      apply disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ ⟨z,e⟩
      obtain ⟨w,_⟩ := (meet S E p z).mp e.symm
      exact no w
    apply apart.mono (range_comp_subset_range _ _)
    rintro _ ⟨⟨w,t⟩,rfl⟩
    let g : I → X := fun u => insertedMap S E hr (w,u)
    have cg : Continuous g := (insertedValid S E hr).1.continuous.comp
      (continuous_const.prodMk continuous_id)
    have cl : IsClopen (g ⁻¹' range (block S E)) := by
      refine ⟨(isCompact_range (E.emb.comp S.step.glue.blockEmb).continuous).isClosed.preimage cg,?_⟩
      have eq : g ⁻¹' range (block S E) = g ⁻¹' (range (cyl S E))ᶜ := by
        ext u
        have hu : g u ∈ range E.e := (insertedValid S E hr).2.1 ⟨(w,u),rfl⟩
        rw [cover S E] at hu
        exact ⟨fun h => disjoint_right.mp apart h,fun h => hu.resolve_left h⟩
      rw [eq]
      exact (isCompact_range (cylinderEmb S E).continuous).isClosed.isOpen_compl.preimage cg
    have zero : g 0 ∈ range (block S E) :=
      ⟨_,((insertedZero S E hr w).trans (newFace S E w)).symm⟩
    exact (show t ∈ g ⁻¹' range (block S E) by rw [cl.eq_univ ⟨0,zero⟩]; trivial)
  apply disjoint_left.mpr
  rintro _ _ ⟨p,_⟩
  exact ne ⟨p.1⟩


theorem retainedZero (x) :
    retainedMap S E (x,0) = E.e (C.outgoing.map (S.step.endMap.keep x)) := by
  change cyl S E (x.val,backwards 0) = _
  rw [show EndPiece.backwards 0 = 1 from Subtype.ext (show (1:ℝ)-0/4 = 1 by norm_num),old]

theorem extreme : Place.BatchModel (.single S) := by
  apply extremeOfEnds S
  intro W E
  letI : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  have low0 (x) : lowerMap S E (x,0) = E.e (C.incoming.map x) := by
    change cyl S E (x,quarter 0) = _
    rw [show quarter 0 = 0 from Subtype.ext (zero_div _),bottom]
  obtain ⟨P,hP,p⟩ := EndPiece.realize (lowerValid S E) (Y := E.low)
    (congrArg range (funext low0))
  obtain ⟨r,hr⟩ := exists_between S.collars.right.pos
  have h := retainedValid S E
  have g := insertedValid S E (r := r) hr
  have apart := piecesApart S E (r := r) hr
  have c := EndPiece.union h g
    (by rw [(isCompact_range h.1.continuous).isClosed.closure_eq]; exact apart)
    (by rw [(isCompact_range g.1.continuous).isClosed.closure_eq]; exact apart)
  have eq : range (fun y => combine (retainedMap S E) (insertedMap S E (r := r) hr) (y,0)) =
      E.high := by
    ext x
    constructor
    · rintro ⟨y|w,rfl⟩
      · exact ⟨_,(retainedZero S E y).symm⟩
      exact ⟨_,(insertedZero S E hr w).symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨z|w,rfl⟩ := S.step.endMap.quotientMap.surjective y
    · exact ⟨.inl z,retainedZero S E z⟩
    exact ⟨.inr w,insertedZero S E hr w⟩
  obtain ⟨Q,hQ,q⟩ := EndPiece.realize c eq
  refine ⟨P,Q,hP,hQ,1/4,by norm_num,by norm_num,?_⟩
  intro x hx t
  let y : SurgeryData.complement a := ⟨x,fun h => hx (image_subset_range _ _ h)⟩
  obtain ⟨v,hv,ev⟩ := p x t
  obtain ⟨w,hw,ew⟩ := q (.inl y) t
  refine ⟨⟨v,hv.trans ((low0 x).trans (bottom S E x).symm),?_⟩,
    ⟨w,hw.trans ((retainedZero S E y).trans (old S E y)),?_⟩⟩
  · intro u hu
    exact ev.trans (congrArg (fun z => cyl S E (x,z))
      (show quarter t = u from Subtype.ext (show t.val/4 = u.val by linarith)))
  intro u hu
  exact ew.trans (congrArg (fun z => cyl S E (x,z))
    (show backwards t = u from Subtype.ext (show 1-t.val/4 = u.val by linarith)))


end Single
namespace Single
open Stages
variable {d k q : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
  {a : SurgeryData.Framing M k q} (S : SurgeryData.Trace a C)

private theorem noUnit (v : Sphere 0) : False := by
  have hv := v.property
  rw [Subsingleton.elim v.val 0,norm_zero] at hv
  exact zero_ne_one hv

theorem extremeIndices (h : k = 0 ∨ q = 0) : Place.BatchModel (.single S) := by
  letI : IsEmpty (Rim k q) := by
    rcases h with rfl|rfl
    · exact ⟨fun w => noUnit w.1⟩
    exact ⟨fun w => noUnit w.2⟩
  exact extreme S

open RelativeTrace.Graph Filter EndPiece
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} (E : Place A C)

/-- A uniform strip avoids the closed support of the given rounding. -/
theorem clearStrip :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧ ∀ x (t : I), t.val ≤ b →
      S.step.glue.old (S.parametrization (x,t)) ∉ closure S.step.glue.rounding.zone := by
  letI := M.closed.1
  let F := S.step.glue.old ∘ S.parametrization
  have cf : Continuous F := S.step.glue.oldEmb.continuous.comp S.product.1.1.continuous
  obtain ⟨U,V,_,ov,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := M.X)) (isCompact_singleton (x := (0:I)))
    ((isClosed_closure (s := S.step.glue.rounding.zone)).isOpen_compl.preimage cf)
    (by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      subst t
      exact fun h => bottom_outside S x (closure_zone_subset _ h))
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp ov 0 (hv (mem_singleton _))
  obtain ⟨b,hb,lt⟩ := exists_between (lt_min he (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨b,hb,(lt_min_iff.mp lt).2,fun x t ht => sub (a := (x,t)) ⟨hu (mem_univ _),ball ?_⟩⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = 0 from rfl,sub_zero,
    abs_of_nonneg t.property.1]
  exact ht.trans_lt (lt_min_iff.mp lt).1

def scale {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : I) : I :=
  ⟨r*t.val,mul_nonneg hr.1.le t.property.1,
    (mul_le_of_le_one_right hr.1.le t.property.2).trans hr.2.le⟩

theorem scalePlots {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (scale hr) t := by
  intro n s f x _
  constructor
  · rintro ⟨U,o,m,g,hg,e⟩
    exact ⟨U,o,m,fun y => r*g y,contDiffOn_const.mul hg,
      e.mono fun _ h => congrArg (fun z => r*z) h⟩
  rintro ⟨U,o,m,g,hg,e⟩
  refine ⟨U,o,m,fun y => g y/r,hg.div_const _,e.mono fun y h => ?_⟩
  change g y.val = r*(f y).val at h
  change g y.val/r = (f y).val
  rw [h,mul_div_cancel_left₀ _ hr.1.ne']

theorem incomingCollar [T2Space X] :
    ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧ ∀ r : ℝ, 0 < r → r ≤ b →
    ∃ P, IsEnd A ∅ E.low (range E.e) P ∧
      ∀ x t, ∃ y : ↥P.base, y.val = cyl S E (x,0) ∧
        ∀ u : I, u.val = r*(t : I).val → P.map (y,t) = cyl S E (x,u) := by
  obtain ⟨b,hb,bs,out⟩ := clearStrip S
  refine ⟨b,hb,bs,?_⟩
  intro r rp rb
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨rp,by linarith⟩
  have emb : IsEmbedding (scale hr) := by
    have c : Continuous (scale hr) := by unfold scale; fun_prop
    exact (c.isClosedEmbedding fun x y h => Subtype.ext (mul_left_cancel₀ rp.ne'
      (show r*x.val = r*y.val from congrArg Subtype.val h))).isEmbedding
  have z : scale hr 0 = 0 := Subtype.ext (mul_zero _)
  have near : range (scale hr) ∈ 𝓝 (scale hr 0) := by
    rw [z]
    have op : IsOpen {t : I | t.val < r} := isOpen_lt continuous_subtype_val continuous_const
    refine mem_of_superset (op.mem_nhds (show (0:I) ∈ _ from rp)) ?_
    intro t ht
    exact ⟨⟨t.val/r,div_nonneg t.property.1 rp.le,(div_le_one rp).mpr
      (show t.val < r from ht).le⟩,Subtype.ext (mul_div_cancel₀ _ rp.ne')⟩
  have lt (t : I) : (scale hr t).val ≤ b :=
    (mul_le_of_le_one_right rp.le t.property.2).trans rb
  have ne (t : I) : scale hr t ≠ 1 := by
    intro h
    have e : (scale hr t).val = 1 := congrArg Subtype.val h
    linarith [lt t]
  have h := EndPiece.restrict (A := A) (P := charts M.smooth) (cylinderEmb S E)
    (range_comp_subset_range _ _) IsOpenEmbedding.id emb near (scalePlots hr)
    (fun x => nearCylinder S E _ fun _ e => ne 0 (congrArg Prod.snd e))
    (fun x t => original S E _ (fun e => out x _ (lt t) (subset_closure e))
      fun _ e => ne t (congrArg Prod.snd e))
  obtain ⟨P,p,atTime⟩ := EndPiece.realize h (Y := E.low)
    (congrArg range (funext fun x => show cyl S E (x,scale hr 0) = E.e (C.incoming.map x)
      by rw [z,bottom]))
  refine ⟨P,p,?_⟩
  intro x t
  obtain ⟨y,hy,eq⟩ := atTime x t
  exact ⟨y,hy.trans (congrArg (fun v => cyl S E (x,v)) z),fun u hu =>
    eq.trans (congrArg (fun v => cyl S E (x,v)) (show scale hr t = u from Subtype.ext hu.symm))⟩

namespace Contraction
attribute [local instance] Surgery.Radial.ballCompact

def toward (c : Disk k) (t : I) (x : Disk k) : Disk k :=
  ⟨t.val • x.val + (1-t.val) • c.val,by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg t.property.1,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    linarith [mul_le_of_le_one_right t.property.1 x.property,
      mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) c.property]⟩

theorem emb (c : Disk k) {t : I} (ht : 0 < t.val) : IsEmbedding (toward c t) := by
  have ct : Continuous (toward c t) := by unfold toward; fun_prop
  apply IsClosedEmbedding.isEmbedding
  apply ct.isClosedEmbedding
  intro x y e
  exact Subtype.ext (smul_right_injective (V k) ht.ne'
    (add_right_cancel (show t.val • x.val + (1-t.val) • c.val =
      t.val • y.val + (1-t.val) • c.val from congrArg Subtype.val e)))

def zoom (c : Handle k q) (p : I × Handle k q) : Handle k q :=
  (toward c.1 p.1 p.2.1,toward c.2 p.1 p.2.2)

theorem cont (c : Handle k q) : Continuous (zoom c) := by
  unfold zoom toward
  fun_prop

theorem slide (c : Handle k q) {t : I} (ht : 0 < t.val)
    {U : Set X} {j : Handle k q → X} (ej : IsEmbedding j) (sub : range j ⊆ U) :
    Labels.moves U j (fun x => j (zoom c (t,x))) := by
  let r (v : I) : I := ⟨1-v.val*(1-t.val),by
    have l := mul_nonneg v.property.1 (sub_nonneg.mpr t.property.2)
    have h := mul_le_of_le_one_left (sub_nonneg.mpr t.property.2) v.property.2
    constructor <;> linarith⟩
  have pos (v : I) : 0 < (r v).val := by
    change 0 < 1-v.val*(1-t.val)
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr t.property.2) v.property.2]
  have cr : Continuous r := by unfold r; fun_prop
  refine ⟨j ∘ zoom c ∘ Prod.map r id,
    ej.continuous.comp ((cont c).comp (cr.prodMap continuous_id)),
    (range_comp_subset_range _ _).trans sub,
    fun v => ej.comp ((emb c.1 (pos v)).prodMap (emb c.2 (pos v))),?_⟩
  intro x
  simp [zoom,toward,r,Prod.ext_iff,Subtype.ext_iff]

/-- The comparison need only preserve a germ of the same parametrized disk. -/
theorem motion {U : Set X} {j l : Handle k q → X} (ej : IsEmbedding j) (el : IsEmbedding l)
    (sj : range j ⊆ U) (sl : range l ⊆ U) (c : Handle k q)
    (eq : j =ᶠ[𝓝 c] l) : Labels.moves U j l := by
  obtain ⟨O,sub,op,mc⟩ := mem_nhds_iff.mp eq
  obtain ⟨B,D,ob,_,hb,hd,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:I))) (isCompact_univ (X := Handle k q))
    (op.preimage (cont c)) (by
      rintro ⟨u,x⟩ ⟨hu,_⟩
      change u = 0 at hu
      subst u
      change zoom c (0,x) ∈ O
      simpa [zoom,toward] using mc)
  obtain ⟨ε,he,e⟩ := Metric.isOpen_iff.mp ob 0 (hb (mem_singleton _))
  obtain ⟨v,hv,lt⟩ := exists_between (lt_min he zero_lt_one)
  let t : I := ⟨v,hv.le,(lt_min_iff.mp lt).2.le⟩
  have mt : t ∈ B := e (by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = 0 from rfl,
      sub_zero,abs_of_nonneg t.property.1]
    exact (lt_min_iff.mp lt).1)
  have same : (fun x => j (zoom c (t,x))) = fun x => l (zoom c (t,x)) :=
    funext fun x => sub (h (a := (t,x)) ⟨mt,hd (mem_univ x)⟩)
  have m := slide c (t := t) hv ej sj
  rw [same] at m
  exact m.trans (slide c (t := t) hv el sl).symm
end Contraction

theorem untouchedBlock (R : Rounding S.step.glue.toPushout) :
    ∃ c : Handle k q, S.step.glue.block c ∉ closure R.zone := by
  cases isEmpty_or_nonempty (Rim k q) with
  | inl e =>
    have ez : R.zone = ∅ := by
      ext x
      exact ⟨fun ⟨p,_⟩ => isEmptyElim p.1,False.elim⟩
    exact ⟨(⟨0,by simp⟩,⟨0,by simp⟩),by rw [ez,closure_empty]; simp⟩
  | inr e =>
    obtain ⟨t,ht,lt⟩ := exists_between R.small
    have pos := R.pos.trans ht
    let p : quadrant R.radius := ⟨(0,t),⟨by simpa using pos.trans lt,
      by simpa [abs_of_pos pos] using lt⟩,le_rfl,pos.le⟩
    let v : angle R.radius := ⟨p.val,p.property.1,Or.inr p.property.2.2⟩
    refine ⟨R.right (e.some,p),fun h => ?_⟩
    obtain ⟨z,u,hu,eq⟩ := closure_zone_bound R h
    have he : R.chart (z,R.change u) = R.chart (e.some,R.change v) :=
      eq.trans (R.blockChart (e.some,p))
    have uv : u = v := R.change.injective (congrArg Prod.snd (R.product.1.injective he))
    rw [uv,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hu
    exact ht.not_ge ((le_abs_self t).trans (max_le_iff.mp hu).2)

theorem blockMotion (R : Rounding S.step.glue.toPushout)
    {j : Handle k q → C.W.X} (ej : IsEmbedding j)
    (same : ∀ x, S.step.glue.block x ∉ R.zone → S.step.glue.block x = j x) :
    Labels.moves (range E.e) (block S E) (E.e ∘ j) := by
  obtain ⟨c,hc⟩ := untouchedBlock S R
  refine Contraction.motion (E.emb.comp S.step.glue.blockEmb) (E.emb.comp ej)
    (range_comp_subset_range _ _) (range_comp_subset_range _ _) c ?_
  filter_upwards [S.step.glue.blockEmb.continuous.continuousAt.preimage_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds hc)] with x hx
  exact congrArg E.e (same x (fun h => hx (subset_closure h)))

/-- A modified presentation can be used for the same label provided it
keeps the exact two replacement maps and the disk motion. -/
theorem transfer (T : SurgeryData.Trace a C)
    (hk : S.step.endMap.keep = T.step.endMap.keep)
    (hi : S.step.endMap.insert = T.step.endMap.insert)
    (motion : Labels.moves univ S.step.glue.block T.step.glue.block)
    (model : Place.BatchModel (.single T)) : Place.BatchModel (.single S) := by
  intro W E O op sub
  have rel : exterior S.step.endMap = exterior T.step.endMap := by
    unfold exterior
    rw [hi,hk]
  rw [rel] at sub
  obtain ⟨D,low,high,reg,H,tube,lo,up,rl,rh,sl,sh,ext,b,ord,mark⟩ := model W E O op sub
  refine ⟨D,low,high,reg,H,tube,lo,up,rl,rh,sl,sh,rel.symm ▸ ext,
    fun _ => ⟨fun w x => a.a w = x,fun w y => S.step.endMap.insert w = y,block S E⟩,
    by rw [List.ofFn_succ,List.ofFn_zero]; rfl,?_⟩
  intro i
  have eq : b i = ⟨fun w x => a.a w = x,fun w y => T.step.endMap.insert w = y,block T E⟩ := by
    rw [Subsingleton.elim i 0]
    rw [List.ofFn_succ,List.ofFn_zero] at ord
    exact (List.cons.inj ord).1
  have m := mark i
  rw [eq] at m
  refine ⟨(motion.post E.emb).trans m.1,m.2.1,?_⟩
  intro w y
  change S.step.endMap.insert w = y ↔ _
  rw [hi]
  exact m.2.2 w y


attribute [local instance] Surgery.Radial.sphereCompact

/-- A uniform bound on sharp plane coordinates for any requested tube. -/
theorem leftRoom (U : Set M.X) (op : IsOpen U) (ha : range a.a ⊆ U) :
    ∃ b : ℝ, 0 < b ∧ ∀ z (p : leftHalf S.step.glue.rounding.radius),
      ‖p.val‖ < b → ∀ x, S.step.glue.rounding.left (z,p) = S.parametrization x →
      x.1 ∈ U := by
  let R := S.step.glue.rounding
  have pos := R.pos.trans R.small
  have zero : (0:Plane) ∈ square R.radius := by
    exact ⟨by simpa using pos,by simpa using pos⟩
  let o : leftHalf R.radius := ⟨0,zero,le_rfl⟩
  have center (z) : R.left (z,o) = S.parametrization (a.a (rim z),1) := by
    let q : quadrant R.radius := ⟨0,zero,le_rfl,le_rfl⟩
    apply S.step.glue.oldEmb.injective
    have eq : S.step.glue.old (R.left (z,o)) = S.step.glue.block (R.right (z,q)) :=
      (R.oldChart (z,o)).trans (R.blockChart (z,q)).symm
    rw [eq]
    exact ((S.step.glue.meet _ _).mpr
      ⟨rim z,S.level _, (R.center (z,q) rfl).symm⟩).symm
  have opened := S.product.1.1.isOpenMap _ (op.preimage (continuous_fst (Y := I)))
  obtain ⟨B,D,_,od,hb,hd,h⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim k q)) (isCompact_singleton (x := o))
    (opened.preimage R.leftProduct.1.continuous) (by
      rintro ⟨z,p⟩ ⟨_,hp⟩
      change p = o at hp
      subst p
      exact ⟨_,ha (mem_range_self _),(center z).symm⟩)
  obtain ⟨b,hb',sub⟩ := Metric.isOpen_iff.mp od o (hd (mem_singleton _))
  refine ⟨b,hb',?_⟩
  intro z p hp x eq
  have m : p ∈ D := sub (by
    rw [Metric.mem_ball,Subtype.dist_eq,show o.val = 0 from rfl,dist_zero_right]
    exact hp)
  obtain ⟨y,hy,e⟩ := h (a := (z,p)) ⟨hb (mem_univ _),m⟩
  exact S.product.1.1.injective (e.trans eq) ▸ hy

theorem zoneLeft (x : M.X × I)
    (hx : S.step.glue.old (S.parametrization x) ∈ closure S.step.glue.rounding.zone) :
    ∃ z, ∃ (p : leftHalf S.step.glue.rounding.radius),
      ‖p.val‖ ≤ S.step.glue.rounding.support ∧
      S.step.glue.rounding.left (z,p) = S.parametrization x := by
  let R := S.step.glue.rounding
  obtain ⟨z,p,hp,e⟩ := closure_zone_bound R hx
  obtain ⟨⟨w,u⟩,hu⟩ := old_in_chart R _ ⟨_,e⟩
  let v : angle R.radius := ⟨u.val,u.property.1,Or.inl u.property.2⟩
  have eq : R.chart (z,R.change p) = R.chart (w,R.change v) :=
    e.trans ((congrArg S.step.glue.old hu.symm).trans (R.oldChart (w,u)))
  have ev : p = v := R.change.injective (congrArg Prod.snd (R.product.1.injective eq))
  rw [ev] at hp
  exact ⟨w,u,hp,hu⟩




namespace Straighten
open scoped ContDiff
open Surgery
variable {n : ℕ} {B Y : Body.{0} n} {i : Wall k q → B.X}
  {P : Pushout B Y i} (R : Rounding P)

def shear : Plane ≃ₜ Plane where
  toFun p := (p.1-p.2,p.1+p.2-R.graph (p.1-p.2))
  invFun p := slice p.1 (p.2 + R.graph p.1)
  left_inv p := by
    dsimp only
    rw [sub_add_cancel]
    exact sumDiff.symm_apply_apply p
  right_inv p := by
    have e : (slice p.1 (p.2+R.graph p.1)).1 - (slice p.1 (p.2+R.graph p.1)).2 = p.1 :=
      congrArg Prod.fst (sumDiff.apply_symm_apply (p.1,p.2+R.graph p.1))
    have h : (slice p.1 (p.2+R.graph p.1)).1 + (slice p.1 (p.2+R.graph p.1)).2 =
        p.2+R.graph p.1 := congrArg Prod.snd (sumDiff.apply_symm_apply (p.1,p.2+R.graph p.1))
    exact Prod.ext e (by dsimp only; rw [e,h,add_sub_cancel_right])
  continuous_toFun := by have := R.smooth.continuous; fun_prop
  continuous_invFun := by have := R.smooth.continuous; unfold slice; fun_prop

def flat := shear R '' R.domain

theorem flatEq : flat R = (shear R).symm ⁻¹' square R.radius ∩ {p | 0 ≤ p.2} := by
  ext p
  obtain ⟨p,rfl⟩ := (shear R).surjective p
  rw [flat,(shear R).injective.mem_set_image,mem_inter_iff,mem_preimage,
    (shear R).symm_apply_apply,R.shape]
  exact and_congr_right fun _ => sub_nonneg.symm

def coord : R.domain ≃ₜ flat R := (shear R).image R.domain
def band := (Homeomorph.refl (Rim k q)).prodCongr (coord R)
def chart := R.chart ∘ (band R).symm

theorem smoothChart (z) : matchesAt (seamPlots k q (flat R)) (charts Y.smooth) (chart R) z := by
  intro m s f x _
  let l := (band R).symm ∘ f
  refine Iff.trans ?_ (R.product.2 _ m s l x rfl)
  have := R.smooth
  constructor
  · intro h
    let j := fun t : V k × V q × Plane =>
      (t.1,t.2.1,(shear R).symm t.2.2)
    have d : ContDiff ℝ ∞ j := by
      change ContDiff ℝ ∞ (fun t : V k × V q × Plane =>
        (t.1,t.2.1,slice t.2.2.1 (t.2.2.2+R.graph t.2.2.1)))
      unfold slice
      fun_prop
    exact Radial.ambient_comp h isOpen_univ (mem_univ _) d.contDiffOn
  intro h
  let j := fun t : V k × V q × Plane => (t.1,t.2.1,shear R t.2.2)
  have d : ContDiff ℝ ∞ j := by
    change ContDiff ℝ ∞ (fun t : V k × V q × Plane =>
      (t.1,t.2.1,t.2.2.1-t.2.2.2,t.2.2.1+t.2.2.2-R.graph (t.2.2.1-t.2.2.2)))
    fun_prop
  obtain ⟨U,o,m,G,c,e⟩ := Radial.ambient_comp h isOpen_univ (mem_univ _) d.contDiffOn
  refine ⟨U,o,m,G,c,e.trans (Eventually.of_forall fun y => ?_)⟩
  exact Prod.ext rfl (Prod.ext rfl ((shear R).apply_symm_apply (f y).2.val))

def centered : Prop := ∀ p : angle R.radius, (R.change p).val.1 - (R.change p).val.2 =
    p.val.1 - p.val.2

theorem edgeValue (h : centered R) (p : Edge k q R.radius) :
    shear R (R.change (sharp R p.2.val (abs_lt.mpr p.2.property))).val = (p.2.val,0) := by
  have hb : boundaryCoord R p.2.val = p.2.val := by
    rw [boundaryCoord,dif_pos (abs_lt.mpr p.2.property)]
    exact (h _).trans (congrArg Prod.fst (sumDiff.apply_symm_apply (p.2.val,-|p.2.val|)))
  rw [boundary_image,hb]
  apply (shear R).symm.injective
  rw [Homeomorph.symm_apply_apply]
  change _ = slice p.2.val (0 + R.graph p.2.val)
  rw [zero_add]

theorem flatEdge {δ : ℝ} (φ : RoundCompare.Profile δ) (hg : R.graph = fun w => -φ.f w)
    {p : flat R} (hz : p.val.2 = 0) : |p.val.1| < R.radius := by
  have m := p.property
  have mm := (congrArg (fun D : Set Plane => p.val ∈ D) (flatEq R)).mp m
  have h : slice p.val.1 (p.val.2 + R.graph p.val.1) ∈ square R.radius := mm.1
  rw [squareIff,hz,zero_add,hg,abs_neg] at h
  linarith [(φ.bounds p.val.1).1,le_abs_self (φ.f p.val.1)]

theorem flatCollar {δ : ℝ} (φ : RoundCompare.Profile δ) (hg : R.graph = fun w => -φ.f w)
    (lt : 3*δ < R.radius) :
    Ioo (-δ) δ ×ˢ Ico 0 δ ⊆ flat R := by
  rintro ⟨w,s⟩ ⟨hw,hs⟩
  change w ∈ Ioo (-δ) δ at hw
  change s ∈ Ico (0:ℝ) δ at hs
  rw [flatEq]
  refine ⟨show slice w (s+R.graph w) ∈ square R.radius from ?_,hs.1⟩
  rw [squareIff,hg]
  have l := abs_lt.mpr hw
  have n : 0 ≤ φ.f w := (abs_nonneg _).trans (φ.bounds w).1
  have m := abs_add_le s (-φ.f w)
  rw [abs_of_nonneg hs.1,abs_neg,abs_of_nonneg n] at m
  linarith [hs.1,hs.2,(φ.bounds w).2]

theorem onEdge (h : centered R) (p : Edge k q R.radius)
    (u : flat R) (e : u.val = (p.2.val,0)) : chart R (p.1,u) = edge R p := by
  apply congrArg R.chart
  refine Prod.ext rfl ?_
  apply (coord R).injective
  exact ((coord R).apply_symm_apply u).trans (Subtype.ext (e.trans (edgeValue R h p).symm))

end Straighten
open Straighten
theorem seamData (h : centered S.step.glue.rounding)
    {δ : ℝ} (lt : δ < S.step.glue.rounding.radius) :
    ∃ j : Edge k q δ → N.X,
      openProduct (edgePlots k q δ) (charts N.smooth) j ∧
      (∀ p, p.2.val = 0 → j p = S.step.endMap.insert (rim p.1.swap)) ∧
      (∀ p, (j p ∈ range S.step.endMap.keep ↔ 0 ≤ p.2.val) ∧
        (j p ∈ range S.step.endMap.insert ↔ p.2.val ≤ 0)) ∧
      ∀ p (u : flat S.step.glue.rounding), u.val = (p.2.val,0) →
        chart S.step.glue.rounding (p.1,u) = C.outgoing.map (j p) := by
  let R := S.step.glue.rounding
  obtain ⟨j,ej,hj,c,side⟩ := edge_seam S
  have sub : Ioo (-δ) δ ⊆ Ioo (-R.radius) R.radius :=
    Ioo_subset_Ioo (neg_le_neg lt.le) lt.le
  let l : Edge k q δ → Edge k q R.radius := Prod.map id (Set.inclusion sub)
  have el : IsOpenEmbedding l := IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.inclusion sub (isOpen_Ioo.preimage continuous_subtype_val))
  refine ⟨j ∘ l,⟨ej.comp el,?_⟩,fun p hp => c (l p) hp,fun p => side (l p),
    fun p u e => (onEdge R h (l p) u e).trans (hj _).symm⟩
  intro z n s f x _
  have eq : C.outgoing.map ∘ (j ∘ l) ∘ f = edge R ∘ (l ∘ f) := funext fun y => hj _
  refine Iff.trans ?_ (outgoing_plots S ((j ∘ l) ∘ f) x).symm
  rw [eq,edge_graph_plots]
  have e : ∀ p : Ioo (-R.radius) R.radius, boundaryCoord R p.val = p.val := by
    intro p
    rw [boundaryCoord,dif_pos (abs_lt.mpr p.property)]
    exact (h _).trans (congrArg Prod.fst (sumDiff.apply_symm_apply (p.val,-|p.val|)))
  simp only [ambient,edgePlots,Function.comp_def,e]
  rfl


open private left_at_top from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction

theorem rimCoordinates (reg : Regular S E) {δ : ℝ} (φ : RoundCompare.Profile δ)
    (hd : 0 < δ) (lt : 3*δ < S.step.glue.rounding.radius)
    (hg : S.step.glue.rounding.graph = fun w => -φ.f w)
    (hc : centered S.step.glue.rounding) :
    ∃ (H : (trace S E reg).Replacement) (D : ∀ i, (trace S E reg).RimChart H i),
      ∀ i, (D i).zone = E.e '' S.step.glue.rounding.zone := by
  let R := S.step.glue.rounding
  let T := trace S E reg
  obtain ⟨j,ej,c,side,axis⟩ := seamData S hc (show δ < R.radius by linarith)
  let H : T.Replacement := { replacement S E reg with
    width := δ
    pos := hd
    seam := fun _ => j
    product := fun _ => ej
    center := fun _ => c
    sides := by
      intro i p
      let e := Homeomorph.setCongr (kept S E reg)
      have eq : range (S.step.endMap.keep ∘ e) = range S.step.endMap.keep :=
        e.surjective.range_comp _
      exact ⟨(iff_of_eq (congrArg (fun s => j p ∈ s) eq)).trans (side p).1,(side p).2⟩ }
  let u := S.product.1.1.isEmbedding.toHomeomorphOfSurjective S.product.2
  have inv (x) : S.parametrization (u.symm x) = x := u.apply_symm_apply x
  have le (p) : (u.symm (R.left p)).2 = 1 ↔ p.2.val.1 = 0 := by
    constructor
    · intro h
      apply (R.leftFace _).mp
      have e : R.left p = S.top.map (u.symm (R.left p)).1 := by
        rw [S.level,← h,Prod.mk.eta,inv]
      exact e.symm ▸ (S.top.incl _).property
    intro h
    obtain ⟨x,hx⟩ := left_at_top S p h
    rw [S.level] at hx
    exact congrArg Prod.snd (S.product.1.1.injective ((inv _).trans hx.symm))
  have echart : IsOpenEmbedding (chart R) := R.product.1.comp (band R).symm.isOpenEmbedding
  have edgeEq (z : Rim k q × flat R) :
      E.e (chart R z) ∈ T.high ↔ z.2.val.2 = 0 := by
    rw [show T.high = _ from high S E reg]
    constructor
    · rintro ⟨y,hy⟩
      have m : y ∈ C.outgoing.map ⁻¹' range R.chart :=
        ⟨(band R).symm z,(E.emb.injective hy).symm⟩
      rw [← edge_range S] at m
      obtain ⟨p,hp⟩ := m
      have eq : R.chart (p.1,R.change (sharp R p.2.val (abs_lt.mpr p.2.property))) =
          R.chart ((band R).symm z) := hp.trans (E.emb.injective hy)
      have b := congrArg Prod.snd (R.product.1.injective eq)
      have v : coord R (R.change (sharp R p.2.val (abs_lt.mpr p.2.property))) = z.2 :=
        (congrArg (coord R) b).trans ((coord R).apply_symm_apply z.2)
      exact congrArg Prod.snd ((congrArg Subtype.val v).symm.trans (edgeValue R hc p))
    intro h
    let p : Edge k q R.radius := (z.1,⟨z.2.val.1,abs_lt.mp (flatEdge R φ hg h)⟩)
    obtain ⟨y,hy⟩ := edge_outgoing S p
    exact ⟨y,congrArg E.e (hy.trans (onEdge R hc p z.2 (Prod.ext rfl h)).symm)⟩
  let D (i : Fin 1) : T.RimChart H i := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    domain := flat R
    half := by rw [flatEq]; exact inter_subset_right
    openHalf := ⟨_,((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).preimage (shear R).symm.continuous,flatEq R⟩
    change := R.change.trans (coord R)
    chart := E.e ∘ chart R
    emb := E.emb.comp echart.isEmbedding
    product := fun z n s f x hx => (smoothChart R z n s f x hx).trans
      (E.plots _ n s (chart R ∘ f) x rfl)
    neighborhood := by
      intro z
      rw [show T.region = _ from region S E reg,Function.comp_apply,← E.emb.map_nhds_eq,range_comp]
      exact image_mem_map (echart.isOpenMap.range_mem_nhds _)
    edge := edgeEq
    collar := ⟨δ,hd,flatCollar R φ hg lt⟩
    signed := fun z t _ => congrArg E.e (axis (z,t) _ rfl)
    left := u.symm ∘ R.left
    right := R.right
    leftProduct := by
      refine ⟨u.symm.isOpenEmbedding.comp R.leftProduct.1,?_⟩
      intro z n s f x hx
      have eq : S.parametrization ∘ ((u.symm ∘ R.left) ∘ f) = R.left ∘ f :=
        funext fun _ => inv _
      have a1 := S.product.1.2 _ n s ((u.symm ∘ R.left) ∘ f) x rfl
      rw [eq] at a1
      exact (R.leftProduct.2 z n s f x hx).trans a1.symm
    rightProduct := R.rightProduct
    leftFace := le
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := by
      intro p
      change E.e (S.step.glue.old (S.parametrization (u.symm (R.left p)))) =
        E.e (R.chart ((band R).symm (band R (p.1,R.change ⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩))))
      rw [inv,Homeomorph.symm_apply_apply]
      exact congrArg E.e (R.oldChart p)
    blockChart := by
      intro p
      change E.e (S.step.glue.block (R.right p)) = E.e (R.chart ((band R).symm (band R (p.1,R.change ⟨p.2.val,p.2.property.1,Or.inr p.2.property.2.2⟩))))
      rw [Homeomorph.symm_apply_apply]
      exact congrArg E.e (R.blockChart p) }
  refine ⟨H,D,?_⟩
  intro i
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨(band R).symm p,hp,rfl⟩,rfl⟩
  rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
  refine ⟨band R p,?_,?_⟩
  · change (R.change.symm ((coord R).symm (coord R p.2))).val ∈ square R.support
    rw [Homeomorph.symm_apply_apply]
    exact hp
  change E.e (R.chart ((band R).symm (band R p))) = _
  rw [Homeomorph.symm_apply_apply]

/-- With a regular cylinder and an exterior-compatible upper collar, a
centered presentation supplies all the required attachment charts. -/
theorem chartsOfUpper {W : Body.{0} (d+1)} (E : Place (patches W.smooth.smoothStructure.val) C)
    (reg : Regular S E) {δ : ℝ} (φ : RoundCompare.Profile δ)
    (hd : 0 < δ) (lt : 3*δ < S.step.glue.rounding.radius)
    (hg : S.step.glue.rounding.graph = fun w => -φ.f w)
    (hc : centered S.step.glue.rounding)
    (U : Set M.X) (op : IsOpen U) (ha : range a.a ⊆ U)
    (band : ∃ f : Rim k q × Ico (0:ℝ) 1 → M.X, IsEmbedding f ∧
        (∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
          (charts M.smooth) f z) ∧
        (∀ z, z.2.val = 0 → f z = a.a (rim z.1)) ∧
        (∀ z, f z ∈ range a.a ↔ z.2.val = 0) ∧
        U = range a.a ∪ range f)
    (loc : ∀ z, S.step.glue.old (S.parametrization z) ∈ closure S.step.glue.rounding.zone →
      z.1 ∈ U)
    (upper : ∀ b : ℝ, 0 < b → ∃ (r : ℝ) (Q : ProductRegion W.X), 0 < r ∧ r ≤ b ∧
      IsEnd (patches W.smooth.smoothStructure.val) ∅ E.high (range E.e) Q ∧
      ∀ x ∉ U, ∀ t : I, ∃ y : ↥Q.base, y.val = cyl S E (x,1) ∧
        ∀ u : I, u.val = 1-r*t.val → Q.map (y,t) = cyl S E (x,u)) :
    ∃ H : AttachmentCharts (trace S E reg), ∀ i, H.tube i = U := by
  letI : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  obtain ⟨H,D,zone⟩ := rimCoordinates S E reg φ hd lt hg hc
  obtain ⟨b,hb,small,start⟩ := incomingCollar S E
  obtain ⟨r,Q,hr,rb,top,finish⟩ := upper b hb
  obtain ⟨P,bot,beginning⟩ := start r hr rb
  have outside (i : Fin 1) (x) (h : E.e x ∉ (D i).zone) : x ∉ S.step.glue.rounding.zone :=
    fun hx => h (by rw [zone]; exact mem_image_of_mem _ hx)
  refine ⟨{
    dim := a.dim
    H := H
    rimChart := D
    original := fun z hz e => original S E z
      (outside 0 _ fun m => hz (mem_iUnion.mpr ⟨0,m⟩)) (e 0)
    added := fun i p hp => added S E p (outside i _ hp)
    glue := ?_
    tube := fun _ => U
    room := fun _ => ⟨op,ha⟩
    collared := fun _ => band
    apart := fun i j h => (h (Subsingleton.elim i j)).elim
    inside := ?_
    localize := ?_
    separate := fun i j h => (h (Subsingleton.elim i j)).elim
    start := P
    finish := Q
    bottom := ?_
    top := ?_
    exterior := ⟨r,hr,rb.trans_lt small,fun x hx t => ⟨beginning x t,
      finish x (fun m => hx (mem_iUnion.mpr ⟨0,m⟩)) t⟩⟩ },fun _ => rfl⟩
  · intro i z hz
    apply placedSigned S E reg i z
    rw [S.level]
    exact outside i _ hz
  · intro i
    change Disjoint (closure U) (boundary M.smooth)
    rw [M.closed.2]; exact disjoint_empty _
  · intro i z hz
    rw [zone] at hz
    apply loc
    rw [E.emb.closure_eq_preimage_closure_image]
    exact hz
  · rw [low,region]; exact bot
  · rw [high,region]; exact top


namespace Upper
open SurgeryData
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

abbrev Exterior (a : Framing M k q) := ↥(range a.a)ᶜ
def inc (x : Exterior a) : complement a :=
  ⟨x.val,fun h => x.property (image_subset_range _ _ h)⟩
def keep := S.step.endMap.keep ∘ (inc (a := a))

theorem keepOpen : IsOpenEmbedding (keep S) := by
  have ei : IsEmbedding (inc (a := a)) := (IsEmbedding.subtypeVal.of_comp_iff (f := inc (a := a))).mp IsEmbedding.subtypeVal
  refine ⟨S.step.endMap.kept.comp ei,?_⟩
  have eq : range (keep S) = (range S.step.endMap.insert)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ ⟨w,e⟩
      obtain ⟨z,hz,_⟩ := (S.step.endMap.meet (inc x) w).mp e.symm
      exact x.property ⟨_,hz.symm⟩
    intro h
    obtain ⟨x,hx⟩ := (exterior_range S.step.endMap y).mpr h
    obtain ⟨z,hz,ez⟩ := hx.2.2
    exact ⟨⟨x,hx.1⟩, (congrArg S.step.endMap.keep (Subtype.ext hz.symm)).trans ez⟩
  letI : T2Space N.X := N.smooth.topologicalManifold.hausdorff
  rw [eq]
  exact (isCompact_range S.step.endMap.inserted.continuous).isClosed.isOpen_compl

abbrev Time := Ico (0:ℝ) 1
def turn (t : Time) : I := ⟨1-t.val,sub_nonneg.mpr t.property.2.le,sub_le_self _ t.property.1⟩

theorem turnOpen : IsOpenEmbedding turn := by
  have e : IsEmbedding turn := unitInterval.symmHomeomorph.isEmbedding.comp
    (IsEmbedding.inclusion Ico_subset_Icc_self)
  have eq : range turn = {t : I | 0 < t.val} := by
    ext t
    constructor
    · rintro ⟨v,rfl⟩
      exact sub_pos.mpr v.property.2
    intro h
    change 0 < t.val at h
    exact ⟨⟨1-t.val,sub_nonneg.mpr t.property.2,by linarith⟩,
      Subtype.ext (show 1-(1-t.val) = t.val by ring)⟩
  exact ⟨e,eq.symm ▸ isOpen_lt continuous_const continuous_subtype_val⟩

theorem turnPlots (t : Time) : matchesAt (ambient Subtype.val) (ambient Subtype.val) turn t := by
  intro n s f x _
  let g : s → I := Set.inclusion Ico_subset_Icc_self ∘ f
  change ambient Subtype.val s g x ↔ ambient Subtype.val s (unitInterval.symm ∘ g) x
  exact ⟨ProductRegion.symm_plot,fun h => by
    simpa [Function.comp_def] using ProductRegion.symm_plot h⟩

def cylinder := S.step.glue.old ∘ S.parametrization
def stripMap := cylinder S ∘ Prod.map (Subtype.val : Exterior a → M.X) turn

theorem footOpen (a : Framing M k q) : IsOpen (range a.a)ᶜ := by
  letI : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  exact (isCompact_range a.emb.continuous).isClosed.isOpen_compl

theorem stripOpen : IsOpenEmbedding (stripMap S) := by
  let j := Prod.map (Subtype.val : Exterior a → M.X) turn
  have ej : IsOpenEmbedding j := (footOpen a).isOpenEmbedding_subtypeVal.prodMap turnOpen
  have ec : IsEmbedding (cylinder S) := S.step.glue.oldEmb.comp S.product.1.1.isEmbedding
  refine ⟨ec.comp ej.isEmbedding,?_⟩
  letI : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  have cl := (isCompact_range S.step.glue.blockEmb.continuous).isClosed
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x,t⟩,rfl⟩
  have out : stripMap S (x,t) ∉ range S.step.glue.block := by
    rintro ⟨z,e⟩
    obtain ⟨w,h,_⟩ := (S.step.glue.meet _ _).mp e.symm
    rw [Function.comp_apply,S.level] at h
    exact x.property ⟨w,congrArg Prod.fst (S.product.1.1.injective h)⟩
  have near : range (cylinder S) ∈ 𝓝 (stripMap S (x,t)) := by
    apply mem_of_superset (cl.isOpen_compl.mem_nhds out)
    intro y hy
    obtain ⟨p|z,rfl⟩ := S.step.glue.quotientMap.surjective y
    · obtain ⟨u,hu⟩ := S.product.2 p
      exact ⟨u,congrArg S.step.glue.old hu⟩
    exact (hy ⟨z,rfl⟩).elim
  change range (cylinder S ∘ j) ∈ 𝓝 (cylinder S (j (x,t)))
  rw [range_comp,← ec.map_nhds_of_mem _ near]
  exact image_mem_map (ej.isOpenMap.range_mem_nhds _)


theorem stripZero (x : Exterior a) (t : Time) (ht : t.val = 0) :
    stripMap S (x,t) = C.outgoing.map (keep S x) := by
  change S.step.glue.old (S.parametrization (x.val,turn t)) =
    C.outgoing.map (S.step.endMap.keep (inc x))
  rw [S.step.oldEnd,S.level,show turn t = 1 from
    Subtype.ext (show 1-t.val = 1 by rw [ht,sub_zero])]
  rfl

theorem stripBoundary (p : Exterior a × Time) :
    stripMap S p ∈ boundary C.W.smooth ↔ p.2.val = 0 := by
  constructor
  · intro h
    have m : (⟨_,h⟩ : boundary C.W.smooth) ∈
        range C.incoming.incl ∪ range C.outgoing.incl := C.cover.symm ▸ mem_univ _
    rcases m with ⟨x,hx⟩|⟨y,hy⟩
    · have e : S.parametrization (x,0) = S.parametrization (p.1.val,turn p.2) :=
        S.step.glue.oldEmb.injective ((S.bottom x).trans (congrArg Subtype.val hx))
      have ht : (0:ℝ) = 1-p.2.val :=
        congrArg (fun v => v.2.val) (S.product.1.1.injective e)
      linarith [p.2.property.2]
    have e : C.outgoing.map y = stripMap S p := congrArg Subtype.val hy
    obtain ⟨z|w,rfl⟩ := S.step.endMap.quotientMap.surjective y
    · change C.outgoing.map (S.step.endMap.keep z) = _ at e
      rw [S.step.oldEnd,S.level] at e
      have ht : (1:ℝ) = 1-p.2.val := congrArg (fun v => v.2.val)
        (S.product.1.1.injective (S.step.glue.oldEmb.injective e))
      linarith
    change C.outgoing.map (S.step.endMap.insert w) = _ at e
    rw [S.step.newEnd] at e
    obtain ⟨v,hv,_⟩ := (S.step.glue.meet _ _).mp e.symm
    rw [Function.comp_apply,S.level] at hv
    exact (p.1.property ⟨v,congrArg Prod.fst (S.product.1.1.injective hv)⟩).elim
  intro h
  rw [show stripMap S p = _ from stripZero S p.1 p.2 h]
  exact (C.outgoing.incl _).property

def Reg : Prop := ∀ p : M.X × I, p.1 ∉ range a.a →
  matchesAt (pair (charts M.smooth) (ambient Subtype.val)) (charts C.W.smooth) (cylinder S) p

theorem compare (reg : Reg S) (U : Set M.X) (op : IsOpen U) (sub : range a.a ⊆ U) :
    ∃ (F : C.W.X ≃ₜ C.W.X) (r : ℝ),
      IsDiffeomorphism C.W.smooth C.W.smooth F ∧
      (∀ x, F (C.incoming.map x) = C.incoming.map x) ∧
      0 < r ∧ r ≤ S.collars.right.width ∧ r ≤ 1 ∧
      ∀ x : Exterior a, x.val ∉ U →
        ∀ s : Ico (0:ℝ) S.collars.right.width, ∀ t : Time,
          s.val = t.val → s.val < r →
          F (S.collars.right.j (keep S x,s)) = stripMap S (x,t) := by
  obtain ⟨L,_,plots,_⟩ := Bands.SingleCollar.restrictSmooth M.smooth (footOpen a)
  let i := C.outgoing.map ∘ keep S
  let J := S.collars.right
  let c : Collar L C.W i := {
    width := J.width
    pos := J.pos
    j := J.j ∘ Prod.map (keep S) id
    base := fun x => J.base _
    inward := fun p => J.inward _
    product := by
      refine ⟨J.product.1.comp ((keepOpen S).prodMap IsOpenEmbedding.id),?_⟩
      intro z n s f x _
      have ep := (plots _ n s (Prod.fst ∘ f) x rfl).trans
        (S.step.endMap.keepSmooth _ n s (inc ∘ Prod.fst ∘ f) x rfl)
      exact (and_congr ep Iff.rfl).trans
        (J.product.2 _ n s (Prod.map (keep S) id ∘ f) x rfl) }
  let d' : Collar L C.W i := {
    width := 1
    pos := one_pos
    j := stripMap S
    base := fun x => stripZero S x _ rfl
    inward := stripBoundary S
    product := by
      refine ⟨stripOpen S,?_⟩
      intro z n s f x _
      exact (and_congr (plots _ n s (Prod.fst ∘ f) x rfl)
        (turnPlots _ n s (Prod.snd ∘ f) x rfl)).trans
        (reg ((f x).1.val,turn (f x).2) (f x).1.property n s (Prod.map Subtype.val turn ∘ f) x rfl) }
  let K : Set (Exterior a) := Subtype.val ⁻¹' Uᶜ
  letI := M.closed.1
  have ck : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    change IsCompact (Subtype.val '' ((Subtype.val : Exterior a → M.X) ⁻¹' Uᶜ))
    rw [image_preimage_eq_inter_range,Subtype.range_val,inter_eq_self_of_subset_left
      (compl_subset_compl.mpr sub)]
    exact op.isClosed_compl.isCompact
  letI : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  have cl := (isCompact_range (Ends.base_emb S.collars.left).continuous).isClosed
  have fit : i '' K ⊆ (range C.incoming.map)ᶜ := by
    rintro _ ⟨x,_,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp C.separate (mem_range_self y)
      ⟨keep S x,Subtype.ext e.symm⟩
  obtain ⟨F,r,df,supp,_,hr,hrc,hrd,eq⟩ :=
    CollarComparison.compareCollars c d' K ck _ cl.isOpen_compl fit
  refine ⟨Reorder.Sort.asHomeo (X := C.W) (Y := C.W) df,r,df,?_,hr,hrc,hrd,eq⟩
  intro x
  change F _ = _
  by_contra h
  exact supp (subset_closure h) (mem_range_self x)


open private outgoing_maps from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction

theorem upper (reg : Reg S) (U : Set M.X) (op : IsOpen U) (sub : range a.a ⊆ U)
    (b : ℝ) (hb : 0 < b) :
    ∃ (r : ℝ) (Q : ProductRegion X), 0 < r ∧ r ≤ b ∧ IsEnd A ∅ E.high (range E.e) Q ∧
      ∀ x ∉ U, ∀ t : I, ∃ y : ↥Q.base, y.val = cyl S E (x,1) ∧
        ∀ u : I, u.val = 1-r*t.val → Q.map (y,t) = cyl S E (x,u) := by
  obtain ⟨F,w,df,fix,pos,wc,wo,eq⟩ := compare S reg U op sub
  obtain ⟨r,hr,lt⟩ := exists_between (lt_min hb pos)
  have rw' := (lt_min_iff.mp lt).2
  let J := S.collars.right
  have h : r ∈ Ioo 0 J.width := ⟨hr,rw'.trans_le wc⟩
  have near : range (Ends.time J h) ∈ 𝓝 (Ends.time J h 0) := by
    have o : IsOpen {t : Ico (0:ℝ) J.width | t.val < r} :=
      isOpen_lt continuous_subtype_val continuous_const
    refine mem_of_superset (o.mem_nhds (show Ends.time J h 0 ∈ _ by
      change r*0 < r; rw [mul_zero]; exact hr)) ?_
    intro t ht
    exact ⟨⟨t.val/r,div_nonneg t.property.1 hr.le,(div_le_one hr).mpr
      (show t.val < r from ht).le⟩,Subtype.ext (mul_div_cancel₀ _ hr.ne')⟩
  let j := E.e ∘ F ∘ J.j
  have ej : IsEmbedding j := E.emb.comp (F.isEmbedding.comp J.product.1.isEmbedding)
  have valid : EndPiece.valid A (range E.e) (j ∘ Prod.map id (Ends.time J h)) := by
    refine EndPiece.restrict (P := charts N.smooth) ej (range_comp_subset_range _ _)
      .id (Ends.time_emb J h) near (Ends.time_smooth J h) ?_ ?_
    · intro y
      unfold j
      rw [Function.comp_apply,← E.emb.map_nhds_eq,range_comp]
      exact image_mem_map ((F.isOpenEmbedding.comp J.product.1).isOpenMap.range_mem_nhds _)
    intro y t n s f z hz
    exact (J.product.2 _ n s f z hz).trans ((DGlue.diffeoPlots df (J.j ∘ f) z).trans
      (E.plots _ n s (F ∘ J.j ∘ f) z rfl))
  let g := j ∘ Prod.map id (Ends.time J h)
  have base (y) : g (y,0) = E.e (F (C.outgoing.map y)) := by
    change E.e (F (J.j (y,Ends.time J h 0))) = _
    rw [show Ends.time J h 0 = ⟨0,le_rfl,J.pos⟩ from Subtype.ext (mul_zero _),J.base]
  have im : range (fun y => g (y,0)) = E.high := by
    have hi (x) : F.symm (C.incoming.map x) = C.incoming.map x :=
      F.symm_apply_eq.mpr (fix x).symm
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨v,hv⟩ := outgoing_maps F fix (mem_range_self z)
      exact ⟨v,(congrArg E.e hv).trans (base z).symm⟩
    rintro ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := outgoing_maps F.symm hi (mem_range_self z)
    exact ⟨v,(base v).trans (congrArg E.e (F.apply_eq_iff_eq_symm_apply.mpr hv))⟩
  obtain ⟨Q,hQ,val⟩ := EndPiece.realize valid im
  refine ⟨r,Q,hr,(lt_min_iff.mp lt).1.le,hQ,?_⟩
  intro x hx t
  let z : Exterior a := ⟨x,fun m => hx (sub m)⟩
  have line (v : I) (u : I) (hu : u.val = 1-r*v.val) :
      g (keep S z,v) = cyl S E (x,u) := by
    have small : r*v.val < w := (mul_le_of_le_one_right hr.le v.property.2).trans_lt rw'
    let s : Time := ⟨r*v.val,mul_nonneg hr.le v.property.1,small.trans_le wo⟩
    have a1 := eq z hx (Ends.time J h v) s rfl small
    refine (congrArg E.e a1).trans ?_
    exact congrArg (fun t => cyl S E (x,t)) (show turn s = u from Subtype.ext hu.symm)
  obtain ⟨y,hy,ey⟩ := val (keep S z) t
  exact ⟨y,hy.trans (line 0 1 (by simp)),fun u hu => ey.trans (line t u hu)⟩
end Upper

theorem ofControlled (control : ∀ U : Set M.X, IsOpen U → range a.a ⊆ U →
    ∃ (T : SurgeryData.Trace a C) (δ : ℝ) (φ : RoundCompare.Profile δ),
      0 < δ ∧ 3*δ < T.step.glue.rounding.radius ∧
      T.step.glue.rounding.graph = (fun w => -φ.f w) ∧ centered T.step.glue.rounding ∧
      S.step.endMap.keep = T.step.endMap.keep ∧ S.step.endMap.insert = T.step.endMap.insert ∧
      Labels.moves univ S.step.glue.block T.step.glue.block ∧
      (∀ z, T.step.glue.old (T.parametrization z) ∈ closure T.step.glue.rounding.zone →
        z.1 ∈ U) ∧ Upper.Reg T) :
    Place.BatchModel (.single S) := by
  intro W E O op sub
  have ha : range a.a ⊆ O := fun x hx => sub fun ⟨_,hy⟩ => hy.1 hx
  obtain ⟨U,ou,au,cl,band⟩ := localTube a O op ha
  obtain ⟨T,δ,φ,hd,lt,hg,hc,hk,hi,motion,loc,reg⟩ := control U ou au
  have regular : Regular T E := by
    intro p hp n s f x hx
    exact (reg p hp n s f x hx).trans (E.plots _ n s (Upper.cylinder T ∘ f) x rfl)
  obtain ⟨H,ht⟩ := chartsOfUpper T E regular φ hd lt hg hc U ou au band loc
    (Upper.upper T E reg U ou au)
  have rel : exterior S.step.endMap = exterior T.step.endMap := by
    unfold exterior
    rw [hi,hk]
  obtain ⟨lo,up,rl,rh,sl,sh,ext,b,ord,mark⟩ := exactLabels T E regular
  refine ⟨trace T E regular,low T E regular,high T E regular,region T E regular,H,?_,
    lo,up,rl,rh,sl,sh,rel.symm ▸ ext,
    fun _ => ⟨fun w x => a.a w = x,fun w y => S.step.endMap.insert w = y,block S E⟩,
    by rw [List.ofFn_succ,List.ofFn_zero]; rfl,?_⟩
  · intro i z hz
    rw [ht] at hz
    exact ⟨z,cl hz,(bottom T E z).symm⟩
  intro i
  have eq : b i = ⟨fun w x => a.a w = x,fun w y => T.step.endMap.insert w = y,block T E⟩ := by
    rw [Subsingleton.elim i 0]
    rw [List.ofFn_succ,List.ofFn_zero] at ord
    exact (List.cons.inj ord).1
  have m := mark i
  rw [eq] at m
  refine ⟨(motion.post E.emb).trans m.1,m.2.1,?_⟩
  intro w y
  change S.step.endMap.insert w = y ↔ _
  rw [hi]
  exact m.2.2 w y
namespace SmoothChange
open scoped ContDiff
variable {δ : ℝ} (φ : RoundCompare.Profile δ)

/-- Increasing regularization of the absolute value as one moves
inward. It agrees with the given profile at height δ. -/
def blend (w s : ℝ) :=
  Real.sqrt (w^2 + Real.smoothTransition (s/δ) * (φ.f w ^ 2 - w^2))

def height (w s : ℝ) := s + blend φ w s - φ.f w
def lift (p : Plane) : Plane := (p.1,height φ p.1 p.2)

theorem gap (w : ℝ) : 0 ≤ φ.f w ^ 2 - w^2 := by
  nlinarith [(φ.bounds w).1, sq_abs w,abs_nonneg w]

theorem inc (hd : 0 < δ) (w : ℝ) : Monotone (blend φ w) := by
  intro x y h
  apply Real.sqrt_le_sqrt
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hd.le)) (gap φ w))

theorem strict (hd : 0 < δ) (w : ℝ) : StrictMono (height φ w) := by
  intro x y h
  exact sub_lt_sub_right (add_lt_add_of_lt_of_le h (inc φ hd w h.le)) _

theorem low (hd : 0 < δ) (w s : ℝ) (h : s ≤ 0) : height φ w s = s + |w| - φ.f w := by
  simp [height,blend,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg h hd.le),Real.sqrt_sq_eq_abs]

theorem high (hd : 0 < δ) (w s : ℝ) (h : δ ≤ s) : height φ w s = s := by
  have e := (abs_nonneg w).trans (φ.bounds w).1
  unfold height blend
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith)),one_mul,
    add_sub_cancel,Real.sqrt_sq e,add_sub_cancel_right]

theorem tail (w s : ℝ) (h : δ ≤ |w|) : height φ w s = s := by
  simp [height,blend,φ.tail w h,Real.sqrt_sq_eq_abs]

theorem continuousHeight (hd : 0 < δ) : Continuous (lift φ) := by
  have := φ.smooth.continuous
  unfold lift height blend
  fun_prop

theorem bijective (hd : 0 < δ) : Function.Bijective (lift φ) := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,s⟩ ⟨y,t⟩ h
    have e : x = y := congrArg Prod.fst h
    subst y
    exact Prod.ext rfl ((strict φ hd x).injective (congrArg Prod.snd h))
  rintro ⟨w,s⟩
  by_cases h : δ ≤ s
  · exact ⟨(w,s),Prod.ext rfl (high φ hd w s h)⟩
  have c : Continuous (height φ w) := (continuousHeight φ hd).snd.comp
    (continuous_const.prodMk continuous_id)
  have l : min s 0 ≤ δ := (min_le_right _ _).trans hd.le
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc l c.continuousOn
    (show s ∈ Icc (height φ w (min s 0)) (height φ w δ) by
      rw [low φ hd _ _ (min_le_right _ _),high φ hd _ _ le_rfl]
      exact ⟨by linarith [min_le_left s (0:ℝ),(φ.bounds w).1],le_of_not_ge h⟩)
  exact ⟨(w,t),Prod.ext rfl ht⟩

theorem profilePositive : 0 < φ.f 0 := by
  by_contra! h
  have h0 : φ.f 0 = 0 := le_antisymm h ((abs_nonneg _).trans (φ.bounds 0).1)
  have d := φ.smooth.differentiable (by simp) 0
  have l : IsLocalMin (fun x => φ.f x - x) 0 :=
    Eventually.of_forall fun x => by
      simp only [h0,sub_zero]; exact sub_nonneg.mpr ((le_abs_self x).trans (φ.bounds x).1)
  have r : IsLocalMin (fun x => φ.f x + x) 0 :=
    Eventually.of_forall fun x => by
      simp only [h0,add_zero]; linarith [neg_le_abs x,(φ.bounds x).1]
  have a1 := l.hasDerivAt_eq_zero (d.hasDerivAt.sub (hasDerivAt_id _))
  have a2 := r.hasDerivAt_eq_zero (d.hasDerivAt.add (hasDerivAt_id _))
  linarith

theorem smoothAt (hd : 0 < δ) (p : Plane) (hp : p.1 ≠ 0 ∨ 0 < p.2) :
    ContDiffAt ℝ ∞ (lift φ) p := by
  have pos : 0 < p.1^2 + Real.smoothTransition (p.2/δ) * (φ.f p.1 ^ 2 - p.1^2) := by
    rcases hp with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h)
        (mul_nonneg (Real.smoothTransition.nonneg _) (gap φ _))
    by_cases e : p.1 = 0
    · rw [e,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero]
      exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos h hd)) (sq_pos_of_pos (profilePositive φ))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e)
      (mul_nonneg (Real.smoothTransition.nonneg _) (gap φ _))
  have := φ.smooth
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold lift height blend
  fun_prop (disch := exact pos.ne')


theorem opened (hd : 0 < δ) : IsOpenMap (lift φ) := by
  let e : Plane ≃ₜ V 2 :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [Plane,V,Module.finrank_prod])).toHomeomorph
  let b := (Homeomorph.Set.univ (V 2)).trans e.symm
  have h := (P202.InvarianceDomain.invarianceDomain 2 (by decide) univ isOpen_univ
    (e ∘ lift φ ∘ b) (e.continuous.comp ((continuousHeight φ hd).comp b.continuous))
    (e.injective.comp ((bijective φ hd).1.comp b.injective))).1
  have he : e.symm ∘ (e ∘ lift φ ∘ b) ∘ b.symm = lift φ := by funext x; simp
  exact he ▸ e.symm.isOpenMap.comp (h.comp b.symm.isOpenMap)

def vertical (hd : 0 < δ) : Plane ≃ₜ Plane :=
  (Equiv.ofBijective _ (bijective φ hd)).toHomeomorphOfContinuousOpen
    (continuousHeight φ hd) (opened φ hd)

theorem invertible (hd : 0 < δ) (p : Plane) (hp : p.1 ≠ 0 ∨ 0 < p.2) :
    Function.Bijective (fderiv ℝ (lift φ) p) := by
  let L := fderiv ℝ (lift φ) p
  have hf : HasFDerivAt (lift φ) L p :=
    ((smoothAt φ hd p hp).differentiableAt (by simp)).hasFDerivAt
  have fst (v : Plane) : (L v).1 = v.1 := by
    have e := hf.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    exact congrArg (fun f : Plane →L[ℝ] ℝ => f v) e
  have dh : HasDerivAt (height φ p.1) (L (0,1)).2 p.2 := by
    have g : HasDerivAt (fun t => (p.1,t)) (0,1) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact hf.snd.comp_hasDerivAt p.2 g
  have mono : Monotone (fun t => height φ p.1 t - t) := by
    intro s t h
    unfold height
    linarith [inc φ hd p.1 h]
  have ge := mono.deriv_nonneg (x := p.2)
  change 0 ≤ deriv (height φ p.1 - id) p.2 at ge
  rw [(dh.sub (hasDerivAt_id _)).deriv] at ge
  refine (show Function.Injective L → Function.Bijective L from fun h => ⟨h,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp h⟩) ?_
  all_goals
    intro u v h
    have e : L (u-v) = 0 := by rw [map_sub,h,sub_self]
    have e1 : (u-v).1 = 0 := (fst _).symm.trans (congrArg Prod.fst e)
    have e2 : u-v = (u-v).2 • ((0,1) : Plane) := by exact Prod.ext (by simpa using e1) (by simp)
    have m : (u-v).2 • L (0,1) = 0 := by rw [← map_smul,← e2,e]
    have n : L (0,1) ≠ 0 := fun he => by rw [he] at ge; norm_num at ge
    exact sub_eq_zero.mp (e2.trans (by rw [(smul_eq_zero.mp m).resolve_right n,zero_smul]))


theorem smoothInv (hd : 0 < δ) (p : Plane) (hp : p.1 ≠ 0 ∨ 0 < p.2) :
    ContDiffAt ℝ ∞ (vertical φ hd).symm (vertical φ hd p) := by
  let L := fderiv ℝ (lift φ) p
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective L.toLinearMap (invertible φ hd p hp)).toContinuousLinearEquiv
  have h := smoothAt φ hd p hp
  apply (vertical φ hd).toOpenPartialHomeomorph.contDiffAt_symm
    (f₀' := e) (mem_univ _)
  · change HasFDerivAt (lift φ) _ ((vertical φ hd).symm (vertical φ hd p))
    rw [Homeomorph.symm_apply_apply]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  · change ContDiffAt ℝ ∞ (lift φ) ((vertical φ hd).symm (vertical φ hd p))
    rwa [Homeomorph.symm_apply_apply]

def plane (hd : 0 < δ) := (sumDiff.trans (vertical φ hd)).trans sumDiff.symm

theorem planeSlice (hd : 0 < δ) (w s : ℝ) :
    plane φ hd (slice w s) = slice w (height φ w s) := by
  change sumDiff.symm (vertical φ hd (sumDiff (sumDiff.symm (w,s)))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem sector (w s : ℝ) : (0 ≤ (slice w s).1 ∨ 0 ≤ (slice w s).2) ↔ -|w| ≤ s := by
  change (0 ≤ (s+w)/2 ∨ 0 ≤ (s-w)/2) ↔ _
  rcases le_total 0 w with h|h
  · rw [abs_of_nonneg h]; constructor
    · rintro (a|a) <;> linarith
    · intro; left; linarith
  rw [abs_of_nonpos h]; constructor
  · rintro (a|a) <;> linarith
  · intro; right; linarith

theorem maps (hd : 0 < δ) {r : ℝ} (hr : 2*δ < r) (p : Plane) :
    p ∈ angle r ↔ plane φ hd p ∈ RelativeTrace.Graph.region r φ.f := by
  obtain ⟨⟨w,s⟩,rfl⟩ := sumDiff.symm.surjective p
  change slice w s ∈ angle r ↔ plane φ hd (slice w s) ∈ _
  rw [planeSlice]
  have eq : (slice w (height φ w s)).1 - (slice w (height φ w s)).2 = w :=
    congrArg Prod.fst (sumDiff.apply_symm_apply (w,height φ w s))
  have eq' : (slice w (height φ w s)).1 + (slice w (height φ w s)).2 = height φ w s :=
    congrArg Prod.snd (sumDiff.apply_symm_apply (w,height φ w s))
  simp only [angle,RelativeTrace.Graph.region,mem_setOf_eq,sector,eq,eq',squareIff]
  have base : height φ w (-|w|) = -φ.f w := by
    rw [low φ hd _ _ (neg_nonpos.mpr (abs_nonneg _))]
    ring
  rw [← base,(strict φ hd w).le_iff_le]
  apply and_congr_left
  intro h
  by_cases a : δ ≤ |w|
  · rw [tail φ _ _ a]
  by_cases b : δ ≤ s
  · rw [high φ hd _ _ b]
  have lo := (strict φ hd w).monotone h
  rw [base] at lo
  have hi := strict φ hd w (lt_of_not_ge b)
  rw [high φ hd _ _ le_rfl] at hi
  constructor <;> intro
  · have e : |height φ w s| < 2*δ := abs_lt.mpr ⟨by linarith [(φ.bounds w).2],by linarith⟩
    linarith
  · have e : |s| < δ := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith

def changeMap (hd : 0 < δ) {r : ℝ} (hr : 2*δ < r) :
    angle r ≃ₜ RelativeTrace.Graph.region r φ.f :=
  (plane φ hd).subtype (maps φ hd hr)

theorem difference (hd : 0 < δ) (p : Plane) :
    (plane φ hd p).1 - (plane φ hd p).2 = p.1 - p.2 :=
  congrArg Prod.fst (sumDiff.apply_symm_apply (vertical φ hd (sumDiff p)))

theorem stationary (hd : 0 < δ) {r : ℝ} (p : angle r)
    (hp : p.val ∉ square (2*δ)) : plane φ hd p.val = p.val := by
  let w := p.val.1 - p.val.2
  let s := p.val.1 + p.val.2
  have he : slice w s = p.val := sumDiff.symm_apply_apply _
  have hl : -|w| ≤ s := (sector w s).mp (by rw [he]; exact p.property.2)
  rw [← he,squareIff] at hp
  rw [← he,planeSlice]
  by_cases h : δ ≤ |w|
  · rw [tail φ _ _ h]
  have e : δ ≤ s := by
    by_contra! hh
    have small : |s| < δ := abs_lt.mpr ⟨by linarith,hh⟩
    linarith
  rw [high φ hd _ _ e]
def good : Set Plane := {p | p.1 - p.2 ≠ 0 ∨ 0 < p.1 + p.2}

theorem openGood : IsOpen good :=
  (isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const).union
    (isOpen_lt continuous_const (continuous_fst.add continuous_snd))

theorem front (hd : 0 < δ) (p : Plane) (hp : p ∈ good) :
    ContDiffAt ℝ ∞ (plane φ hd) p := by
  have a : ContDiff ℝ ∞ sumDiff := by
    change ContDiff ℝ ∞ (fun z : Plane => (z.1-z.2,z.1+z.2))
    fun_prop
  have b : ContDiff ℝ ∞ sumDiff.symm := by
    change ContDiff ℝ ∞ (fun z : Plane => slice z.1 z.2)
    unfold slice
    fun_prop
  exact b.contDiffAt.comp p ((smoothAt φ hd (sumDiff p) hp).comp p a.contDiffAt)

theorem back (hd : 0 < δ) (p : Plane) (hp : p ∈ plane φ hd '' good) :
    ContDiffAt ℝ ∞ (plane φ hd).symm p := by
  obtain ⟨q,hq,rfl⟩ := hp
  have a : ContDiff ℝ ∞ sumDiff := by
    change ContDiff ℝ ∞ (fun z : Plane => (z.1-z.2,z.1+z.2))
    fun_prop
  have b : ContDiff ℝ ∞ sumDiff.symm := by
    change ContDiff ℝ ∞ (fun z : Plane => slice z.1 z.2)
    unfold slice
    fun_prop
  have h : ContDiffAt ℝ ∞ (vertical φ hd).symm (sumDiff (plane φ hd q)) := by
    change ContDiffAt ℝ ∞ _ (sumDiff (sumDiff.symm (vertical φ hd (sumDiff q))))
    rw [Homeomorph.apply_symm_apply]
    exact smoothInv φ hd (sumDiff q) hq
  exact b.contDiffAt.comp _ (h.comp _ a.contDiffAt)

theorem seamPlotsChange (hd : 0 < δ) {B D : Set Plane} {u : B → D}
    (eq : ∀ p, (u p).val = plane φ hd p.val)
    {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (f : s → Rim k q × B) (x : s) (hx : (f x).2.val ∈ good) :
    seamPlots k q B s f x ↔ seamPlots k q D s (fun y => ((f y).1,u (f y).2)) x := by
  let π : V k × V q × Plane → Plane := fun p => p.2.2
  have c : Continuous π := continuous_snd.snd
  constructor
  · intro h
    let j := fun p : V k × V q × Plane => (p.1,p.2.1,plane φ hd p.2.2)
    have dj : ContDiffOn ℝ ∞ j (π ⁻¹' good) := by
      intro p hp
      exact (contDiffAt_fst.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk
        ((front φ hd _ hp).comp p (contDiffAt_snd.comp p contDiffAt_snd)))).contDiffWithinAt
    obtain ⟨U,o,m,F,d,e⟩ := Surgery.Radial.ambient_comp h (openGood.preimage c) hx dj
    exact ⟨U,o,m,F,d,e.trans (Eventually.of_forall fun y =>
      Prod.ext rfl (Prod.ext rfl (eq (f y).2).symm))⟩
  intro h
  let j := fun p : V k × V q × Plane => (p.1,p.2.1,(plane φ hd).symm p.2.2)
  have dj : ContDiffOn ℝ ∞ j (π ⁻¹' (plane φ hd '' good)) := by
    intro p hp
    exact (contDiffAt_fst.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk
      ((back φ hd _ hp).comp p (contDiffAt_snd.comp p contDiffAt_snd)))).contDiffWithinAt
  have m : (u (f x).2).val ∈ plane φ hd '' good := ⟨_,hx,(eq _).symm⟩
  obtain ⟨U,o,m,F,d,e⟩ := Surgery.Radial.ambient_comp h
    (((plane φ hd).isOpenMap _ openGood).preimage c) m dj
  exact ⟨U,o,m,F,d,e.trans (Eventually.of_forall fun y =>
    Prod.ext rfl (Prod.ext rfl ((plane φ hd).symm_apply_eq.mpr (eq _))))⟩


theorem regular (hd : 0 < δ) (S : SurgeryData.Trace a C)
    (change : ∀ p, (S.step.glue.rounding.change p).val = plane φ hd p.val) : Upper.Reg S := by
  intro z hz
  let R := S.step.glue.rounding
  let J := S.step.glue.old
  have off : S.parametrization z ∉ range (S.top.map ∘ a.a) := by
    rintro ⟨w,e⟩
    rw [Function.comp_apply,S.level] at e
    exact hz ⟨_,congrArg Prod.fst (S.product.1.1.injective e)⟩
  suffices m : matchesAt (charts S.cylinder.smooth) (charts C.W.smooth) J (S.parametrization z) by
    intro n s f x hx
    exact (S.product.1.2 z n s f x hx).trans
      (m n s (S.parametrization ∘ f) x (congrArg _ hx))
  by_cases h : J (S.parametrization z) ∈ range R.chart
  · obtain ⟨p,hp⟩ := old_in_chart R _ h
    have goodp : p.2.val ∈ good := by
      by_contra bad
      have e : p.2.val = 0 := by
        have t : ¬ (p.2.val.1 - p.2.val.2 ≠ 0 ∨ 0 < p.2.val.1 + p.2.val.2) := bad
        push Not at t
        have u := p.2.property.2
        exact Prod.ext (show p.2.val.1 = 0 by linarith) (show p.2.val.2 = 0 by linarith)
      let v : quadrant R.radius := ⟨p.2.val,p.2.property.1,by rw [e]; exact le_rfl,
        by rw [e]; exact le_rfl⟩
      have eq : J (R.left p) = S.step.glue.block (R.right (p.1,v)) :=
        (R.oldChart p).trans (R.blockChart (p.1,v)).symm
      obtain ⟨w,hw,_⟩ := (S.step.glue.meet _ _).mp eq
      exact off ⟨w,hw.trans hp⟩
    let u : leftHalf R.radius → R.domain := fun y =>
      R.change ⟨y.val,y.property.1,Or.inl y.property.2⟩
    intro n s f x hx
    by_cases cf : ContinuousAt f x
    · letI : Nonempty (Rim k q × leftHalf R.radius) := ⟨p⟩
      let g := Function.invFun R.left ∘ f
      have eq : R.left ∘ g =ᶠ[𝓝 x] f := by
        filter_upwards [cf.preimage_mem_nhds (R.leftProduct.1.isOpen_range.mem_nhds
          (show f x ∈ range R.left from ⟨p,hp.trans hx.symm⟩))] with y hy
        exact Function.invFun_eq hy
      have eg : g x = p := R.leftProduct.1.injective (eq.eq_of_nhds.trans (hx.trans hp.symm))
      let l := fun y => ((g y).1,u (g y).2)
      have el : R.chart ∘ l =ᶠ[𝓝 x] J ∘ f := by
        filter_upwards [eq] with y hy
        exact (R.oldChart (g y)).symm.trans (congrArg J hy)
      have m := (R.leftProduct.2 _ n s g x rfl).symm.trans
        ((seamPlotsChange φ hd (u := u) (fun _ => change _) g x (by rw [eg]; exact goodp)).trans
          (R.product.2 _ n s l x rfl))
      exact ⟨fun h => CollarComparison.charts_congr
        (m.mp (CollarComparison.charts_congr h eq.symm)) el,
        fun h => CollarComparison.charts_congr (m.mpr (CollarComparison.charts_congr h el.symm)) eq⟩
    exact iff_of_false (fun h => cf h.1)
      (fun h => cf (S.step.glue.oldEmb.continuousAt_iff.mpr h.1))
  exact S.step.glue.original _ (fun m => h (image_subset_range _ _ m)) off
end SmoothChange
open SmoothChange
open private change_edge edge_congr from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction

/-- Shrink the support within a prescribed tube. The comparison retains
a single outgoing action on both pieces and a path of placed disks. -/
theorem localize (U : Set M.X) (op : IsOpen U) (ha : range a.a ⊆ U) :
    ∃ (T : SurgeryData.Trace a C) (F : C.W.X ≃ₜ C.W.X) (K : N.X ≃ₜ N.X),
      (∀ x, F (C.incoming.map x) = C.incoming.map x) ∧
      (∀ y, C.outgoing.map (K y) = F (C.outgoing.map y)) ∧
      T.step.endMap.keep = K ∘ S.step.endMap.keep ∧
      T.step.endMap.insert = K ∘ S.step.endMap.insert ∧
      T.step.glue.old ∘ T.parametrization = F ∘ S.step.glue.old ∘ S.parametrization ∧
      T.step.glue.block = F ∘ S.step.glue.block ∧
      Labels.moves univ S.step.glue.block T.step.glue.block ∧
      (∀ x, T.step.glue.old (T.parametrization x) ∈ closure T.step.glue.rounding.zone →
        x.1 ∈ U) ∧
      Corrects S K ∧ Upper.Reg T ∧ centered T.step.glue.rounding ∧
      ∃ (δ : ℝ) (φ : RoundCompare.Profile δ) (hd : 0 < δ),
        T.step.glue.rounding.support = 3*δ ∧ T.step.glue.rounding.graph = (fun w => -φ.f w) ∧
        ∀ p, (T.step.glue.rounding.change p).val = plane φ hd p.val := by
  let R := S.step.glue.rounding
  obtain ⟨b,hb,room⟩ := leftRoom S U op ha
  obtain ⟨ε,he,re⟩ := rechart R
  obtain ⟨δ,hd,small⟩ := exists_between (lt_min he (div_pos (lt_min hb R.pos)
    (show (0:ℝ) < 3 by norm_num)))
  obtain ⟨lt,ds⟩ := lt_min_iff.mp small
  obtain ⟨db,dr⟩ := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp ds)
  obtain ⟨φ⟩ := standardProfile δ hd
  obtain ⟨L,rad,graph,sub,rangeEq,le,left,right,diff⟩ := re δ hd lt φ
  let G : Attachment S.cylinder C.W (S.top.map ∘ a.a) := {
    toPushout := S.step.glue.toPushout
    foot := S.step.glue.foot
    rounding := L
    original := fun x h => S.step.glue.original x (fun m => h (sub m))
    added := fun x h => S.step.glue.added x (fun m => h (sub m))
    glue := fun x h => S.step.glue.glue x (fun m => h (sub m)) }
  let V : SurgeryData.Trace a C := { S with
    step := ⟨G,S.step.endMap,S.step.oldEnd,S.step.newEnd⟩
    bottom := S.bottom }
  have sm : 3*δ < L.support := by linarith
  have h2 : 2*δ < 3*δ := by linarith
  have heq : RelativeTrace.Graph.region L.radius φ.f = L.domain := by
    rw [L.shape,graph]; rfl
  let J := (changeMap φ hd (h2.trans (sm.trans L.small))).trans (Homeomorph.setCongr heq)
  have stat (p : angle L.radius) (hp : p.val ∉ square (2*δ)) : (J p).val = p.val :=
    stationary φ hd p hp
  have fix (p : angle L.radius) (hp : p.val ∉ square L.support) : (J p).val = p.val :=
    stat p (fun m => hp ⟨m.1.trans (h2.trans sm),m.2.trans (h2.trans sm)⟩)
  obtain ⟨F,onC,off⟩ := moveChange L J fix
  let G' := replaceChange G J (by positivity) h2 (sm.trans L.small) stat F onC off
  have st := straight_of_change V J fix (fun p => difference φ hd p.val) F onC
  obtain ⟨bot,K,act⟩ := outgoing_action V F off
  obtain ⟨M',keep,ins⟩ := straightReplacement V F off st K act
  let T : SurgeryData.Trace a C := { S with
    step := {
      glue := G'
      endMap := M'
      oldEnd := by
        intro x
        rw [keep,Function.comp_apply,act,V.step.oldEnd]
        rfl
      newEnd := by
        intro x
        rw [ins,Function.comp_apply,act,V.step.newEnd]
        rfl }
    bottom := fun x => (congrArg F (S.bottom x)).trans (bot x) }
  have map (p) : (T.step.glue.rounding.change p).val = plane φ hd p.val := rfl
  have action : Corrects S K := by
    constructor
    · intro y hy
      apply (outgoing_embedding S).injective
      rw [act]
      exact off _ (fun m => hy (rangeEq ▸ (image_subset_range _ _ m :
        C.outgoing.map y ∈ range L.chart)))
    · intro y p qx hy ez ew
      let l (u : Edge k q R.radius) : Edge k q L.radius :=
        (u.1,⟨u.2.val,by rw [rad]; exact u.2.property⟩)
      have el (u : Edge k q R.radius) : edge R u = edge L (l u) :=
        edge_congr R left right u (l u) rfl rfl
      rw [act,hy,el p,el qx]
      apply change_edge L J fix (fun v => difference φ hd v.val) F onC _ _ ez
      refine ew.trans ?_
      unfold boundaryCoord
      rw [dite_eq_left (abs_lt.mpr qx.2.property),dite_eq_left (abs_lt.mpr (l qx).2.property)]
      exact diff _ _ rfl
  refine ⟨T,F,K,bot,act,keep,ins,rfl,rfl,?_,?_,action,SmoothChange.regular φ hd T map,
    fun p => difference φ hd p.val,δ,φ,hd,rfl,graph,map⟩
  · obtain ⟨c,hc⟩ := untouchedBlock S L
    refine Contraction.motion S.step.glue.blockEmb T.step.glue.blockEmb
      (subset_univ _) (subset_univ _) c ?_
    filter_upwards [S.step.glue.blockEmb.continuous.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hc)] with x hx
    exact (off _ (fun h => hx (subset_closure h))).symm
  intro x hx
  obtain ⟨z,p,hp,ex⟩ := zoneLeft T x hx
  change ‖p.val‖ ≤ 3*δ at hp
  let u : leftHalf R.radius := ⟨p.val,by rw [← rad]; exact p.property⟩
  exact room z u (hp.trans_lt (by linarith)) x ((left z u p rfl).trans ex)

theorem fixedBoundary (axis : ∀ w : ℝ, |w| < S.step.glue.rounding.radius →
    boundaryCoord S.step.glue.rounding w = w) : Place.BatchModel (.single S) := by
  apply ofControlled S
  intro U op ha
  obtain ⟨T,F,K,_,_,hk,hi,_,_,motion,loc,act,reg,hc,δ,φ,hd,supp,hg,_⟩ :=
    localize S U op ha
  have idK : K = Homeomorph.refl _ := by
    apply act.unique
    refine ⟨fun _ _ => rfl,?_⟩
    intro y p q hy ez ew
    rw [axis _ (abs_lt.mpr q.2.property)] at ew
    rw [show p = q from Prod.ext ez (Subtype.ext ew)] at hy
    exact hy
  rw [idK] at hk hi
  exact ⟨T,δ,φ,hd,supp.symm.trans_lt T.step.glue.rounding.small,hg,hc,
    hk.symm,hi.symm,motion,loc,reg⟩


namespace Axis
open Scalar Real
open scoped ContDiff
variable {r : ℝ}

theorem splice (B : Base r) (hr : 0 < r) (reg : RegularOn B (Ici 0)) :
    ∃ D : Change r, ∀ x, 0 ≤ x → D.f x = B.f x := by
  have low : -r < B.f 0 := by
    have e := B.f.strictMono (neg_lt_zero.mpr hr)
    rwa [B.outside _ (by rw [abs_neg]; exact le_abs_self _)] at e
  have high : B.f 0 < r := by
    have e := B.f.strictMono hr
    rwa [B.outside _ (le_abs_self _)] at e
  obtain ⟨b,hb,lt⟩ := exists_between low
  obtain ⟨g,hg⟩ := move_zero b (abs_lt.mpr ⟨hb,lt.trans high⟩)
  obtain ⟨f,hf,hp,agree⟩ := reg 0 (mem_Ici.mpr le_rfl)
  have gf : g.f 0 < f 0 := by rw [hg,agree.self_of_nhds (mem_Ici.mpr le_rfl)]; exact lt
  have n : ∀ᶠ x in 𝓝 (0:ℝ), 0 < deriv f x ∧ g.f x < f x :=
    ((hf.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hp)).and
      (g.smooth.continuous.continuousAt.eventually_lt hf.continuous.continuousAt gf)
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp n
  obtain ⟨a,ha,ams⟩ := exists_between (lt_min hr he)
  let w := fun x : ℝ => smoothTransition (2*(x+a)/a)
  have sw : ContDiff ℝ ∞ w := smoothTransition.contDiff.comp (by fun_prop)
  have mon : Monotone w := by
    intro x y h
    exact smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha.le)
  let l := fun x => g.f x + w x * (f x - g.f x)
  have sl : ContDiff ℝ ∞ l := g.smooth.add (sw.mul (hf.sub g.smooth))
  have bot (x) (hx : x ≤ -a) : l x = g.f x := by
    have e : w x = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
    simp [l,e]
  have top (x) (hx : -a/2 ≤ x) : l x = f x := by
    have e : w x = 1 := smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith))
    simp [l,e]
  have dl (x) (hx : x ≤ 0) : 0 < deriv l x := by
    by_cases h : x < -a
    · have e : l =ᶠ[𝓝 x] g.f := (gt_mem_nhds h : ∀ᶠ y in 𝓝 x, y < -a).mono
        fun y hy => bot y hy.le
      rw [e.deriv_eq]; exact g.pos x
    obtain ⟨d,p⟩ := hε (y := x) (by
      rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [(lt_min_iff.mp ams).2])
    have df := (hf.differentiable (by simp) x).hasDerivAt
    have dg := (g.smooth.differentiable (by simp) x).hasDerivAt
    have dw := (sw.differentiable (by simp) x).hasDerivAt
    have e := dg.add (dw.mul (df.sub dg))
    change 0 < deriv (g.f + w * (f - g.f)) x
    rw [e.deriv]
    simp only [Pi.sub_apply]
    have nn := mul_nonneg (mon.deriv_nonneg (x := x)) (sub_nonneg.mpr p.le)
    have lo : 0 ≤ w x := smoothTransition.nonneg _
    have hi : w x ≤ 1 := smoothTransition.le_one _
    rcases lo.eq_or_lt with z|z
    · rw [← z]; linarith [g.pos x]
    nlinarith [mul_pos z d,mul_nonneg (sub_nonneg.mpr hi) (g.pos x).le]
  let D := fun x => if x ≤ 0 then l x else B.f x
  have loc (x : ℝ) : ∃ j : ℝ → ℝ, ContDiff ℝ ∞ j ∧ 0 < deriv j x ∧ D =ᶠ[𝓝 x] j := by
    rcases lt_trichotomy x 0 with h|h|h
    · exact ⟨l,sl,dl x h.le,(gt_mem_nhds h : ∀ᶠ y in 𝓝 x, y < 0).mono fun y hy => if_pos hy.le⟩
    · subst x
      refine ⟨f,hf,hp,?_⟩
      filter_upwards [agree,lt_mem_nhds (show -a/2 < 0 by linarith)] with y ey hy
      unfold D
      split
      · exact top y hy.le
      · exact (ey (by change 0 ≤ y; linarith)).symm
    obtain ⟨j,sj,dj,ej⟩ := reg x h.le
    refine ⟨j,sj,dj,?_⟩
    filter_upwards [ej,lt_mem_nhds h] with y ey hy
    exact (if_neg hy.not_ge).trans (ey hy.le).symm
  have eq (x) (hx : 0 ≤ x) : D x = B.f x := by
    unfold D
    split
    · have : x = 0 := by linarith
      subst x
      exact (top 0 (by linarith)).trans (agree.self_of_nhds (mem_Ici.mpr le_rfl))
    · rfl
  refine ⟨⟨D,?_,?_,?_⟩,eq⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨j,hj,_,e⟩ := loc x
    exact hj.contDiffAt.congr_of_eventuallyEq e
  · intro x
    obtain ⟨j,_,dj,e⟩ := loc x
    rwa [e.deriv_eq]
  intro x hx
  rcases le_total 0 x with h|h
  · exact (eq x h).trans (B.outside _ hx)
  have h' := hx
  rw [abs_of_nonpos h] at h'
  exact (if_pos h).trans ((bot x (by linarith [(lt_min_iff.mp ams).1])).trans (g.outside x hx))

def base (S : SurgeryData.Trace a C) : Base S.step.glue.rounding.support :=
  ⟨boundaryOrder _,fun x h => (boundaryOrder_apply _ x).trans (boundary_fixed _ x h)⟩

theorem halves (z : Rim k q) :
    RegularOn (base S) (Ici 0) ∧
    RegularOn (base S) (Ioc (-S.step.glue.rounding.radius) 0) := by
  let R := S.step.glue.rounding
  have reg (u v : ℝ) (hu : -R.radius < u) (uv : u < v) (hv : v < R.radius)
      (side : v ≤ 0 ∨ 0 ≤ u) : RegularOn (base S) (Icc u v) := by
    have w : ∀ y ∈ Icc u v, |y| < R.radius :=
      fun _ hy => abs_lt.mpr ⟨hu.trans_le hy.1,hy.2.trans_lt hv⟩
    have ss : (∀ y ∈ Icc u v, y ≤ 0) ∨ (∀ y ∈ Icc u v, 0 ≤ y) :=
      side.imp (fun he _ hy => hy.2.trans he) (fun he _ hy => he.trans hy.1)
    apply regular_of_plots (base S) _ isCompact_Icc (uniqueDiffOn_Icc uv)
    · intro n D p y hp h
      change ambient id D (boundaryOrder R ∘ p) y
      rw [show ⇑(boundaryOrder R) = _ from funext (boundaryOrder_apply R)]
      exact (boundary_coord_plots S z p y (fun i => w _ (hp i)) (ss.imp
        (fun e i => e _ (hp i)) (fun e i => e _ (hp i)))).mp h
    exact fun x hx => (boundary_regular S z _ w ss).2.2 x hx (uniqueDiffOn_Icc uv x hx)
  obtain ⟨l,t⟩ := half_regular (base S) R.radius reg
  refine ⟨?_,t⟩
  intro x hx
  by_cases h : x < R.radius
  · obtain ⟨f,s,p,e⟩ := l x ⟨hx,h⟩
    exact ⟨f,s,p,by
      filter_upwards [e,gt_mem_nhds h] with y hy yh
      exact fun hm => hy ⟨hm,yh⟩⟩
  refine ⟨id,contDiff_id,by simp,?_⟩
  filter_upwards [lt_mem_nhds (R.small.trans_le (le_of_not_gt h))] with y hy
  exact fun _ => ((base S).outside y (hy.le.trans (le_abs_self _))).symm

def horizontal (F : ℝ → ℝ ≃o ℝ) (h : Continuous (fun p : Plane => F p.1 p.2))
    (t : ℝ → ℝ) (ht : Continuous t) : Plane ≃ₜ Plane where
  toFun p := (F (t p.2) p.1,p.2)
  invFun p := ((F (t p.2)).symm p.1,p.2)
  left_inv p := Prod.ext ((F _).symm_apply_apply _) rfl
  right_inv p := Prod.ext ((F _).apply_symm_apply _) rfl
  continuous_toFun := (h.comp ((ht.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun := ((inv_cont F h).comp
    ((ht.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd

variable (B : Base r) (D : Change r)

def adjust (t : ℝ) := (interp B D t).trans B.f.symm

def onSharp : Plane ≃ₜ Plane :=
  horizontal (adjust B D) (B.f.symm.continuous.comp (interp_cont B D))
    (fun y => 1-y/r) (by fun_prop)

theorem sharpPos (eq : ∀ x, 0 ≤ x → D.f x = B.f x) (p : Plane) (h : 0 ≤ p.1) :
    onSharp B D p = p := by
  refine Prod.ext (B.f.symm_apply_eq.mpr ?_) rfl
  change mix B.f D.f _ _ = _
  unfold mix
  rw [eq _ h]
  ring

theorem sharpFirst (eq : ∀ x, 0 ≤ x → D.f x = B.f x) (p : Plane) :
    (onSharp B D p).1 ≤ 0 ↔ p.1 ≤ 0 := by
  let f := adjust B D (1-p.2/r)
  have e : f 0 = 0 := congrArg Prod.fst (sharpPos B D eq (0,p.2) le_rfl)
  exact (show f p.1 ≤ 0 ↔ p.1 ≤ 0 by simpa only [e] using f.le_iff_le (x := p.1) (y := 0))

theorem sharpFixed (hr : 0 < r) (p : Plane) (h : r ≤ |p.1| ∨ r ≤ p.2) :
    onSharp B D p = p := by
  refine Prod.ext (B.f.symm_apply_eq.mpr ?_) rfl
  change mix B.f D.f (1-p.2/r) p.1 = B.f p.1
  unfold mix
  rcases h with h|h
  · rw [B.outside _ h,D.outside _ h];ring
  rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith)))]
  ring


theorem absIso (f : ℝ ≃o ℝ) {ρ : ℝ} (h : ∀ x, ρ ≤ |x| → f x = x) (x : ℝ) :
    |x| < ρ ↔ |f x| < ρ := by
  have l := f.lt_iff_lt (x := -ρ) (y := x)
  have u := f.lt_iff_lt (x := x) (y := ρ)
  rw [h _ (by rw [abs_neg];exact le_abs_self _)] at l
  rw [h _ (le_abs_self _)] at u
  rw [abs_lt,abs_lt,l,u]

variable (hr : 0 < r) {ρ : ℝ} (lt : r < ρ) (eq : ∀ x, 0 ≤ x → D.f x = B.f x)
include hr lt in
theorem keepSq (p : Plane) :
    p ∈ square ρ ↔ onSharp B D p ∈ square ρ := by
  refine and_congr (absIso (adjust B D (1-p.2/r)) ?_ _) Iff.rfl
  exact fun x h => congrArg Prod.fst (sharpFixed B D hr (x,p.2) (.inl (lt.le.trans h)))

include hr lt eq in
def quad : quadrant ρ ≃ₜ quadrant ρ :=
  (onSharp B D).subtype (fun p =>
    and_congr (keepSq B D hr lt p) (and_congr (sharpFirst B D eq p).symm Iff.rfl))

include hr lt eq in
def ang : angle ρ ≃ₜ angle ρ :=
  (onSharp B D).subtype (fun p => by
    refine and_congr (keepSq B D hr lt p) (or_congr ?_ Iff.rfl)
    let f := adjust B D (1-p.2/r)
    have e : f 0 = 0 := congrArg Prod.fst (sharpPos B D eq (0,p.2) le_rfl)
    change 0 ≤ p.1 ↔ 0 ≤ f p.1
    simpa only [e] using (f.le_iff_le (x := 0) (y := p.1)).symm)

open JointTopology.Surgery.Radial Straighten
variable {m : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean m)} {x : s}
theorem splitPlot {A : Set Plane} (p : s → Rim k q × A) :
    seamPlots k q A s p x ↔ ambient id s (fun y => (p y).1.1.val) x ∧
      ambient id s (fun y => (p y).1.2.val) x ∧ ambient id s (fun y => (p y).2.val.2) x ∧
      ambient id s (fun y => (p y).2.val.1) x := by
  constructor
  · intro h
    exact ⟨ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst,
      ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.fst,
      ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.snd.snd,
      ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.snd.fst⟩
  · rintro ⟨h,i,j,l⟩
    exact ambient_pair h (ambient_pair i (ambient_pair l j))

theorem timePlot {v : s → ℝ} (h : ambient id s v x) :
    ambient id s (fun y => 1-v y/r) x :=
  ambient_comp h isOpen_univ (mem_univ _)
    (show ContDiff ℝ ∞ (fun y : ℝ => 1-y/r) by fun_prop).contDiffOn

include hr lt eq in
theorem quadPlot (reg : RegularOn B (Ioc (-ρ) 0)) (p : s → Rim k q × quadrant ρ) :
    seamPlots k q _ s p x ↔ seamPlots k q _ s
      (fun y => ((p y).1,quad B D hr lt eq (p y).2)) x := by
  rw [splitPlot,splitPlot]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  have ma (u : quadrant ρ) : u.val.1 ∈ Ioc (-ρ) 0 :=
    ⟨(abs_lt.mp u.property.1.1).1,u.property.2.1⟩
  have h0 : ambient id s (fun _ => (0:ℝ)) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
  refine (interp_plot B D reg (timePlot (r := r) h)
    (Eventually.of_forall fun y => ma (p y).2)).trans ?_
  refine Iff.trans ?_ (interp_plot B D reg h0
    (Eventually.of_forall fun y => ma (quad B D hr lt eq (p y).2))).symm
  apply iff_of_eq
  congr 2
  funext y
  change _ = mix B.f D.f 0 (B.f.symm (interp B D _ _))
  simp [mix]


def glide := horizontal (interp (Base.identity r) D) (interp_cont _ D)
  (fun y => 1-y/r) (by fun_prop)

include hr in
theorem glideFix (p : Plane) (h : r ≤ |p.1| ∨ r ≤ p.2) :
    glide D p = p := by
  refine Prod.ext ?_ rfl
  change mix id D.f (1-p.2/r) p.1 = p.1
  unfold mix
  rcases h with h|h
  · rw [D.outside _ h]; simp only [id]; ring
  rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith)))]
  simp

open Surgery
variable {n : ℕ} {W Y : Body.{0} n} {i : Wall k q → W.X}
  {P : Pushout W Y i} (R : Rounding P) {δ : ℝ} (φ : RoundCompare.Profile δ)
  (sm : 2*δ < R.support) (hg : R.graph = fun w => -φ.f w)

include sm hg in
theorem inside (p : Plane) (hw : |p.1| < R.support) (hy : 0 ≤ p.2)
    (ht : p.2 < R.support) : (shear R).symm p ∈ square R.support := by
  change slice p.1 (p.2+R.graph p.1) ∈ _
  rw [squareIff,hg]
  have h : φ.f p.1 < R.support := by
    by_cases l : δ ≤ |p.1|
    · rwa [φ.tail _ l]
    linarith [(φ.bounds p.1).2]
  have t : |p.2 + -φ.f p.1| < R.support :=
    abs_lt.mpr ⟨by linarith,by linarith [(φ.bounds p.1).1,abs_nonneg p.1]⟩
  linarith

variable (L : Change R.support)
include sm hg in
def slide : flat R ≃ₜ flat R :=
  (glide L).subtype (fun p => by
    by_cases h : R.support ≤ |p.1| ∨ R.support ≤ p.2
    · rw [glideFix L R.pos p h]
    push Not at h
    have hw : |(glide L p).1| < R.support :=
      (absIso (interp (Base.identity _) L (1-p.2/R.support))
        (fun x hx => congrArg Prod.fst (glideFix L R.pos (x,p.2) (.inl hx))) p.1).mp h.1
    have aux (u : Plane) (hu : |u.1| < R.support) (hy : u.2 < R.support) :
        u ∈ flat R ↔ 0 ≤ u.2 := by
      rw [flatEq]
      refine ⟨fun m => m.2,fun m => ⟨?_,m⟩⟩
      have e := inside R φ sm hg u hu m hy
      exact ⟨e.1.trans R.small,e.2.trans R.small⟩
    exact (aux p h.1 h.2).trans (aux _ hw h.2).symm)


include sm hg in
def post := (coord R).trans ((slide R φ sm hg L).trans (coord R).symm)

include sm hg in
theorem postFix (p : R.domain) (h : p.val ∉ square R.support) :
    post R φ sm hg L p = p := by

  let u := coord R p
  have o : R.support ≤ |u.val.1| ∨ R.support ≤ u.val.2 := by
    by_contra! v
    have m := (congrArg (fun F : Set Plane => u.val ∈ F) (flatEq R)).mp u.property
    have e := inside R φ sm hg u.val v.1 m.2 v.2
    change (shear R).symm (shear R p.val) ∈ _ at e
    exact h (by rwa [Homeomorph.symm_apply_apply] at e)
  have e : slide R φ sm hg L u = u := Subtype.ext (glideFix L R.pos u.val o)
  change (coord R).symm (slide R φ sm hg L u) = p
  rw [e];exact (coord R).symm_apply_apply p

include sm hg in
theorem slidePlot (p : s → Rim k q × flat R) :
    seamPlots k q _ s p x ↔ seamPlots k q _ s
      (fun y => ((p y).1,slide R φ sm hg L (p y).2)) x := by
  rw [splitPlot,splitPlot]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  have reg : RegularOn (Base.identity R.support) univ := by
    intro a _
    exact ⟨id,contDiff_id,by simp,Eventually.of_forall fun _ _ => rfl⟩
  exact interp_plot _ L reg (timePlot (r := R.support) h)
    (w := fun y => (p y).2.val.1) (Eventually.of_forall fun _ => mem_univ _)

include sm hg in
theorem postPlot (p : s → Rim k q × R.domain) :
    seamPlots k q _ s p x ↔ charts Y.smooth s
      (fun y => R.chart ((p y).1,post R φ sm hg L (p y).2)) x := by
  let f := band R ∘ p
  refine Iff.trans ?_ ((slidePlot R φ sm hg L f).trans
    (smoothChart R _ _ s (fun y => ((f y).1,slide R φ sm hg L (f y).2)) x rfl))
  refine (R.product.2 _ _ s p x rfl).trans ?_
  have e : chart R ∘ f = R.chart ∘ p := by
    funext y
    exact congrArg R.chart ((band R).symm_apply_apply _)
  rw [← e]
  exact (smoothChart R _ _ s f x rfl).symm


include hr lt eq in
theorem angFix (p : angle ρ) (h : p.val ∉ square r) : ang B D hr lt eq p = p := by
  apply Subtype.ext
  rcases p.property.2 with u|u
  · exact sharpPos B D eq p.val u
  apply sharpFixed B D hr
  by_contra! v
  exact h ⟨v.1,by rw [abs_of_nonneg u]; exact v.2⟩

variable (A : Base R.support) (pos : ∀ x, 0 ≤ x → L.f x = A.f x)
  (neg : RegularOn A (Ioc (-R.radius) 0))

include sm hg pos neg in
def rounded : Rounding P where
  radius := R.radius
  support := R.support
  pos := R.pos
  small := R.small
  graph := R.graph
  smooth := R.smooth
  domain := R.domain
  shape := R.shape
  change := (ang A L R.pos R.small pos).trans (R.change.trans (post R φ sm hg L).symm)
  fixed p h := by
    change ((post R φ sm hg L).symm (R.change (ang A L R.pos R.small pos p))).val = _
    rw [angFix A L R.pos R.small pos p h]
    have e := R.fixed p h
    have t := congrArg (post R φ sm hg L).symm (postFix R φ sm hg L (R.change p) (by rwa [e]))
    rw [Homeomorph.symm_apply_apply] at t
    rw [← t,e]
  chart p := R.chart (p.1,post R φ sm hg L p.2)
  product := ⟨R.product.1.comp ((Homeomorph.refl _).prodCongr
    (post R φ sm hg L)).isOpenEmbedding,fun _ _ _ f _ _ => postPlot R φ sm hg L f⟩
  left := R.left
  right p := R.right (p.1,quad A L R.pos R.small pos p.2)
  leftProduct := R.leftProduct
  rightProduct := by
    refine ⟨R.rightProduct.1.comp ((Homeomorph.refl _).prodCongr
      (quad A L R.pos R.small pos)).isOpenEmbedding,?_⟩
    intro _ _ s f x _
    exact (quadPlot A L R.pos R.small pos neg f).trans
      (R.rightProduct.2 _ _ s (fun y => ((f y).1,quad A L R.pos R.small pos (f y).2)) x rfl)
  leftFace := R.leftFace
  rightWall p := by
    rw [R.rightWall]
    let f := adjust A L (1-p.2.val.2/R.support)
    have e : f 0 = 0 := congrArg Prod.fst (sharpPos A L pos (0,p.2.val.2) le_rfl)
    change f p.2.val.1 = 0 ↔ _
    exact ⟨fun h => f.injective (h.trans e.symm),fun h => by rw [h,e]⟩
  rightFree p := R.rightFree _
  center p h := R.center _ ((sharpPos A L pos p.2.val (by rw [h])).trans h)
  oldChart p := by
    rw [R.oldChart]
    congr 2
    simp only [Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
    exact congrArg R.change (Subtype.ext (sharpPos A L pos p.2.val p.2.property.2).symm)
  blockChart p := by
    rw [R.blockChart]
    simp only [Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
    rfl

include sm hg pos neg in
theorem zoneSub : R.zone ⊆ (rounded R φ sm hg L A pos neg).zone := by
  rintro _ ⟨p,h,rfl⟩
  let H := post R φ sm hg L
  let J := ang A L R.pos R.small pos
  refine ⟨(p.1,H.symm p.2),?_,?_⟩
  · change (J.symm (R.change.symm (H (H.symm p.2)))).val ∈ square R.support
    rw [Homeomorph.apply_symm_apply]
    by_contra bad
    have e : J (J.symm (R.change.symm p.2)) = J.symm (R.change.symm p.2) :=
      angFix A L R.pos R.small pos _ bad
    rw [Homeomorph.apply_symm_apply] at e
    exact bad (by rw [← e]; exact h)
  change R.chart (p.1,H (H.symm p.2)) = _
  rw [Homeomorph.apply_symm_apply]


include hr eq in
theorem sharpAxis (w : ℝ) :
    onSharp B D (slice w (-|w|)) =
      slice (adjust B D 1 w) (-|adjust B D 1 w|) := by
  have e (x : ℝ) : (onSharp B D (x,0)).1 = adjust B D 1 x := by
    change adjust B D (1-0/r) x = _
    rw [zero_div,sub_zero]
  rcases le_total 0 w with h|h
  · have a := (e w).symm.trans (congrArg Prod.fst (sharpPos B D eq (w,0) h))
    change adjust B D 1 w = w at a
    rw [a]
    apply sharpPos B D eq
    simp [slice,abs_of_nonneg h]
  have le : adjust B D 1 w ≤ 0 := by
    rw [← e]
    exact (sharpFirst B D eq _).mpr h
  have sl (v : ℝ) (hv : v ≤ 0) : slice v (-|v|) = (v,0) := by
    rw [abs_of_nonpos hv]; unfold slice; ext <;> ring
  rw [sl w h,sl _ le]
  exact Prod.ext (e w) rfl

include sm hg pos neg in
theorem boundaryId (he : ∀ x, A.f x = boundaryCoord R x)
    (w : ℝ) (hw : |w| < R.radius) :
    boundaryCoord (rounded R φ sm hg L A pos neg) w = w := by
  let U := rounded R φ sm hg L A pos neg
  let u := adjust A L 1 w
  have out (x : ℝ) (h : R.radius ≤ |x|) : adjust A L 1 x = x := by
    apply A.f.symm_apply_eq.mpr
    change mix A.f L.f 1 x = _
    have h' := R.small.le.trans h
    rw [mix,A.outside x h',L.outside x h'];ring
  have hu : |u| < R.radius := (absIso _ out w).mp hw
  have bu : boundaryCoord R u = L.f w := by
    rw [← he]
    change A.f (A.f.symm (interp A L 1 w)) = _
    rw [OrderIso.apply_symm_apply]
    change mix A.f L.f 1 w = _
    simp [mix]
  have ax : ang A L R.pos R.small pos (sharp U w hw) = sharp R u hu :=
    Subtype.ext (sharpAxis A L R.pos pos w)
  have v : shear R (R.change (sharp R u hu)).val = glide L (w,0) := by
    have g : glide L (w,0) = (L.f w,0) := by
      refine Prod.ext ?_ rfl
      change mix id L.f (1-0/R.support) w = _
      simp [mix]
    rw [g,boundary_image,bu]
    apply (shear R).symm.injective
    rw [Homeomorph.symm_apply_apply]
    change _ = slice (L.f w) (0 + R.graph (L.f w))
    rw [zero_add]
  change boundaryCoord U w = _
  rw [boundaryCoord,dif_pos (show |w| < U.radius from hw)]
  change (shear R ((post R φ sm hg L).symm (R.change
    (ang A L R.pos R.small pos (sharp U w hw)))).val).1 = w
  rw [ax]
  refine congrArg Prod.fst (a₂ := (w,(0:ℝ))) ?_
  apply (glide L).injective
  rw [← v]
  let p := R.change (sharp R u hu)
  have t := (post R φ sm hg L).apply_symm_apply p
  have t' := congrArg (coord R) t
  change coord R ((coord R).symm (slide R φ sm hg L
    (coord R ((post R φ sm hg L).symm p)))) = _ at t'
  rw [Homeomorph.apply_symm_apply] at t'
  exact congrArg Subtype.val t'


theorem ofGraph (z : Rim k q) (F : RoundCompare.Profile δ)
    (hs : 2*δ < S.step.glue.rounding.support)
    (graph : S.step.glue.rounding.graph = fun w => -F.f w) :
    Place.BatchModel (.single S) := by
  let R := S.step.glue.rounding
  obtain ⟨pr,nr⟩ := halves S z
  obtain ⟨D,e⟩ := splice (base S) R.pos pr
  have sub := zoneSub R F hs graph D (base S) e nr
  let G : Attachment S.cylinder C.W (S.top.map ∘ a.a) := {
    toPushout := S.step.glue.toPushout
    foot := S.step.glue.foot
    rounding := rounded R F hs graph D (base S) e nr
    original := fun x h => S.step.glue.original x (fun m => h (sub m))
    added := fun x h => S.step.glue.added x (fun m => h (sub m))
    glue := fun x h => S.step.glue.glue x (fun m => h (sub m)) }
  let T : SurgeryData.Trace a C := { S with
    step := ⟨G,S.step.endMap,S.step.oldEnd,S.step.newEnd⟩
    bottom := S.bottom }
  exact transfer S T rfl rfl (Labels.moves.const S.step.glue.blockEmb (subset_univ _))
    (fixedBoundary T (boundaryId R F hs graph D (base S) e nr (boundaryOrder_apply R)))

theorem finish (z : Rim k q) : Place.BatchModel (.single S) := by
  obtain ⟨ε,he,h⟩ := standardTrace S
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min he (half_pos S.step.glue.rounding.pos))
  obtain ⟨F⟩ := standardProfile t ht
  obtain ⟨V,ev,eb,_,g,l⟩ := h t ht (lt_min_iff.mp lt).1 F
  apply transfer S V (by rw [ev]) (by rw [ev])
  · rw [eb]
    exact Labels.moves.const S.step.glue.blockEmb (subset_univ _)
  exact ofGraph V z F (by linarith [(lt_min_iff.mp lt).2]) g

end Axis
end Single

theorem Stages.Place.BatchModel.single : Stages.Place.singleSpec := by
  intro d k q M N C a S
  cases isEmpty_or_nonempty (Rim k q) with
  | inl h => exact Single.extreme S
  | inr h => exact Single.Axis.finish S h.some

end IndexGeometry.TOP08.HandleBlockGeometry
