import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EightMiddle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EightProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EightCoefficient

noncomputable section
namespace IndexGeometry.TOP05.EightMiddle
open RealSpec RealGluingSpec RealGluing RealGluing.Sequence RealPencil
open AntipodalSpec Antipodal BalancedSpec EightProduct
open RealSymbolSpec (Step Power plus eight overA fourth smashFour antipodal)
open scoped Quaternion OnePoint
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {P Q R : RealSpec.Pointed.{u}} {T U : RealSpec.Pointed.{0}}

lemma step_eq (hp : Good P) {e : reduced P ≃+ reduced (smash P)}
    (h : Step P b.val e) (x : reduced P) :
    e x = action hp goodBalanced b x := by
  obtain ⟨q,m,hq,hm,_,he⟩ := h
  have eq : q = pullKR (dropAxes P balancedSphere).toMap := by
    apply AddMonoidHom.ext
    apply onGenerators
    exact hq
  have em : m = EightProduct.product P balancedSphere := by
    apply AddMonoidHom.ext
    apply onGenerators
    intro E
    apply AddMonoidHom.ext
    apply onGenerators
    intro L
    obtain ⟨G,hG,hv⟩ := hm E L
    refine hv.trans ((tensor_eq hG).symm.trans ?_)
    erw [product_of]
    rfl
  apply detect hp goodBalanced
  dsimp only
  subst q m
  exact (he x).trans (formula hp goodBalanced b x).symm

/-- The split cofiber argument for the axes survives smashing with U. -/
lemma extend_drop (hp : Good P) (ht : Good T) (hu : Good U) :
    Function.Injective (back (goodSmash (goodSmash hp ht) hu) (extend U (dropAxes P T))) := by
  have := hp.1
  have := hp.2
  have := ht.1
  have := ht.2
  have ax : IsClosed (axes P T) := (isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)
  have up : Good (upSpace.{u} T) :=
    ⟨inferInstanceAs (CompactSpace (ULift.{u} T.base)),inferInstanceAs (T2Space (ULift.{u} T.base))⟩
  have ha : Good (axis P T) :=
    ⟨isCompact_iff_compactSpace.mp ax.isCompact,inferInstanceAs (T2Space (axes P T))⟩
  refine split_drop (goodSmash up hu) (goodSmash ha hu) (goodSmash hp hu)
    (goodSmash (cartGood hp ht) hu) (goodSmash (goodSmash hp ht) hu)
    (extend U (vertical P T)) (extend U (comp (pr₁ P T) (axisInc P T)))
    (extend U (axisInc P T)) (extend U (pr₂ P T)) (extend U (pr₁ P T)) _
    (extendCofiber (vertical_cof P T) U) (extendCofiber (drop_cof P T) U) ?_ ?_ 0
  · rintro ⟨x,z⟩
    rfl
  · rintro ⟨x,z⟩
    rfl

lemma reassoc (hp : Good P) (ht : Good T) (hu : Good U) :
    ∃ j : Arrow (smashSpace (smashSpace P T) U) (smashSpace P (smashSpace T U)),
      ∀ x y z, j.f (pt _ U (pt P T x y) z) = pt P _ x (pt T U y z) := by
  obtain ⟨_,ts⟩ := goodSmash (goodSmash hp ht) hu
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨ct,tt⟩ := ht
  obtain ⟨cu,tu⟩ := hu
  let E := (P.base × T.base) × U.base
  let f : E → (smashSpace (smashSpace P T) U).base := fun p => pt _ U (pt P T p.1.1 p.1.2) p.2
  let g : E → (smashSpace P (smashSpace T U)).base := fun p => pt P _ p.1.1 (pt T U p.1.2 p.2)
  have cf : Continuous f := continuous_quot_mk.comp
    ((continuous_quot_mk.comp continuous_fst).prodMk continuous_snd)
  have cg : Continuous g := continuous_quot_mk.comp (continuous_fst.fst.prodMk
    (continuous_quot_mk.comp (continuous_fst.snd.prodMk continuous_snd)))
  have sf : Function.Surjective f := by
    rintro ⟨⟨x,z⟩,w⟩
    exact ⟨((x,z),w),rfl⟩
  have zero (p : E) (h : f p = (smashSpace (smashSpace P T) U).base.point) :
      g p = (smashSpace P (smashSpace T U)).base.point := by
    unfold f at h
    unfold g
    rwa [atPt,atPt,← or_assoc,← atPt,← atPt]
  have he (p q : E) (h : f p = f q) : g p = g q := by
    suffices p = q ∨ f p = (smashSpace (smashSpace P T) U).base.point by
      exact this.elim (congrArg g) (fun a => (zero p a).trans (zero q (h.symm.trans a)).symm)
    unfold f at h
    rcases splitPt h with ⟨a,b⟩|⟨a,_⟩
    · rcases splitPt a with ⟨c,d⟩|⟨c,_⟩
      · exact Or.inl (Prod.ext (Prod.ext c d) b)
      · exact Or.inr ((atPt _ _ _ _).2 (Or.inl ((atPt _ _ _ _).2 c)))
    · exact Or.inr ((atPt _ _ _ _).2 a)
  let a := g ∘ Function.surjInv sf
  have ha (p : E) : a (f p) = g p := he _ _ (Function.surjInv_eq sf _)
  have ca : Continuous a := (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr
    (cg.congr (fun p => (ha p).symm))
  refine ⟨⟨⟨⟨a,ca⟩,?_⟩,ha ((P.base.point,T.base.point),U.base.point)⟩,
    fun x z w => ha ((x,z),w)⟩
  rintro ⟨⟨x,z⟩,w⟩
  exact (ha ((P.action.act x,T.action.act z),U.action.act w)).trans
    (congrArg (smashSpace P (smashSpace T U)).action.act (ha ((x,z),w))).symm



def triple (P : RealSpec.Pointed.{u}) (T U : RealSpec.Pointed.{0}) :=
  comp (extend U (dropAxes P T)) (dropAxes (cart P T) U)

lemma triple_inj (hp : Good P) (ht : Good T) (hu : Good U) :
    Function.Injective (fun x : reduced (smashSpace (smashSpace P T) U) =>
      pullKR (triple P T U).toMap x.val) := by
  intro x y h
  obtain ⟨c,t⟩ := goodSmash (goodSmash hp ht) hu
  apply extend_drop hp ht hu
  apply detect (cartGood hp ht) hu
  dsimp only
  rw [back_val (goodSmash (cartGood hp ht) hu),back_val (goodSmash (cartGood hp ht) hu),
    pull_comp _ _ (triple P T U).toMap (fun _ => rfl),
    pull_comp _ _ (triple P T U).toMap (fun _ => rfl)]
  exact h

lemma assoc (hp : Good P) (ht : Good T) (hu : Good U)
    (j : Arrow (smashSpace (smashSpace P T) U) (smashSpace P (smashSpace T U)))
    (hj : ∀ x y z, j.f (pt _ U (pt P T x y) z) = pt P _ x (pt T U y z))
    (x : reduced P) (y : reduced T) (z : reduced U) :
    action (goodSmash hp ht) hu z (action hp ht y x) =
    back (goodSmash hp (goodSmash ht hu)) j (action hp (goodSmash ht hu) (action ht hu z y) x) := by
  obtain ⟨c,t⟩ := goodSmash (goodSmash hp ht) hu
  obtain ⟨c',t'⟩ := goodSmash hp (goodSmash ht hu)
  obtain ⟨cc,tc⟩ := cartGood hp (goodSmash ht hu)
  apply triple_inj hp ht hu
  dsimp only
  rw [← pull_comp (crossLeft U (dropAxes P T)).toMap (dropAxes _ U).toMap
    (triple P T U).toMap (fun _ => rfl),formula,product_left,formula,product_assoc,
    back_val (goodSmash (goodSmash hp ht) hu)]
  let k := comp (crossRight P (dropAxes T U)) (associate P T U)
  rw [pull_comp _ j.toMap (comp (dropAxes P _) k).toMap (fun p => hj p.1.1 p.1.2 p.2),
    ← pull_comp k.toMap (dropAxes P _).toMap _ (fun _ => rfl),formula,
    ← pull_comp (associate P T U).toMap (crossRight P (dropAxes T U)).toMap k.toMap
      (fun _ => rfl),product_right,formula]


lemma collect (hp : Good P) (ht : Good T) (hq : Good Q)
    (i : Arrow Q (smashSpace P T)) (x : reduced P) (y : reduced T) :
    ∃ j : Arrow (smash Q) (smashSpace P (smash T)),
      (∀ q t z w, i.f q = pt P T t z →
        j.f (pt Q balancedSphere q w) = pt P (smash T) t (pt T balancedSphere z w)) ∧
      action hq goodBalanced b (back (goodSmash hp ht) i (action hp ht y x)) =
        back (goodSmash hp (gb ht)) j (action hp (gb ht) (action ht goodBalanced b y) x) := by
  obtain ⟨r,hr⟩ := reassoc hp ht goodBalanced
  refine ⟨comp r (extend balancedSphere i),?_,?_⟩
  · intro q t z w e
    change r.f (pt _ balancedSphere (i.f q) w) = _
    rw [e,hr]
  rw [action_left,assoc hp ht goodBalanced r hr,back_comp (gb hq) (gb (goodSmash hp ht))]

lemma goodFourB : Good smashFour := gb (gb (gb goodBalanced))

def coeff := action (gb (gb goodBalanced)) goodBalanced b
    (action (gb goodBalanced) goodBalanced b (action goodBalanced goodBalanced b b))

/-- Collect the four balanced factors on the right, retaining the coordinate formula. -/
lemma power_eq (hp : Good P) {e : reduced P ≃+ reduced (fourth P)} (h : Power P b.val e)
    (x : reduced P) :
    ∃ j : Arrow (fourth P) (smashSpace P smashFour),
      (∀ p w, j.f (RealSymbolSpec.fourPt P p w) =
        pt P smashFour p (RealSymbolSpec.crushFour.f (RealSymbolSpec.finitePt w))) ∧
      e x = back (goodSmash hp goodFourB) j (action hp goodFourB coeff x) := by
  obtain ⟨a,c,d,g,ha,hc,hd,hg,rfl⟩ := h
  obtain ⟨r,hr⟩ := reassoc hp goodBalanced goodBalanced
  obtain ⟨s,hs,es⟩ := collect hp (gb goodBalanced) (gb (gb hp)) r x
    (action goodBalanced goodBalanced b b)
  obtain ⟨t,ht,et⟩ := collect hp (gb (gb goodBalanced)) (gb (gb (gb hp))) s x
    (action (gb goodBalanced) goodBalanced b (action goodBalanced goodBalanced b b))
  refine ⟨t,fun p w => ?_,?_⟩
  · exact ht _ p _ (↑w.2.2.2 : S) (hs _ p _ (↑w.2.2.1 : S)
      (hr p (↑w.1 : S) (↑w.2.1 : S)))
  change g (d (c (a x))) = _
  rw [step_eq (gb (gb (gb hp))) hg,step_eq (gb (gb hp)) hd,step_eq (gb hp) hc,step_eq hp ha,
    assoc hp goodBalanced goodBalanced r hr,es]
  exact et

/-- Restriction detects reduced classes on a space with a disjoint basepoint.
Use the triple description for the empty locus. -/
lemma ins_detect {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (t : Action X) :
    Function.Injective (fun x : reduced (added t) => pullKR (ins t) x.val) := by
  let L : Locus t := ⟨∅,isClosed_empty,fun _ h => h.elim⟩
  obtain ⟨c⟩ := gluingCore L
  suffices ∀ z : K L, pullKR (collapseMap L) z.val = 0 → z = 0 by
    intro x y e
    exact sub_eq_zero.mp (this (x-y) ((map_sub (pullKR (ins t)) x.val y.val).trans (sub_eq_zero.mpr e)))
  intro z hz
  obtain ⟨a,rfl⟩ := c.onto z
  obtain ⟨G,n,h,e⟩ := (c.descent a _).mp rfl
  rw [e,descent_forget a h] at hz
  obtain ⟨m,g,hg⟩ := (forget_zero a).mp hz
  rw [(c.eq _ _).mpr hg]
  exact Products.cl_zero c _ ⟨isoRefl _,fun x => x.property.elim⟩


abbrev QPlus := RealSymbolSpec.plus
abbrev param := times antipodal eight.action
abbrev ParamPlus := added param
lemma goodParam : Good ParamPlus := by
  let L : Locus param := ⟨∅,isClosed_empty,fun _ h => h.elim⟩
  exact ⟨quotient_compact L,quotient_haus L⟩

lemma coverPlus (p : QPlus.base) :
    p = QPlus.base.point ∨ ∃ s, (ins antipodal).f s = p :=
  RealSymbol.aChart.cover p

lemma parameter :
    ∃ k : Arrow (cart QPlus eight) ParamPlus,
      (∀ s w, k.f ((ins antipodal).f s,w) = (ins param).f (s,w)) ∧
      ∀ w, k.f (QPlus.base.point,w) = ParamPlus.base.point := by
  let L : Locus antipodal := ⟨∅,isClosed_empty,fun _ h => h.elim⟩
  obtain ⟨l,h,hp⟩ := quotient_lift L (ins param).f.curry
    (ContinuousMap.const _ ParamPlus.base.point) (fun s => s.property.elim)
  have hi (s) (w) : l.uncurry ((ins antipodal).f s,w) = (ins param).f (s,w) :=
    congrArg (fun f : C(eight.base,ParamPlus.base) => f w) (h s)
  have ho (w) : l.uncurry (QPlus.base.point,w) = ParamPlus.base.point :=
    congrArg (fun f : C(eight.base,ParamPlus.base) => f w) hp
  refine ⟨⟨⟨l.uncurry,?_⟩,ho _⟩,hi,ho⟩
  rintro ⟨p,w⟩
  change l.uncurry (QPlus.action.act p,eight.action.act w) = ParamPlus.action.act (l.uncurry (p,w))
  rcases coverPlus p with rfl|⟨s,rfl⟩
  · rw [QPlus.fixed,ho,ho,ParamPlus.fixed]
  · have he : QPlus.action.act ((ins antipodal).f s) = (ins antipodal).f (antipodal.act s) :=
      ((ins antipodal).eqv s).symm
    rw [he,hi,hi]
    exact (ins param).eqv (s,w)

lemma pulls_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {t : Action X} {s : Action Y} {f : Map t s} {m : KR0 s →+ KR0 t}
    (h : Pulls f m) : m = pullKR f := by
  apply AddMonoidHom.ext
  apply onGenerators
  exact h

lemma compareCoeff :
    ∃ (c : reduced eight) (p : Arrow ParamPlus eight) (q : Arrow ParamPlus smashFour),
      (∀ s w, p.f ((ins param).f (s,w)) = w) ∧
      (∀ s, q.f ((ins param).f (s,(∞ : EightfoldSpec.S8))) = smashFour.base.point) ∧
      (∀ (s : RealSymbolSpec.A) (x y : ℍ),
        q.f ((ins param).f (s,(↑(x,y) : EightfoldSpec.S8))) =
          RealSymbolSpec.crushFour.f (RealSymbolSpec.finitePt (RealSymbolSpec.z x (s.val * y)))) ∧
      back goodD p c = back goodFourB q coeff := by
  obtain ⟨c,a,d,g,ha,hd,hg,_,f,m,n,h0,hf,hm,hn,he⟩ := EightCoefficient.result
  obtain ⟨p,hp⟩ := extendAdded (P := eight) EightCoefficientSpec.pr₂
  obtain ⟨q,hq⟩ := extendAdded (P := smashFour) f
  refine ⟨c,p,q,fun s w => hp (s,w),fun s => (hq _).trans (h0 s),
    fun s x y => (hq _).trans (hf s x y),?_⟩
  obtain ⟨cf,tf⟩ := goodFourB
  apply ins_detect param
  dsimp only
  rw [back_val goodParam,back_val goodParam,
    pull_comp _ _ EightCoefficientSpec.pr₂ hp,pull_comp _ _ f hq]
  rw [pulls_eq hm,pulls_eq hn,step_eq (gb (gb goodBalanced)) hg,
    step_eq (gb goodBalanced) hd,step_eq goodBalanced ha] at he
  exact he


lemma goodPlus : Good QPlus := ⟨inferInstance,inferInstance⟩

def gather (X : RealSpec.Pointed.{u}) (k : Arrow (cart QPlus eight) ParamPlus) :
    Arrow (cart (cart X QPlus) eight) (cart (overA X) ParamPlus) where
  f := ⟨fun p => (pt X QPlus p.1.1 p.1.2,k.f (p.1.2,p.2)),
    (((dropAxes X QPlus).f.continuous).comp continuous_fst).prodMk
      (k.f.continuous.comp (continuous_fst.snd.prodMk continuous_snd))⟩
  eqv p := Prod.ext rfl (k.eqv (p.1.2,p.2))
  pt := Prod.ext rfl k.pt

lemma viaGather (hx : Good P) (ht : Good T) (k : Arrow (cart QPlus eight) ParamPlus)
    (r : Arrow ParamPlus T) (l : Arrow (smashSpace (overA P) eight) (smashSpace (overA P) T))
    (h : ∀ x s w, l.f (pt _ eight (pt P QPlus x s) w) =
      pt (overA P) T (pt P QPlus x s) (r.f (k.f (s,w))))
    (z : reduced (overA P)) (y : reduced T) :
    back (goodSmash (goodSmash hx goodPlus) goodD) (triple P QPlus eight)
      (back (goodSmash (goodSmash hx goodPlus) ht) l (action (goodSmash hx goodPlus) ht y z)) =
    back (goodSmash (goodSmash hx goodPlus) goodParam)
      (comp (dropAxes _ _) (gather P k))
      (action (goodSmash hx goodPlus) goodParam (back ht r y) z) := by
  rw [action_right]
  have hp := goodSmash hx goodPlus
  have hc := cartGood (cartGood hx goodPlus) goodD
  rw [← back_comp hc,← back_comp hc]
  apply Subtype.ext
  rw [back_val hc,back_val hc]
  have he : (comp l (triple P QPlus eight)).toMap =
      (comp (tensorRight (overA P) r) (comp (dropAxes _ _) (gather P k))).toMap :=
    map_eq (fun p => h p.1.1 p.1.2 p.2)
  rw [he]

lemma back_id (hp : Good P) (z : reduced P) : back hp (Antipodal.ident P) z = z := by
  obtain ⟨c,t⟩ := hp
  apply Subtype.ext
  rw [back_val ⟨c,t⟩]
  exact Balanced.pull_id z.val

lemma triple_back (hp : Good P) (ht : Good T) (hu : Good U) :
    Function.Injective (back (goodSmash (goodSmash hp ht) hu) (triple P T U)) := by
  intro x y h
  apply triple_inj hp ht hu
  dsimp only
  have e := congrArg Subtype.val h
  rw [back_val (cartGood (cartGood hp ht) hu),back_val (cartGood (cartGood hp ht) hu)] at e
  exact e


/-- Compare after pulling back to the Cartesian product. The added point and
the point at infinity both map to the smash basepoint. -/
lemma middle :
    ∃ c : reduced eight, ∀ X : RealSpec.Pointed.{u}, ∀ hx : Good X,
      Function.Bijective (action (goodSmash hx goodPlus) goodD c) := by
  obtain ⟨c,p,q,hp,h0,hq,he⟩ := compareCoeff
  obtain ⟨k,hk,hk0⟩ := parameter
  refine ⟨c,fun X hx => ?_⟩
  have h := goodSmash hx goodPlus
  have hd := goodSmash h goodD
  obtain ⟨i,e,d,_,hpow,_,hi,hi'⟩ := RealSymbol.transport X hx.1 hx.2
  suffices ∀ x, action h goodD c x = d x from
    (show ⇑(action h goodD c) = ⇑d from funext this).symm ▸ d.bijective
  intro x
  obtain ⟨j,hj,ej⟩ := power_eq h hpow x
  have ei : d x = back (gb (gb (gb (gb h)))) i (e x) := by
    have eq := unique_pull (gb (gb (gb (gb h)))) hi' (back_spec (gb (gb (gb (gb h)))) i)
    rw [← eq]
    change d x = d (e.symm (e x))
    rw [e.symm_apply_apply]
  erw [ei,ej,← back_comp hd]
  apply triple_back hx goodPlus goodD
  have left : ∀ u s w, (Antipodal.ident (smashSpace (overA X) eight)).f
      (pt _ eight (pt X QPlus u s) w) =
      pt (overA X) eight (pt X QPlus u s) (p.f (k.f (s,w))) := by
    intro u s w
    change pt _ eight (pt X QPlus u s) w = _
    rcases coverPlus s with rfl|⟨s,rfl⟩
    · have a := (atPt X QPlus u _).mpr (Or.inr rfl)
      exact ((atPt _ _ _ _).mpr (Or.inl a)).trans ((atPt _ _ _ _).mpr (Or.inl a)).symm
    rw [hk,hp]
  have right : ∀ u s w, (comp j i).f (pt _ eight (pt X QPlus u s) w) =
      pt (overA X) smashFour (pt X QPlus u s) (q.f (k.f (s,w))) := by
    intro u s w
    rcases coverPlus s with rfl|⟨s,rfl⟩
    · have a := (atPt X QPlus u _).mpr (Or.inr rfl)
      rw [(atPt _ _ _ _).mpr (Or.inl a),(comp j i).pt]
      exact ((atPt _ _ _ _).mpr (Or.inl a)).symm
    rw [hk]
    change EightfoldSpec.S8 at w
    induction w using OnePoint.rec with
    | infty =>
      rw [(atPt (overA X) eight _ (∞ : EightfoldSpec.S8)).mpr (Or.inr rfl),(comp j i).pt,h0]
      exact ((atPt _ _ _ _).mpr (Or.inr rfl)).symm
    | coe w =>
      rcases w with ⟨a,b⟩
      exact (congrArg j.f (hi u s a b)).trans ((hj _ _).trans
        (congrArg (pt (overA X) smashFour _) (hq s a b).symm))
  have eq := viaGather hx goodD k p _ left x c
  rw [back_id,he] at eq
  exact eq.trans (viaGather hx goodFourB k q _ right x coeff).symm



def toward : Map antipodal (subAction AntipodalSpec.rim) where
  f := ⟨fun s => ⟨Quaternion.linearIsometryEquivTuple s.val,by
    change _ ∈ Metric.sphere (0 : AntipodalSpec.V) 1
    rw [Metric.mem_sphere,dist_zero_right,LinearIsometryEquiv.norm_map,s.property]⟩,
    by apply continuous_induced_rng.mpr; exact Quaternion.linearIsometryEquivTuple.continuous.comp continuous_subtype_val⟩
  eqv s := Subtype.ext (map_neg Quaternion.linearIsometryEquivTuple s.val)

def away : Map (subAction AntipodalSpec.rim) antipodal where
  f := ⟨fun s => ⟨Quaternion.linearIsometryEquivTuple.symm s.val,by
    rw [LinearIsometryEquiv.norm_map]
    exact (dist_zero_right s.val).symm.trans (Metric.mem_sphere.mp s.property)⟩,
    by apply continuous_induced_rng.mpr; exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val⟩
  eqv s := Subtype.ext (map_neg Quaternion.linearIsometryEquivTuple.symm s.val)

lemma sphereMaps : ∃ (i : Arrow QPlus A) (j : Arrow A QPlus),
    (∀ x, j.f (i.f x) = x) ∧ (∀ y, i.f (j.f y) = y) := by
  obtain ⟨i,hi⟩ := extendAdded (P := A) (Descent.compose (ins _) toward)
  obtain ⟨j,hj⟩ := extendAdded (P := QPlus) (Descent.compose (ins _) away)
  change ∀ x, i.f ((ins antipodal).f x) = (ins _).f (toward.f x) at hi
  change ∀ y, j.f ((ins (subAction AntipodalSpec.rim)).f y) = (ins _).f (away.f y) at hj
  refine ⟨i,j,?_,?_⟩
  · intro x
    rcases coverPlus x with rfl|⟨s,rfl⟩
    · exact (congrArg j.f i.pt).trans j.pt
    erw [hi,hj]
    exact congrArg (ins antipodal).f (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm_apply_apply s.val))
  · intro y
    rcases quotient_cover (t := subAction AntipodalSpec.rim)
      ⟨∅,isClosed_empty,fun _ h => h.elim⟩ y with rfl|⟨s,rfl⟩
    · exact (congrArg i.f j.pt).trans i.pt
    change i.f (j.f ((ins (subAction AntipodalSpec.rim)).f s)) = _
    rw [hj,hi]
    exact congrArg (ins (subAction AntipodalSpec.rim)).f
      (Subtype.ext (Quaternion.linearIsometryEquivTuple.apply_symm_apply s.val))

lemma cancel (hp : Good P) (hq : Good Q) (i : Arrow P Q) (j : Arrow Q P)
    (h : ∀ x, j.f (i.f x) = x) (z : reduced P) :
    back hq i (back hp j z) = z :=
  (pullAt_comp 0 hp hq hp i j (Antipodal.ident P) h z).trans (back_id hp z)

lemma transfer (hp : Good P) (hq : Good Q) (i : Arrow P Q) (j : Arrow Q P)
    (hi : ∀ x, j.f (i.f x) = x) (hj : ∀ y, i.f (j.f y) = y)
    (c : reduced eight) (h : Function.Bijective (action hp goodD c)) :
    Function.Bijective (action hq goodD c) := by
  have bi : Function.Bijective (back hq i) :=
    ⟨Function.LeftInverse.injective (cancel hq hp j i hj),
     Function.RightInverse.surjective (cancel hp hq i j hi)⟩
  have ej : ∀ x, (extend eight i).f ((extend eight j).f x) = x := by
    rintro ⟨x,z⟩
    exact congrArg (fun t => pt Q eight t z) (hj x)
  have inj := Function.LeftInverse.injective
    (cancel (goodSmash hq goodD) (goodSmash hp goodD) (extend eight j) (extend eight i) ej)
  constructor
  · intro x y e
    apply bi.1
    apply h.1
    rw [action_left hp hq,action_left hp hq,e]
  · intro y
    obtain ⟨w,hw⟩ := h.2 (back (goodSmash hq goodD) (extend eight i) y)
    obtain ⟨x,rfl⟩ := bi.2 w
    exact ⟨x,inj ((action_left hp hq goodD i c x).symm.trans hw)⟩

theorem result : EightMiddleSpec.result.{u} := by
  obtain ⟨c,hc⟩ := middle.{u}
  obtain ⟨i,j,hi,hj⟩ := sphereMaps
  refine ⟨c,fun X hx => ?_⟩
  have ha := goodSmash hx goodA
  have bij := transfer (goodSmash hx goodPlus) ha (tensorRight X i) (tensorRight X j)
    (by rintro ⟨x,s⟩; exact congrArg (pt X QPlus x) (hi s))
    (by rintro ⟨x,s⟩; exact congrArg (pt X A x) (hj s)) c (hc X hx)
  exact ⟨AddEquiv.ofBijective _ bij,acts_action ha c⟩

end IndexGeometry.TOP05.EightMiddle

