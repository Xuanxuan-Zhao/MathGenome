import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeFamilies
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingExistence GeoVolumeTwo.MotKan
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise Border MappingUniversal Pointwise
open Pointwise.Comparison SSet Diagram Transport Family
open GeoVolumeTwo.MotMappingCopowers hiding turn
namespace Coherence
variable {A B J E T : SSet.{u}}

lemma degStart (a : T ⟶ Arr E) :
    deg 0 a ≫ edgeRestriction _ 2 = still (a ≫ src E) := by
  have w : stdSimplex.δ 2 ≫ stdSimplex.σ.{u} (n := 1) 0 =
      SSet.const (stdSimplex.const 1 0 _) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    decide
  apply uncurry_injective
  rw [degFace,w,still,uncurry_curry]
  change (snd Δ[1] T ≫ MappingCore.atEnd 0 T) ≫ uncurry a = _
  rw [Category.assoc,end_uncurry]

abbrev Comma (i : A ⟶ B) := Frame 1 i

lemma origin (i : A ⟶ B) :
    ∃ o : A ⟶ Comma i, o ≫ Frame.proj = i ∧ o ≫ Frame.tip = 𝟙 A ∧
      o ≫ Frame.line = still i :=
  Frame.make 1 i i (𝟙 _) (still i) (stillEnd i 1)
    ((stillEnd i 0).trans (Category.id_comp i).symm)

lemma fiber (i : A ⟶ B) (x : Vertex B) :
    ∃ k : elements i x ⟶ Comma i, k ≫ Frame.proj = SSet.const x ∧
      k ≫ Frame.tip = objects i x ∧ k ≫ Frame.line = arrows i x :=
  Frame.make 1 i _ _ _ ((endsOf (𝟙 (elements i x))).2.trans (comp_const _ _))
    (endsOf (𝟙 (elements i x))).1

lemma contraction {i : A ⟶ B} {o : A ⟶ Comma i}
    (oproj : o ≫ Frame.proj = i) (ot : o ≫ Frame.tip = 𝟙 A)
    (ol : o ≫ Frame.line = still i)
    {x : Vertex B} {k : elements i x ⟶ Comma i}
    (kp : k ≫ Frame.proj = SSet.const x) (kt : k ≫ Frame.tip = objects i x)
    (kl : k ≫ Frame.line = arrows i x) :
    ∃ η : elements i x ⟶ Arr (Comma i), η ≫ src _ = objects i x ≫ o ∧ η ≫ tgt _ = k ∧
      η ≫ act Frame.tip = still (objects i x) ∧ η ≫ act Frame.proj = arrows i x := by
  let a := arrows i x
  have s : a ≫ src B = objects i x ≫ i := (endsOf (𝟙 (elements i x))).1
  have t : a ≫ tgt B = SSet.const x :=
    (endsOf (𝟙 (elements i x))).2.trans (comp_const _ _)
  obtain ⟨w,l,r⟩ := Square.glue (deg 0 a) (deg 0 a) rfl
  obtain ⟨η,p,q,h⟩ := Frame.arrowMake 1 i a (still (objects i x)) w
    (by change w ≫ act (tgt B) = _; rw [← Square.right,l,degId 0 a 0 (.inl rfl)])
    (by change w ≫ act (src B) = _; rw [← Square.left,r,degStart,s,stillPost])
  refine ⟨η,?_,?_,q,p⟩
  · apply Frame.ext
    · rw [src,← ev,p,Category.assoc,oproj]; exact s
    · rw [src,← ev,q,stillEnd,Category.assoc,ot,Category.comp_id]
    · rw [src,← ev,h,← Square.bottom,l,degStart,s,Category.assoc,ol,stillPre]
  · apply Frame.ext
    · rw [src] at s
      rw [tgt,← ev,p,kp]; exact t
    · rw [tgt,← ev,q,stillEnd,kt]
    · rw [tgt,← ev,h,← Square.top,r,degId 0 a 0 (.inl rfl),kl]


lemma swapConst (e : J ⟶ Arr E) :
    Border.swap (SSet.const (X := T) (Named (turn e))) = fst J T ≫ e := by
  apply uncurry_injective
  rw [Border.swap,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry,turn,
    uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_natural_left]
  rfl

lemma pathOfSquare {f : J ⟶ E} {y : Vertex E} {a b : J ⟶ Arr E}
    (w : J ⟶ Arr (Arr E)) (s : w ≫ src _ = a) (t : w ≫ tgt _ = b)
    (l : w ≫ act (src E) = still f)
    (r : w ≫ act (tgt E) = SSet.const (frozen Δ[1] y)) :
    ∃ H : T ⊗ Δ[1] ⟶ Arr (Mapping J E),
      ι₀ ≫ H = SSet.const (Named (turn a)) ∧ ι₁ ≫ H = SSet.const (Named (turn b)) ∧
      H ≫ src _ = SSet.const (Named f) ∧ H ≫ tgt _ = SSet.const (frozen J y) := by
  obtain ⟨h,e⟩ := swapSurj ((β_ J Δ[1]).hom ≫ uncurry w)
  refine ⟨snd _ _ ≫ h,?_,?_,?_,?_⟩
  · apply swapInj
    rw [← Category.assoc,swapLeft,swapConst,e,← Category.assoc]
    change (fst J T ≫ MappingCore.atEnd 0 J) ≫ uncurry w = _
    rw [Category.assoc,end_uncurry]; exact congrArg (fst J T ≫ ·) s
  · apply swapInj
    rw [← Category.assoc,swapLeft,swapConst,e,← Category.assoc]
    change (fst J T ≫ MappingCore.atEnd 1 J) ≫ uncurry w = _
    rw [Category.assoc,end_uncurry]; exact congrArg (fst J T ≫ ·) t
  · have u : h ≫ src _ = SSet.const (Named f) := by
      apply uncurry_injective
      rw [src,← swapEnd,e,Category.assoc,← uncurry_natural_right,
        show w ≫ (ihom Δ[1]).map (evalAt E 1 0) = _ from l,still,uncurry_curry,
        constName,uncurry_natural_left,name,uncurry_curry]
      rfl
    rw [Category.assoc,u,comp_const]
  · have u : h ≫ tgt _ = SSet.const (frozen J y) := by
      apply (swappedEnd h 1 y).mp
      rw [e,Category.assoc,← uncurry_natural_right,
        show w ≫ (ihom Δ[1]).map (evalAt E 1 1) = _ from r,frozenEq,comp_const]
    rw [Category.assoc,u,comp_const]

lemma squareTransfer [E.Quasicategory] (f : J ⟶ E) (c d : Vertex (Mot.cocones f))
    (eq : d.val.1 = c.val.1)
    (w : J ⟶ Arr (Arr E)) (s : w ≫ src _ = Mot.legs f c) (t : w ≫ tgt _ = Mot.legs f d)
    (l : w ≫ act (src E) = still f)
    (r : w ≫ act (tgt E) = SSet.const (frozen Δ[1] c.val.1)) :
    IsColimit f c ↔ IsColimit f d := by
  have ha : apex f d = apex f c := eq
  rw [isColimit_iff,isColimit_iff]
  apply forall_congr'
  intro x
  obtain ⟨a,u,ua,ub,uc⟩ := compositeCocone f c x
  have aux := compositeCocone f d x
  rw [ha] at aux ⊢
  obtain ⟨b,v,va,vb,vc⟩ := aux
  have := mappingKan (apex f c) x
  have := mappingKan (Named f) ((diagonal J E).app _ x)
  have hu : WeakEquivalence a ↔ WeakEquivalence b := by
    rw [weakIso,weakIso]
    apply moveIso
    obtain ⟨H,h₀,h₁,hs,ht⟩ := pathOfSquare (T := mappingSpace (apex f c) x) w s t l r
    rw [legsName] at h₀ h₁
    refine compareTriangles u v uc vc (ub.trans vb.symm) H (h₀.trans ua.symm)
      (h₁.trans va.symm) hs ?_
    rw [← Category.assoc u,← (faceEnds u).2.2,ua,← Category.assoc,comp_const, const_comp]
    have h := (barEnds c pt).2
    rw [const_comp,const_comp] at h
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at k
    rw [show (tgt _).app _ c.val.2 = frozen J c.val.1 from k]
    exact ht
  constructor
  · rintro ⟨z,g,hz,h₀,h₁,h₂⟩
    exact ⟨b,v,hu.mp (comparisonWeak hz g u h₂ uc (h₀.trans ua.symm) (h₁.trans ub.symm)),va,vb,vc⟩
  · rintro ⟨z,g,hz,h₀,h₁,h₂⟩
    exact ⟨a,u,hu.mpr (comparisonWeak hz g v h₂ vc (h₀.trans va.symm) (h₁.trans vb.symm)),ua,ub,uc⟩

lemma triangleTransfer [E.Quasicategory] (f : J ⟶ E) (c d : Vertex (Mot.cocones f))
    (eq : d.val.1 = c.val.1) (z : J ⟶ Tri E)
    (l : z ≫ edgeRestriction E 2 = still f)
    (r : z ≫ edgeRestriction E 0 = Mot.legs f d)
    (m : z ≫ edgeRestriction E 1 = Mot.legs f c)
    (t : Mot.legs f c ≫ tgt E = SSet.const c.val.1) :
    IsColimit f c ↔ IsColimit f d := by
  obtain ⟨w,a,b⟩ := Square.glue (deg 1 (Mot.legs f c)) z
    ((degId 1 _ 1 (.inl rfl)).trans m.symm)
  apply squareTransfer f c d eq w
  · rw [← Square.bottom,a,degId 1 _ 2 (.inr rfl)]
  · rw [← Square.top,b,r]
  · rw [← Square.left,b,l]
  · rw [← Square.right,a,Contraction.deg1 _ _ t]

/-- A square with two adjacent identity edges identifies the two
remaining cocones up to homotopy relative to their endpoints. -/
lemma naturalityTransfer [E.Quasicategory] (f : J ⟶ E) (c d : Vertex (Mot.cocones f))
    (eq : d.val.1 = c.val.1) (w : J ⟶ Arr (Arr E))
    (s : w ≫ src _ = still f) (t : w ≫ tgt _ = Mot.legs f c)
    (l : w ≫ act (src E) = still f) (r : w ≫ act (tgt E) = Mot.legs f d)
    (dt : Mot.legs f d ≫ tgt E = SSet.const d.val.1) :
    IsColimit f c ↔ IsColimit f d := by
  let m := Square.tri w 0 ≫ edgeRestriction E 1
  have ms : m ≫ src E = f := by
    unfold m; rw [(faceEnds _).1,Square.bottom,s,src,stillEnd]
  have mt : m ≫ tgt E = SSet.const d.val.1 := by
    unfold m; rw [(faceEnds _).2.1,Square.right,r,dt]
  obtain ⟨q,hq,ql⟩ := realizeCocone f d.val.1 m ms mt
  have qt : Mot.legs f q ≫ tgt E = SSet.const q.val.1 := by rw [ql,hq,mt]
  exact (triangleTransfer f q c (eq.symm.trans hq.symm) (Square.tri w 1)
    ((Square.left w).trans l) ((Square.top w).trans t)
    ((Square.seam w).symm.trans ql.symm) qt).symm.trans
    (triangleTransfer f q d hq.symm (Square.tri w 0) ((Square.bottom w).trans s)
      ((Square.right w).trans r) ql.symm qt)

def UniversalFibers (i : A ⟶ B) (p : B ⟶ E) (H : Comma i ⟶ Arr E) : Prop :=
  ∀ (x : Vertex B) (k : elements i x ⟶ Comma i),
    k ≫ Frame.proj = SSet.const x → k ≫ Frame.tip = objects i x → k ≫ Frame.line = arrows i x →
    ∃ c : Vertex (Mot.cocones ((objects i x ≫ i) ≫ p)),
      c.val.1 = p.app _ x ∧ Mot.legs _ c = k ≫ H ∧ IsColimit _ c

theorem recover [E.Quasicategory] (i : A ⟶ B) (p : B ⟶ E) (H : Comma i ⟶ Arr E)
    (s : H ≫ src E = Frame.tip ≫ i ≫ p) (t : H ≫ tgt E = Frame.proj ≫ p)
    (idH : ∀ o : A ⟶ Comma i, o ≫ Frame.proj = i → o ≫ Frame.tip = 𝟙 A →
      o ≫ Frame.line = still i → o ≫ H = still (i ≫ p))
    (h : UniversalFibers i p H) : PointwiseExtension i p := by
  intro x
  obtain ⟨o,oproj,ot,ol⟩ := origin i
  obtain ⟨k,kp,kt,kl⟩ := fiber i x
  obtain ⟨η,ηs,ηt,u,v⟩ := contraction oproj ot ol kp kt kl
  obtain ⟨c,cx,cl,hc⟩ := h x k kp kt kl
  have asrc : arrows i x ≫ src B = objects i x ≫ i := (endsOf (𝟙 (elements i x))).1
  have atgt : arrows i x ≫ tgt B = SSet.const x :=
    (endsOf (𝟙 (elements i x))).2.trans (comp_const _ _)
  have dt : (arrows i x ≫ act p) ≫ tgt E = SSet.const (p.app _ x) := by
    rw [tgt,ev,atgt,const_comp]
  obtain ⟨d,dx,dl⟩ := realizeCocone ((objects i x ≫ i) ≫ p) (p.app _ x) (arrows i x ≫ act p)
    (by rw [src,ev,asrc]) dt
  refine ⟨d,dx,dl,(naturalityTransfer _ c d (dx.trans cx.symm) (η ≫ act H) ?_ ?_ ?_ ?_ ?_).mp hc⟩
  · rw [src,ev,ηs,Category.assoc,idH _ oproj ot ol,stillPre,Category.assoc]
  · rw [tgt,ev,ηt,cl]
  · rw [actComp,s,← actComp,u,stillPost,Category.assoc]
  · rw [actComp,t,← actComp,v,dl]
  · rw [dl,dx,dt]

variable {U : SSet.{u}}

/-- Postcompose a family of arrows along a prescribed deformation of
their targets, relative to an arbitrary stationary subobject. -/
lemma pushSquare [B.Quasicategory] (j : U ⟶ T) [Mono j]
    (a b : T ⟶ Arr B) (h : a ≫ tgt B = b ≫ src B)
    (fix : j ≫ b = still (j ≫ a ≫ tgt B)) :
    ∃ w : T ⟶ Arr (Arr B), w ≫ src _ = a ∧ w ≫ act (src B) = still (a ≫ src B) ∧
      w ≫ act (tgt B) = b ∧ j ≫ w = still (j ≫ a) := by
  let v := still (j ≫ a)
  obtain ⟨l,l₂,l₀,lj⟩ := liftSpine j a b (Square.tri v 0) h
    (by rw [Square.bottom,src]; exact stillEnd _ 0)
    (by rw [Square.right,fix]; unfold v; rw [stillPost,Category.assoc])
  obtain ⟨r,r₂,r₁,rj⟩ := liftLeft j (still (a ≫ src B)) (l ≫ edgeRestriction B 1)
    (Square.tri v 1)
    (by rw [(faceEnds l).1,l₂,src,stillEnd])
    (Elements.Frozen.good (Elements.stillFrozen _))
    (by rw [Square.left,stillPre]; unfold v; rw [stillPost,Category.assoc])
    (by rw [← Category.assoc,lj,Square.seam])
  obtain ⟨w,p,q⟩ := Square.glue l r r₁.symm
  exact ⟨w,(Square.bottom w).symm.trans (by rw [p,l₂]),
    (Square.left w).symm.trans (by rw [q,r₂]),(Square.right w).symm.trans (by rw [p,l₀]),
    Square.ext (by rw [Square.triPre,p,lj]) (by rw [Square.triPre,q,rj])⟩

theorem push [B.Quasicategory] (i : A ⟶ B) (j : U ⟶ T) [Mono j]
    (k : T ⟶ Comma i) (b : T ⟶ Arr B) (h : b ≫ src B = k ≫ Frame.proj)
    (fix : j ≫ b = still (j ≫ k ≫ Frame.proj)) :
    ∃ η : T ⟶ Arr (Comma i), η ≫ src _ = k ∧ η ≫ act Frame.tip = still (k ≫ Frame.tip) ∧
      η ≫ act Frame.proj = b ∧ j ≫ η = still (j ≫ k) := by
  have s : (k ≫ Frame.line) ≫ src B = (k ≫ Frame.tip) ≫ i := (Frame.sides k).2
  have t : (k ≫ Frame.line) ≫ tgt B = k ≫ Frame.proj := (Frame.sides k).1
  obtain ⟨w,w₀,l,r,e⟩ := pushSquare j (k ≫ Frame.line) b (t.trans h.symm) (by rw [t,fix])
  obtain ⟨η,p,q,z⟩ := Frame.arrowMake 1 i b (still (k ≫ Frame.tip)) w r
    (by rw [stillPost,← s]; exact l)
  refine ⟨η,?_,q,p,?_⟩
  · apply Frame.ext
    · rw [src,← ev,p]; exact h
    · rw [src,← ev,q,stillEnd]
    · rw [src,← ev,z]; exact w₀
  · apply Frame.arrowExt
    · rw [Category.assoc,p,fix,stillPost,Category.assoc]
    · rw [Category.assoc,q,stillPre,stillPost,Category.assoc]
    · rw [Category.assoc,z,e,stillPost,Category.assoc]


variable {K : SSet.{u}}

def atParam (J : SSet.{u}) (t : Vertex K) : J ⟶ J ⊗ K :=
  CartesianMonoidalCategory.lift (𝟙 J) (SSet.const t)

def ConeAt (f : J ⟶ E) (y : Vertex E) (e : J ⟶ Arr E) : Prop :=
  ∃ c : Vertex (Mot.cocones f), c.val.1 = y ∧ Mot.legs f c = e ∧ IsColimit f c

lemma paramName (b : J ⊗ K ⟶ E) (t : Vertex K) :
    (curry b).app _ t = Named (atParam J t ≫ b) := by
  have h : SSet.const (X := pt) t ≫ curry b = name (atParam J t ≫ b) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,name,uncurry_curry]
    rfl
  rw [const_comp] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  rw [constVertex] at e
  exact e

lemma paramSwap (e : K ⟶ Arr (Mapping J E)) (t : Vertex K) :
    atParam J t ≫ Border.swap e = turn (unname (e.app _ t)) := by
  have h := swapConst (T := pt) (turn (unname (e.app _ t)))
  rw [turnTwice,namedUnname,← const_comp,swapLeft] at h
  exact congrArg ((ρ_ J).inv ≫ ·) h

lemma conePin (z : Vertex (Total 0 J E)) (f : J ⟶ E)
    (e : Frame.proj.app _ z = Named f) :
    Relative.Initial z ↔ ConeAt f (Frame.tip.app _ z) (turn (unname (Frame.line.app _ z))) := by
  constructor
  · intro h
    have aux (p : E ⟶ Mapping J E) (hp : SSet.const (Frame.proj.app _ z) = p) :
        ∃ c : Vertex (paths p (diagonal J E)), c.val.1 = Frame.tip.app _ z ∧
          c.val.2 = Frame.line.app _ z ∧ Universal 0 c := by
      subst p
      exact ⟨Frame.pin z,rfl,rfl,h⟩
    obtain ⟨c,a,b,d⟩ := aux (fixedDiagram f) (by rw [e,fixedDiagram,← constName])
    exact ⟨c,a,congrArg (fun x => turn (unname x)) b,d⟩
  · rintro ⟨c,y,l,h⟩
    apply Relative.initialOfCone f c h z e y.symm
    rw [← legsName,l,turnTwice,namedUnname]

lemma coneFamily (z : K ⟶ Total 0 J E) (b : J ⊗ K ⟶ E)
    (e : z ≫ Frame.proj = curry b) (t : Vertex K) :
    Relative.Initial (z.app _ t) ↔ ConeAt (atParam J t ≫ b) ((z ≫ Frame.tip).app _ t)
      (atParam J t ≫ Border.swap (z ≫ Frame.line)) := by
  rw [paramSwap]
  apply conePin
  change (z ≫ Frame.proj).app _ t = _
  rw [e,paramName]

/-- The vertex case of the simplex induction, allowing any relative
parameter object. Only first vertices of missing simplices matter. -/
theorem vertex [E.Quasicategory] (hJ : Small.{v} J.N) (he : HasSmallColimits.{u,v} E)
    (b : J ⊗ K ⟶ E) (S : K.Subcomplex)
    (p : (S : SSet) ⟶ E) (H : J ⊗ (S : SSet) ⟶ Arr E)
    (s : H ≫ src E = (J ◁ S.ι) ≫ b) (t : H ≫ tgt E = snd _ _ ≫ p)
    (P : Vertex K → Prop)
    (start : ∀ (n : ℕ) (x : K _⦋n+1⦌), x ∉ S.obj _ → P (Relative.FirstPoint x))
    (init : ∀ k : Vertex (S : SSet), P k.val →
      ConeAt (atParam J k.val ≫ b) (p.app _ k) (atParam J k ≫ H)) :
    ∃ (d : K ⟶ E) (L : J ⊗ K ⟶ Arr E), L ≫ src E = b ∧ L ≫ tgt E = snd _ _ ≫ d ∧
      S.ι ≫ d = p ∧ (J ◁ S.ι) ≫ L = H ∧
      ∀ k : Vertex K, P k → ConeAt (atParam J k ≫ b) (d.app _ k) (atParam J k ≫ L) := by
  obtain ⟨w,hw⟩ := swapSurj H
  obtain ⟨a,ap,atip,al⟩ := Frame.make 0 (diagonal J E) (S.ι ≫ curry b) p w
    (by apply uncurry_injective
        change uncurry (w ≫ evalAt _ 1 0) = _
        rw [← swapEnd,hw,uncurry_natural_left,uncurry_curry]; exact s)
    (by apply uncurry_injective
        change uncurry (w ≫ evalAt _ 1 1) = _
        rw [← swapEnd,hw,diagonal,uncurry_natural_left,uncurry_curry,t]; rfl)
  have hi (k : Vertex (S : SSet)) (hk : P k.val) : Relative.Initial (a.app _ k) := by
    apply (conePin _ (atParam J k.val ≫ b) (by
      change (a ≫ Frame.proj).app _ k = _
      rw [ap]; exact paramName b k.val)).mpr
    change ConeAt _ ((a ≫ Frame.tip).app _ k) (turn (unname ((a ≫ Frame.line).app _ k)))
    rw [atip,al,← paramSwap,hw]
    exact init k hk
  obtain ⟨z,u,v,hz⟩ := Relative.extend J (curry b) S a ap P start hi (fun k _ => he _ hJ _)
  refine ⟨z ≫ Frame.tip,Border.swap (z ≫ Frame.line),?_,?_,?_,?_,
    fun k hk => (coneFamily z b u k).mp (hz k hk)⟩
  · rw [src,swapEnd,show (z ≫ Frame.line) ≫ evalAt _ 1 0 = _ from (Frame.sides z).1,u,
      uncurry_curry]
  · have side : (z ≫ Frame.line) ≫ evalAt _ 1 1 = (z ≫ Frame.tip) ≫ diagonal J E := (Frame.sides z).2
    rw [tgt,swapEnd,side]
    change uncurry ((z ≫ Frame.tip) ≫ curry (snd J E)) = _
    rw [uncurry_natural_left,uncurry_curry]; rfl
  · rw [← Category.assoc,v,atip]
  · rw [← swapLeft,← Category.assoc,v,al,hw]


namespace Cylinder
open Pointwise (flip)
local notation "F" => Pointwise.flip

lemma triangle [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (j : U ⟶ T) [Mono j] (a b : T ⟶ Arr A) (c : U ⟶ Tri A) (d : T ⟶ Tri B)
    (i : Fin 3) (hi : i = 1 ∨ i = 2)
    (h : a ≫ tgt A = b ≫ (if i = 1 then src A else tgt A))
    (good : i = 2 → Good ((F T A 1).symm b))
    (l : c ≫ edgeRestriction A (if i = 1 then 2 else 1) = j ≫ a)
    (r : c ≫ edgeRestriction A 0 = j ≫ b)
    (u : d ≫ edgeRestriction B (if i = 1 then 2 else 1) = a ≫ act p)
    (v : d ≫ edgeRestriction B 0 = b ≫ act p)
    (w : c ≫ (ihom Δ[2]).map p = j ≫ d) :
    ∃ z : T ⟶ Tri A, z ≫ edgeRestriction A (if i = 1 then 2 else 1) = a ∧
      z ≫ edgeRestriction A 0 = b ∧ j ≫ z = c ∧ z ≫ (ihom Δ[2]).map p = d := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : Mapping T A ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping U A := q.fst
  let g : q.pt ⟶ Mapping T B := q.snd
  have : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner j p q
  have e : π ≫ f = (MonoidalClosed.pre j).app A := q.π_fst
  have k : π ≫ g = (ihom T).map p := q.π_snd
  have point : ∃ y : q.pt _⦋2⦌, f.app _ y = (F U A 2).symm c ∧ g.app _ y = (F T B 2).symm d := by
    have cp : SSet.yonedaEquiv.symm ((F U A 2).symm c) ≫ (ihom U).map p =
        SSet.yonedaEquiv.symm ((F T B 2).symm d) ≫ (MonoidalClosed.pre j).app B := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
        ← flip_map,w,pre_flip]
    let y := q.isPullback.lift _ _ cp
    refine ⟨SSet.yonedaEquiv y,?_,?_⟩
    · rw [← SSet.yonedaEquiv_comp,show y ≫ f = _ from q.isPullback.lift_fst _ _ cp,
        Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp,show y ≫ g = _ from q.isPullback.lift_snd _ _ cp,
        Equiv.apply_symm_apply]
  obtain ⟨y,yf,yg⟩ := point
  have face (m : Fin 3) (x : T ⟶ Arr A) (s : c ≫ edgeRestriction _ m = j ≫ x)
      (t : d ≫ edgeRestriction _ m = x ≫ act p) :
      q.pt.δ m y = π.app _ ((F T A 1).symm x) := by
    apply SSet.yonedaEquiv.symm.injective
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,δ_naturality_apply,yf,face_flip,s,
        ← ConcreteCategory.comp_apply,← NatTrans.comp_app,e,pre_flip]
    · change _ ≫ g = _ ≫ g
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,δ_naturality_apply,yg,face_flip,t,
        ← ConcreteCategory.comp_apply,← NatTrans.comp_app,k,← flip_map]
  have fill : ∃ z : (Mapping T A) _⦋2⦌,
      (Mapping T A).δ (if i = 1 then 2 else 1) z = (F T A 1).symm a ∧
      (Mapping T A).δ 0 z = (F T A 1).symm b ∧ π.app _ z = y := by
    rcases hi with rfl|rfl
    · obtain ⟨z,lz,rz,hz⟩ := lift21 π y ((F T A 1).symm b) ((F T A 1).symm a)
        ((endpoint_iff a b 0 1).mpr h).symm (face 0 b r v).symm (face 2 a l u).symm
      exact ⟨z,rz,lz,hz⟩
    · obtain ⟨z,lz,rz,hz⟩ := relativeRight π _ ((F T A 1).symm a) (good rfl)
        ((endpoint_iff a b 0 0).mpr h) y (face 0 b r v) (face 1 a l u)
      exact ⟨z,rz,lz,hz⟩
  obtain ⟨z,lz,rz,hz⟩ := fill
  refine ⟨F T A 2 z,?_,?_,?_,?_⟩
  · apply (F _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,lz]
  · apply (F _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,rz]
  · rw [← flip_pre,← e,NatTrans.comp_app,ConcreteCategory.comp_apply,hz,yf,Equiv.apply_symm_apply]
  · apply (F _ _ 2).symm.injective
    rw [flip_map,Equiv.symm_apply_apply,← k,NatTrans.comp_app,ConcreteCategory.comp_apply,hz,yg]


lemma triPost (w : T ⟶ Arr (Arr A)) (p : A ⟶ B) (i : Fin 2) :
    Square.tri (w ≫ act (act p)) i = Square.tri w i ≫ (ihom Δ[2]).map p := by
  apply uncurry_injective
  rw [Square.tri,uncurry_curry,uncurry_natural_right,Square.tri,uncurry_curry,
    Square.raw,Square.raw,act,act,uncurry_natural_right,uncurry_natural_right,
    Category.assoc,Category.assoc]

lemma square [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (j : U ⟶ T) [Mono j] (a b d : T ⟶ Arr A)
    (w : U ⟶ Arr (Arr A)) (v : T ⟶ Arr (Arr B))
    (l : a ≫ tgt A = d ≫ src A) (r : d ≫ tgt A = b ≫ tgt A)
    (good : Good ((F T A 1).symm b))
    (ws : w ≫ src _ = j ≫ a) (wt : w ≫ tgt _ = j ≫ b) (wd : w ≫ act (tgt A) = j ≫ d)
    (vs : v ≫ src _ = a ≫ act p) (vt : v ≫ tgt _ = b ≫ act p)
    (vd : v ≫ act (tgt B) = d ≫ act p) (eq : w ≫ act (act p) = j ≫ v) :
    ∃ z : T ⟶ Arr (Arr A), z ≫ src _ = a ∧ z ≫ tgt _ = b ∧ z ≫ act (tgt A) = d ∧
      j ≫ z = w ∧ z ≫ act (act p) = v := by
  have h (i) : Square.tri w i ≫ (ihom Δ[2]).map p = j ≫ Square.tri v i := by
    rw [← triPost,eq,Square.triPre]
  obtain ⟨x,x₂,x₀,xj,xp⟩ := triangle p j a d (Square.tri w 0) (Square.tri v 0) 1
    (.inl rfl) l (by simp) ((Square.bottom w).trans ws) ((Square.right w).trans wd)
    ((Square.bottom v).trans vs) ((Square.right v).trans vd) (h 0)
  have tx : (x ≫ edgeRestriction _ 1) ≫ tgt A = b ≫ tgt A := by rw [(faceEnds x).2.1,x₀,r]
  obtain ⟨y,y₁,y₀,yj,yp⟩ := triangle p j (x ≫ edgeRestriction _ 1) b
    (Square.tri w 1) (Square.tri v 1) 2 (.inr rfl) tx (fun _ => good)
    (by rw [← Category.assoc,xj]; exact (Square.seam w).symm) ((Square.top w).trans wt)
    (by rw [← postFace,xp]; exact (Square.seam v).symm) ((Square.top v).trans vt) (h 1)
  obtain ⟨z,z₀,z₁⟩ := Square.glue x y y₁.symm
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · rw [← Square.bottom,z₀]; exact x₂
  · rw [← Square.top,z₁,y₀]
  · rw [← Square.right,z₀,x₀]
  · apply Square.ext <;> rw [Square.triPre] <;> first | rw [z₀,xj] | rw [z₁,yj]
  · apply Square.ext <;> rw [triPost] <;> first | rw [z₀,xp] | rw [z₁,yp]


abbrev endPt : (𝟙_ SSet.{u}) ⟶ Δ[1] := atVertex 1 1

instance : Mono endPt.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y _; cases x; cases y; rfl

def readPt (A : SSet.{u}) : Mapping pt A ⟶ A :=
  (λ_ _).inv ≫ uncurry (𝟙 (Mapping pt A))

lemma readPre (A : SSet.{u}) :
    (MonoidalClosed.pre endPt).app A ≫ readPt A = tgt A := by
  rw [readPt,leftUnitor_inv_naturality_assoc,← uncurry_natural_left,Category.comp_id,← Category.id_comp ((MonoidalClosed.pre endPt).app A),uncurry_pre_app]
  rfl

lemma readDiag (A : SSet.{u}) : readPt A ≫ diagonal pt A = 𝟙 _ := by
  apply uncurry_injective
  rw [diagonal,uncurry_natural_left,uncurry_curry,readPt]
  change ((λ_ (Mapping pt A)).hom ≫ (λ_ (Mapping pt A)).inv) ≫ uncurry (𝟙 (Mapping pt A)) = _
  rw [Iso.hom_inv_id,Category.id_comp]

lemma readMap (p : A ⟶ B) : readPt A ≫ p = (ihom pt).map p ≫ readPt B := by
  rw [readPt,readPt,leftUnitor_inv_naturality_assoc,← uncurry_natural_left,Category.comp_id,
    Category.assoc,← uncurry_natural_right,Category.id_comp]

variable {p : A ⟶ B} (q : Border.Rel endPt p)
abbrev restMap : q.pt ⟶ Mapping pt A := q.fst
abbrev headMap : q.pt ⟶ A := restMap q ≫ readPt A
abbrev pathMap : q.pt ⟶ Arr B := q.snd
abbrev projection : Arr A ⟶ q.pt := q.π

lemma headEq : projection q ≫ headMap q = tgt A := by
  have h : projection q ≫ restMap q = (MonoidalClosed.pre endPt).app A := q.π_fst
  rw [headMap,← Category.assoc,h,readPre]

lemma pathEq : projection q ≫ pathMap q = act p := q.π_snd

lemma commutes : headMap q ≫ p = pathMap q ≫ tgt B := by
  have h : restMap q ≫ (ihom pt).map p = pathMap q ≫ (MonoidalClosed.pre endPt).app B :=
    q.isPullback.w
  rw [headMap,Category.assoc,readMap,← Category.assoc,h,Category.assoc,readPre]

lemma unique {x y : T ⟶ q.pt} (h : x ≫ headMap q = y ≫ headMap q)
    (k : x ≫ pathMap q = y ≫ pathMap q) : x = y := by
  apply q.hom_ext _ k
  have e := congrArg (· ≫ diagonal pt A) h
  rw [headMap,Category.assoc,Category.assoc,readDiag,Category.comp_id,
    Category.assoc,Category.assoc,readDiag,Category.comp_id] at e
  exact e

lemma localAt [A.Quasicategory] [B.Quasicategory] [InnerFibration p]
    (x : Vertex (Arr A)) (y : Vertex A) :
    Local (projection q) x (frozen Δ[1] y) := by
  intro T S w b s t l r k
  let d := b ≫ act (headMap q)
  let v := b ≫ act (pathMap q)
  have endpt (i : Fin 2) (z : Vertex (Arr A))
      (e : b ≫ evalAt _ 1 i = SSet.const ((projection q).app _ z)) :
      d ≫ evalAt A 1 i = SSet.const z ≫ tgt A ∧
      v ≫ evalAt _ 1 i = SSet.const z ≫ act p := by
    unfold d v
    rw [ev,ev,e,← const_comp,Category.assoc,Category.assoc,headEq,pathEq]
    exact ⟨rfl,rfl⟩
  have fix : Good ((F T A 1).symm (SSet.const (frozen Δ[1] y))) := by
    have h : SSet.const (X := T) (frozen Δ[1] y) = still (SSet.const y) := by
      apply uncurry_injective
      rw [frozenEq,still,uncurry_curry,comp_const]
    rw [h]
    exact Elements.Frozen.good (Elements.stillFrozen _)
  obtain ⟨z,zs,zt,zd,zj,zp⟩ := square p S.ι _ _ d w v (endpt 0 x l).1.symm
    (endpt 1 _ r).1 fix s t
    (by unfold d; rw [← Category.assoc,← k,actComp,headEq])
    (endpt 0 _ l).2 (endpt 1 _ r).2
    (by unfold v d; rw [actComp,actComp,commutes])
    (by unfold v; rw [← Category.assoc,← k,actComp,pathEq])
  refine ⟨z,zs,zt,zj,?_⟩
  apply uncurry_injective
  apply unique q
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (by change (z ≫ act _) ≫ act _ = d; rw [actComp,headEq,zd])
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (by change (z ≫ act _) ≫ act _ = v; rw [actComp,pathEq,zp])


lemma combine (a : T ⟶ A) (b : T ⟶ Arr B) (h : a ≫ p = b ≫ tgt B) :
    ∃ z : T ⟶ q.pt, z ≫ headMap q = a ∧ z ≫ pathMap q = b := by
  have u (C : SSet.{u}) : diagonal pt C ≫ readPt C = 𝟙 C := by
    rw [readPt,leftUnitor_inv_naturality_assoc,← uncurry_natural_left,Category.comp_id,
      diagonal,uncurry_curry]
    exact (λ_ C).inv_hom_id
  have e : (a ≫ diagonal pt A) ≫ (ihom pt).map p = b ≫ (MonoidalClosed.pre endPt).app B := by
    rw [Category.assoc,← diagNat,← Category.assoc,h,← readPre,Category.assoc,Category.assoc,readDiag,
      Category.comp_id]
  let z := q.isPullback.lift _ _ e
  have k : z ≫ restMap q = a ≫ diagonal pt A := q.isPullback.lift_fst _ _ e
  exact ⟨z,by rw [headMap,← Category.assoc,k,Category.assoc,u,Category.comp_id],
    q.isPullback.lift_snd _ _ e⟩

abbrev lastPoint {n : ℕ} (x : T _⦋n⦌) : Vertex T :=
  (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))

/-- Backward extension over a cylinder. Every missing simplex ends
where the prescribed lift is stationary. -/
theorem extend [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _)
    (a : T ⟶ A) (b : T ⟶ Arr B) (c : (S : SSet) ⟶ Arr A)
    (h : a ≫ p = b ≫ tgt B)
    (t : c ≫ tgt A = S.ι ≫ a) (w : c ≫ act p = S.ι ≫ b)
    (fix : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      c.app _ ⟨lastPoint x,all _⟩ = frozen Δ[1] (a.app _ (lastPoint x))) :
    ∃ d : T ⟶ Arr A, d ≫ tgt A = a ∧ d ≫ act p = b ∧ S.ι ≫ d = c := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom endPt p
  have : InnerFibration (projection q) := SSet.innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner endPt p q
  obtain ⟨z,l,r⟩ := combine q a b h
  have eq : c ≫ projection q = S.ι ≫ z := by
    apply unique q
    · rw [Category.assoc,headEq,t,Category.assoc,l]
    · rw [Category.assoc,pathEq,w,Category.assoc,r]
  let v (x : Vertex T) := c.app _ ⟨x,all x⟩
  have hv (x : Vertex T) : (projection q).app _ (v x) = z.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eq _) (⟨x,all x⟩ : Vertex (S : SSet))
  obtain ⟨d,e,k,_⟩ := relativeLift (projection q) z S c eq v hv (fun _ => rfl)
    (by
      intro n x hx
      change Local _ _ (c.app _ ⟨lastPoint x,all _⟩)
      rw [fix n x hx]
      exact localAt q _ _)
  exact ⟨d,by rw [← headEq q,← Category.assoc,e,l],
    by rw [← pathEq q,← Category.assoc,e,r],k⟩


lemma total [E.Quasicategory] (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _)
    (a : T ⟶ E) (c : (S : SSet) ⟶ Arr E) (t : c ≫ tgt E = S.ι ≫ a)
    (fix : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      c.app _ ⟨lastPoint x,all _⟩ = frozen Δ[1] (a.app _ (lastPoint x))) :
    ∃ d : T ⟶ Arr E, d ≫ tgt E = a ∧ S.ι ≫ d = c := by
  have : InnerFibration (toUnit E) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  have : pt.KanComplex := unitKan
  have : pt.Quasicategory := inferInstance
  obtain ⟨d,e,_,h⟩ := extend (toUnit E) S all a (still (toUnit T)) c
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) t (by
      apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_natural_left,still,uncurry_curry]
      apply SemiCartesianMonoidalCategory.toUnit_unique) fix
  exact ⟨d,e,h⟩

lemma pair [E.Quasicategory] (f : T ⟶ E) (a : T ⟶ Arr E)
    (s : a ≫ src E = f) (d : T ⟶ Arr E) (t : a ≫ tgt E = d ≫ tgt E)
    (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _) (w : (S : SSet) ⟶ Arr (Arr E))
    (wt : w ≫ tgt _ = S.ι ≫ a) (wl : w ≫ act (src E) = still (S.ι ≫ f))
    (wr : w ≫ act (tgt E) = S.ι ≫ d)
    (fix : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      w.app _ ⟨lastPoint x,all _⟩ = frozen Δ[1] (a.app _ (lastPoint x))) :
    ∃ H : T ⟶ Arr E, H ≫ src E = f ∧ H ≫ tgt E = d ≫ src E ∧
      S.ι ≫ H = w ≫ src _ := by
  let p := ends (src E) (tgt E)
  have : InnerFibration p := endsInner E
  have : (E ⊗ E).Quasicategory := productQuasi
  let b := curry (CartesianMonoidalCategory.lift (uncurry (still f)) (uncurry d))
  have l : b ≫ act (fst E E) = still f := by
    unfold b; rw [act,← curry_natural_right,lift_fst,curry_uncurry]
  have r : b ≫ act (snd E E) = d := by
    unfold b; rw [act,← curry_natural_right,lift_snd,curry_uncurry]
  have p₀ : p ≫ fst E E = src E := rfl
  have p₁ : p ≫ snd E E = tgt E := rfl
  have e : a ≫ p = b ≫ tgt _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,p₀,tgt,← ev,l,stillEnd,s]
    · rw [Category.assoc,p₁,tgt,← ev,r]; exact t
  have k : w ≫ act p = S.ι ≫ b := by
    apply uncurry_injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      apply congrArg uncurry
      change (w ≫ act p) ≫ act (fst E E) = (S.ι ≫ b) ≫ act (fst E E)
      rw [actComp,p₀,wl,Category.assoc,l,stillPre]
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      apply congrArg uncurry
      change (w ≫ act p) ≫ act (snd E E) = (S.ι ≫ b) ≫ act (snd E E)
      rw [actComp,p₁,wr,Category.assoc,r]
  obtain ⟨z,_,u,v⟩ := extend p S all a b w e wt k fix
  refine ⟨z ≫ src _,?_,?_,by rw [← Category.assoc,v]⟩
  · rw [src,← ev,← p₀,← actComp,u,l,stillEnd]
  · rw [src,← ev,← p₁,← actComp,u,r]


/-- Extend both the apex and the natural transformation backwards.
The cylinder on the indices need not be a product over the apex. -/
theorem solve [E.Quasicategory] (π : J ⟶ T) (f : J ⟶ E) (S : T.Subcomplex)
    (all : ∀ x : Vertex T, x ∈ S.obj _)
    (a : T ⟶ E) (H : J ⟶ Arr E) (s : H ≫ src E = f) (t : H ≫ tgt E = π ≫ a)
    (c : (S : SSet) ⟶ Arr E) (w : (S.preimage π : SSet) ⟶ Arr (Arr E))
    (ct : c ≫ tgt _ = S.ι ≫ a) (wt : w ≫ tgt _ = (S.preimage π).ι ≫ H)
    (wl : w ≫ act (src E) = still ((S.preimage π).ι ≫ f))
    (wr : w ≫ act (tgt E) = S.fromPreimage π ≫ c)
    (fc : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      c.app _ ⟨lastPoint x,all _⟩ = frozen Δ[1] (a.app _ (lastPoint x)))
    (fw : ∀ (n : ℕ) (x : J _⦋n+1⦌), x ∉ (S.preimage π).obj _ →
      w.app _ ⟨lastPoint x,all (π.app _ (lastPoint x))⟩ = frozen Δ[1] (H.app _ (lastPoint x))) :
    ∃ (d : T ⟶ E) (L : J ⟶ Arr E), L ≫ src E = f ∧ L ≫ tgt E = π ≫ d ∧
      S.ι ≫ d = c ≫ src _ ∧ (S.preimage π).ι ≫ L = w ≫ src _ := by
  obtain ⟨z,zt,zc⟩ := total S all a c ct fc
  obtain ⟨L,l,r,h⟩ := pair f H s (π ≫ z) (by rw [Category.assoc,zt,t])
    (S.preimage π) (fun x => all (π.app _ x)) w wt wl
    (by rw [wr,← zc,← Category.assoc,Subcomplex.fromPreimage_ι,Category.assoc]) fw
  exact ⟨z ≫ src _,L,l,r.trans (Category.assoc ..),by rw [← Category.assoc,zc],h⟩

end Cylinder

/-- Apply a parameterized functor to a family of arrows. -/
def applyLine (e : J ⟶ Arr A) (b : A ⊗ K ⟶ E) : J ⊗ K ⟶ Arr E :=
  curry ((α_ _ _ _).inv ≫ (uncurry e ▷ K) ≫ b)

lemma applyEnd (e : J ⟶ Arr A) (b : A ⊗ K ⟶ E) (i : Fin 2) :
    applyLine e b ≫ evalAt E 1 i = ((e ≫ evalAt A 1 i) ▷ K) ≫ b := by
  rw [← end_uncurry,applyLine,uncurry_curry,← end_uncurry]
  rfl

lemma applyVertex (e : J ⟶ Arr A) (b : A ⊗ K ⟶ E) (t : Vertex K) :
    atParam J t ≫ applyLine e b = e ≫ act (atParam A t ≫ b) := by
  apply uncurry_injective
  rw [uncurry_natural_left,applyLine,uncurry_curry,act,uncurry_natural_right]
  rfl

lemma applyParam (e : J ⟶ Arr A) (b : A ⊗ K ⟶ E) (r : T ⟶ K) :
    (J ◁ r) ≫ applyLine e b = applyLine e ((A ◁ r) ≫ b) := by
  apply uncurry_injective
  rw [uncurry_natural_left,applyLine,applyLine,uncurry_curry,uncurry_curry]
  rfl

lemma applyMap (i : A ⟶ B) (e : J ⟶ Arr A) (b : B ⊗ K ⟶ E) :
    applyLine (e ≫ act i) b = applyLine e ((i ▷ K) ≫ b) := by
  apply uncurry_injective
  rw [applyLine,applyLine,uncurry_curry,uncurry_curry,act,uncurry_natural_right]
  rfl

lemma applyPre (e : J ⟶ Arr A) (b : A ⊗ K ⟶ E) (r : T ⟶ J) :
    (r ▷ K) ≫ applyLine e b = applyLine (r ≫ e) b := by
  apply uncurry_injective
  rw [uncurry_natural_left,applyLine,applyLine,uncurry_curry,uncurry_curry,uncurry_natural_left]
  rfl

lemma imageMap (i : A ⟶ B) :
    ∃ m : Arr A ⟶ Comma i, m ≫ Frame.proj = tgt A ≫ i ∧ m ≫ Frame.tip = src A ∧
      m ≫ Frame.line = act i := by
  apply Frame.make 1 i _ _ _
  · have h := ev (𝟙 (Arr A)) i 1
    simp only [Category.id_comp] at h
    exact h
  · have h := ev (𝟙 (Arr A)) i 0
    simp only [Category.id_comp] at h
    exact h

lemma onImage {i : A ⟶ B} {m : Arr A ⟶ Comma i}
    (p : m ≫ Frame.proj = tgt A ≫ i) (q : m ≫ Frame.tip = src A)
    (l : m ≫ Frame.line = act i)
    {o : A ⟶ Comma i} (u : o ≫ Frame.proj = i) (v : o ≫ Frame.tip = 𝟙 _)
    (w : o ≫ Frame.line = still i) : still (𝟙 A) ≫ m = o := by
  apply Frame.ext
  · rw [Category.assoc,p,← Category.assoc,tgt,stillEnd,Category.id_comp,u]
  · rw [Category.assoc,q,src,stillEnd,v]
  · rw [Category.assoc,l,stillPost,Category.id_comp,w]

lemma paramUnname (b : J ⊗ K ⟶ E) (t : Vertex K) :
    unname ((curry b).app _ t) = atParam J t ≫ b := by
  rw [paramName,unnameNamed]

lemma atWhisker (r : T ⟶ J) (b : J ⊗ K ⟶ E) (t : Vertex K) :
    atParam T t ≫ (r ▷ K) ≫ b = r ≫ atParam J t ≫ b := by
  rw [← Category.assoc,← Category.assoc]
  rfl


/-- A family of cones on the comma category. -/
structure ConesOver (i : A ⟶ B) (b : A ⊗ K ⟶ E) (d : B ⊗ K ⟶ E)
    (L : Comma i ⊗ K ⟶ Arr E) : Prop where
  left : L ≫ src E = (Frame.tip ▷ K) ≫ b
  right : L ≫ tgt E = (Frame.proj ▷ K) ≫ d
  fibers : ∀ (t : Vertex K) (x : Vertex B) (k : elements i x ⟶ Comma i),
    k ≫ Frame.proj = SSet.const x → k ≫ Frame.tip = objects i x → k ≫ Frame.line = arrows i x →
    ConeAt (objects i x ≫ atParam A t ≫ b) ((atParam B t ≫ d).app _ x)
      (k ≫ atParam (Comma i) t ≫ L)

lemma canonical (i : A ⟶ B) (b : A ⊗ K ⟶ E) (d : B ⊗ K ⟶ E)
    (e : (i ▷ K) ≫ d = b)
    (h : ∀ t : Vertex K, PointwiseExtension i (atParam B t ≫ d)) :
    ConesOver i b d (applyLine Frame.line d) := by
  have s : (Frame.line (i := 1) (g := i)) ≫ src B = Frame.tip ≫ i := by
    have v := (Frame.sides (𝟙 (Comma i))).2
    rw [Category.id_comp,Category.id_comp] at v
    exact v
  have t : (Frame.line (i := 1) (g := i)) ≫ tgt B = Frame.proj := by
    have v := (Frame.sides (𝟙 (Comma i))).1
    rw [Category.id_comp,Category.id_comp] at v
    exact v
  subst b
  constructor
  · rw [src,applyEnd,show Frame.line ≫ evalAt B 1 0 = _ from s,comp_whiskerRight,Category.assoc]
  · rw [tgt,applyEnd,show Frame.line ≫ evalAt B 1 1 = _ from t]
  · intro z x k _ _ l
    rw [applyVertex,← Category.assoc k,l,atWhisker,← Category.assoc (objects i x)]
    exact h z x

lemma extract [E.Quasicategory] {i : A ⟶ B} {m : Arr A ⟶ Comma i}
    (p : m ≫ Frame.proj = tgt A ≫ i) (q : m ≫ Frame.tip = src A)
    (l : m ≫ Frame.line = act i)
    {b : A ⊗ K ⟶ E} {d : B ⊗ K ⟶ E} {L : Comma i ⊗ K ⟶ Arr E}
    (h : ConesOver i b d L) (e : (i ▷ K) ≫ d = b)
    (im : (m ▷ K) ≫ L = applyLine (𝟙 (Arr A)) b) (t : Vertex K) :
    PointwiseExtension i (atParam B t ≫ d) := by
  have u : atParam A t ≫ b = i ≫ atParam B t ≫ d := by rw [← e,atWhisker]
  apply recover i _ (atParam (Comma i) t ≫ L)
  · rw [Category.assoc,h.left,atWhisker,u]
  · rw [Category.assoc,h.right,atWhisker]
  · intro o op ot ol
    rw [← onImage p q l op ot ol,Category.assoc,← atWhisker,im,applyVertex,
      Category.id_comp,stillPost,Category.id_comp,u]
  · intro x k kp kt kl
    have y := h.fibers t x k kp kt kl
    rw [u,← Category.assoc (objects i x)] at y
    exact y

/-- Fiber condition on the prescribed image. -/
lemma imageCone [E.Quasicategory] (i : A ⟶ B) [Mono i] (hi : Contraction.FullOnVertices i)
    (b : A ⊗ K ⟶ E) (t : Vertex K) (y : Vertex A)
    (e : elements i (i.app _ y) ⟶ Arr A) (he : e ≫ act i = arrows i _) :
    ConeAt (objects i _ ≫ atParam A t ≫ b) ((atParam A t ≫ b).app _ y)
      (e ≫ atParam (Arr A) t ≫ applyLine (𝟙 (Arr A)) b) := by
  obtain ⟨g,c,hg,hx,hl,hc⟩ := Contraction.atImage i hi y (atParam A t ≫ b)
  have eq : e = g := by
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (he.trans hg.symm)
  rw [applyVertex,Category.id_comp,eq]
  exact ⟨c,hx,hl,hc⟩


structure ImageSquare (i : A ⟶ B) (m : Arr A ⟶ Comma i) : Prop where
  proj : m ≫ Frame.proj = tgt A ≫ i
  tip : m ≫ Frame.tip = src A
  line : m ≫ Frame.line = act i
  lift : ∀ (T : SSet.{u}) (a : T ⟶ A) (k : T ⟶ Comma i), k ≫ Frame.proj = a ≫ i →
    ∃ e : T ⟶ Arr A, e ≫ tgt A = a ∧ e ≫ m = k

lemma imageSquare (i : A ⟶ B) [Mono i] (hi : Contraction.FullOnVertices i) :
    ∃ m, ImageSquare i m := by
  obtain ⟨m,p,q,l⟩ := imageMap i
  refine ⟨m,p,q,l,?_⟩
  intro T a k h
  let g := k ≫ Frame.line
  have s : g ≫ src B = (k ≫ Frame.tip) ≫ i := (Frame.sides k).2
  have t : g ≫ tgt B = a ≫ i := (Frame.sides k).1.trans h
  have hv (z : Vertex (Δ[1] ⊗ T)) : (uncurry g).app _ z ∈ Set.range (i.app _) := by
    let r := stdSimplex.obj₀Equiv z.1
    have u : (MappingCore.atEnd r T).app _ z.2 = z := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := T) (stdSimplex.const 1 r _)).app _ z.2 = z.1
      rw [constVertex]
      exact stdSimplex.obj₀Equiv.injective rfl
    have v := ConcreteCategory.congr_hom (NatTrans.congr_app (end_uncurry g r) (op ⦋0⦌)) z.2
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,u] at v
    rw [v]
    rcases (show ∀ r : Fin 2, r = 0 ∨ r = 1 by decide) r with e|e
    · rw [e,show g ≫ evalAt B 1 0 = _ from s]; exact ⟨_,rfl⟩
    · rw [e,show g ≫ evalAt B 1 1 = _ from t]; exact ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := hi _ _ hv
  have dl : curry d ≫ act i = g := by rw [act,← curry_natural_right,hd,curry_uncurry]
  have dt : curry d ≫ tgt A = a := by
    apply (cancel_mono i).mp
    rw [tgt,← ev,dl]; exact t
  refine ⟨curry d,dt,?_⟩
  apply Frame.ext
  · rw [Category.assoc,p,← Category.assoc,dt,h]
  · rw [Category.assoc,q]
    apply (cancel_mono i).mp
    rw [src,← ev,dl]; exact s
  · rw [Category.assoc,l]; exact dl

structure RelativeData (i : A ⟶ B) (m : Arr A ⟶ Comma i)
    (S : K.Subcomplex) (b : A ⊗ K ⟶ E) (a : B ⊗ (S : SSet) ⟶ E)
    (H : Comma i ⊗ (S : SSet) ⟶ Arr E) (G : Arr A ⊗ K ⟶ Arr E) : Prop where
  boundary : ConesOver i ((A ◁ S.ι) ≫ b) a H
  left : G ≫ src E = (src A ▷ K) ≫ b
  right : G ≫ tgt E = (tgt A ▷ K) ≫ b
  agree : (i ▷ (S : SSet)) ≫ a = (A ◁ S.ι) ≫ b
  agreeLine : (m ▷ (S : SSet)) ≫ H = (Arr A ◁ S.ι) ≫ G
  image : ∀ (t : Vertex K) (y : Vertex A) (e : elements i (i.app _ y) ⟶ Arr A),
    e ≫ act i = arrows i _ →
    ConeAt (objects i _ ≫ atParam A t ≫ b) ((atParam A t ≫ b).app _ y)
      (e ≫ atParam (Arr A) t ≫ G)

def ExtensionProblem (i : A ⟶ B) (E : SSet.{u}) : Prop :=
  ∀ (m : Arr A ⟶ Comma i), ImageSquare i m →
    ∀ (K : SSet.{u}) (S : K.Subcomplex) (b : A ⊗ K ⟶ E) (a : B ⊗ (S : SSet) ⟶ E)
      (H : Comma i ⊗ (S : SSet) ⟶ Arr E) (G : Arr A ⊗ K ⟶ Arr E),
      RelativeData i m S b a H G →
      ∃ (d : B ⊗ K ⟶ E) (L : Comma i ⊗ K ⟶ Arr E),
        ConesOver i b d L ∧ (B ◁ S.ι) ≫ d = a ∧ (i ▷ K) ≫ d = b ∧
        (Comma i ◁ S.ι) ≫ L = H ∧ (m ▷ K) ≫ L = G

theorem ofExtension [E.Quasicategory] (i : A ⟶ B) [Mono i] (hi : Contraction.FullOnVertices i)
    (h : ExtensionProblem i E) : KanFamilies i E := by
  intro n a b ha e
  obtain ⟨m,hm⟩ := imageSquare i hi
  have u : (i ▷ (∂Δ[n] : SSet)) ≫ uncurry a = (A ◁ ∂Δ[n].ι) ≫ uncurry b := by
    rw [← uncurry_pre_app,← uncurry_natural_left,e]
  have v : RelativeData i m ∂Δ[n] (uncurry b) (uncurry a)
      (applyLine Frame.line (uncurry a)) (applyLine (𝟙 _) (uncurry b)) := by
    constructor
    · apply canonical _ _ _ u
      intro t
      rw [← paramUnname,curry_uncurry]; exact ha t
    · rw [src,applyEnd,Category.id_comp]
    · rw [tgt,applyEnd,Category.id_comp]
    · exact u
    · rw [applyPre,hm.line,applyParam,← u,← applyMap,Category.id_comp]
    · exact imageCone i hi _
  obtain ⟨d,L,hL,da,db,_,im⟩ := h m hm _ _ _ _ _ _ v
  refine ⟨curry d,?_,?_,fun t => ?_⟩
  · rw [← curry_natural_left,da,curry_uncurry]
  · apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,db]
  · rw [paramUnname]
    exact extract hm.proj hm.tip hm.line hL db im t

end Coherence

theorem familiesOfExtension
    (h : ∀ {A B E : SSet.{max (u+1) v}} [E.Quasicategory] [B.Quasicategory]
      (i : A ⟶ B) [Mono i], Contraction.FullOnVertices i →
      (∀ x : Vertex B, Small.{u} (elements i x).N) →
      HasSmallColimits.{max (u+1) v,u} E → Coherence.ExtensionProblem i E) :
    Expected.families.{u,v} := by
  intro B _ hb j _ _ _ E hE he
  have : Spaces.{u}.Quasicategory := GeoVolumeTwo.MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 B.op Spaces
  have := (Change.up.{u+1,v} (presheaves B)).quasi
  obtain ⟨mono,full⟩ := Contraction.raisedFull.{u+1,v} (Set.range (j.app (op ⦋0⦌)))
  have : Mono (inclusion.{u,v} j) := mono
  exact Coherence.ofExtension (inclusion.{u,v} j) full
    (h _ full (smallElements hb j) he)

end GeoVolumeTwo.MotYonedaFree

namespace GeoVolumeTwo.MotYonedaFree.Coherence
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open Border MappingUniversal Pointwise Pointwise.Comparison SSet Diagram Transport Family
variable {A B Y Z E K : SSet.{u}} {i : A ⟶ B}
local notation "Idx" => SimplexCategoryᵒᵖ
abbrev over (i : A ⟶ B) : Comma i ⟶ B := Frame.proj
abbrev root (i : A ⟶ B) : Comma i ⟶ A := Frame.tip

/-- Partial family over a diagram σ, with the source functor b allowed
to depend on the parameter in Y. -/
structure Patch (i : A ⟶ B) (σ : Y ⟶ B) (b : A ⊗ Y ⟶ E) (S : Y.Subcomplex) where
  apex : ∀ {n : Idx} (y : Y.obj n), y ∈ S.obj n → E.obj n
  leg : ∀ {n : Idx} (y : Y.obj n), y ∈ S.obj n → ∀ z : (Comma i).obj n,
    (over i).app n z = σ.app n y → (Arr E).obj n
  an : ∀ {n m : Idx} (g : n ⟶ m) y h,
    E.map g (apex y h) = apex (Y.map g y) (S.map g h)
  ln : ∀ {n m : Idx} (g : n ⟶ m) y h z e,
    (Arr E).map g (leg y h z e) = leg (Y.map g y) (S.map g h) ((Comma i).map g z)
      (by rw [NatTrans.naturality_apply,NatTrans.naturality_apply,e])
  left : ∀ {n : Idx} y h z e, (src E).app n (leg y h z e) = b.app n ((root i).app n z,y)
  right : ∀ {n : Idx} y h z e, (tgt E).app n (leg y h z e) = apex y h

namespace Patch
variable {σ : Y ⟶ B} {b : A ⊗ Y ⟶ E} {S U : Y.Subcomplex}
  {R : Z.Subcomplex}

def obj (p : Patch i σ b S) : (S : SSet) ⟶ E where
  app _ := ↾fun y => p.apex y.val y.property
  naturality := by intro n m g; ext y; exact (p.an g _ _).symm

def pull (p : Patch i σ b S) (r : Z ⟶ Y) (l : R ≤ S.preimage r) :
    Patch i (r ≫ σ) ((A ◁ r) ≫ b) R where
  apex y h := p.apex (r.app _ y) (l _ h)
  leg y h z e := p.leg (r.app _ y) (l _ h) z e
  an := by
    intro n m g y h
    erw [p.an]
    congr 1
    exact (NatTrans.naturality_apply r g y).symm
  ln := by
    intro n m g y h z e
    erw [p.ln]
    congr 1
    exact (NatTrans.naturality_apply r g y).symm
  left _ _ _ _ := p.left _ _ _ _
  right _ _ _ _ := p.right _ _ _ _

structure Extends (p : Patch i σ b S) (q : Patch i σ b U) : Prop where
  le : S ≤ U
  obj : ∀ {n : Idx} (y : Y.obj n) h, q.apex y (le n h) = p.apex y h
  line : ∀ {n : Idx} (y : Y.obj n) h z e, q.leg y (le n h) z e = p.leg y h z e

def Solves (p : Patch i σ b S) := ∃ q : Patch i σ b ⊤, Extends p q

lemma extLeg (p : Patch i σ b S) {n : Idx} {x y : Y.obj n}
    {h : x ∈ S.obj n} {k : y ∈ S.obj n} {z : (Comma i).obj n} {e e'}
    (u : x = y) : p.leg x h z e = p.leg y k z e' := by subst y; rfl

/-- Attach a cell, allowing arbitrary identifications inside the old domain. -/
lemma attach (p : Patch i σ b S) (r : Z ⟶ Y) (l : R ≤ S.preimage r)
    (back : S.preimage r ≤ R)
    (inj : ∀ {n} (z w : Z.obj n), z ∉ R.obj n → r.app n z = r.app n w → z = w)
    (old : S ≤ U) (inside : ∀ {n} (z : Z.obj n), r.app n z ∈ U.obj n)
    (cover : ∀ {n} (y : Y.obj n), y ∈ U.obj n → y ∉ S.obj n → ∃ z, r.app n z = y)
    (q : Patch i (r ≫ σ) ((A ◁ r) ≫ b) ⊤) (hq : Extends (p.pull r l) q) :
    ∃ d : Patch i σ b U, Extends p d ∧
      (∀ {n} (z : Z.obj n), d.apex (r.app n z) (inside z) = q.apex z trivial) ∧
      ∀ {n} (z : Z.obj n) w e, d.leg (r.app n z) (inside z) w e = q.leg z trivial w e := by
  classical
  let a {n} (y : Y.obj n) (h : y ∈ U.obj n) : E.obj n :=
    if k : y ∈ S.obj n then p.apex y k else q.apex (cover y h k).choose trivial
  let f {n} (y : Y.obj n) (h : y ∈ U.obj n) (w : (Comma i).obj n)
      (e : (over i).app n w = σ.app n y) : (Arr E).obj n :=
    if k : y ∈ S.obj n then p.leg y k w e else q.leg (cover y h k).choose trivial w
      (e.trans (congrArg (σ.app n) (cover y h k).choose_spec.symm))
  have ao {n} (y : Y.obj n) (h : y ∈ S.obj n) : a y (old _ h) = p.apex y h := dite_eq_left h
  have fo {n} (y : Y.obj n) (h : y ∈ S.obj n) w e : f y (old _ h) w e = p.leg y h w e := dite_eq_left h
  have an {n} (z : Z.obj n) : a (r.app _ z) (inside z) = q.apex z trivial := by
    by_cases h : r.app _ z ∈ S.obj n
    · exact (ao _ h).trans (hq.obj z (back _ h)).symm
    unfold a; rw [dite_eq_right h]
    exact congrArg (fun x => q.apex x trivial)
      (inj _ _ (fun t => h (l n t)) (cover _ (inside z) h).choose_spec.symm).symm
  have fn {n} (z : Z.obj n) w e : f (r.app _ z) (inside z) w e = q.leg z trivial w e := by
    by_cases h : r.app _ z ∈ S.obj n
    · exact (fo _ h _ _).trans (hq.line z (back _ h) w e).symm
    unfold f; rw [dite_eq_right h]
    exact q.extLeg (inj _ _ (fun t => h (l n t)) (cover _ (inside z) h).choose_spec.symm).symm
  refine ⟨⟨a,f,?_,?_,?_,?_⟩,⟨old,ao,fo⟩,an,fn⟩
  · intro n m g y h
    by_cases k : y ∈ S.obj n
    · exact (congrArg (E.map g) (ao y k)).trans ((p.an g y k).trans (ao _ (S.map g k)).symm)
    obtain ⟨z,rfl⟩ := cover y h k
    erw [an,q.an,← an]
    congr 1
    exact NatTrans.naturality_apply r g z
    exact inside _
  · intro n m g y h w e
    by_cases k : y ∈ S.obj n
    · exact (congrArg ((Arr E).map g) (fo y k w e)).trans ((p.ln g y k w e).trans (fo _ (S.map g k) _ _).symm)
    obtain ⟨z,rfl⟩ := cover y h k
    erw [fn,q.ln,← fn]
    congr 1
    exact NatTrans.naturality_apply r g z
    exact inside _
  · intro n y h w e
    by_cases k : y ∈ S.obj n
    · rw [fo y k,p.left]
    obtain ⟨z,rfl⟩ := cover y h k
    erw [fn,q.left]; rfl
  · intro n y h w e
    by_cases k : y ∈ S.obj n
    · rw [fo y k,p.right,ao y k]
    obtain ⟨z,rfl⟩ := cover y h k
    erw [fn,q.right,an]


def UniversalAt (p : Patch i σ b S) (y : Vertex Y) (h : y ∈ S.obj _) : Prop :=
  ∀ (x : Vertex B) (k : elements i x ⟶ Comma i),
    k ≫ over i = SSet.const x → k ≫ root i = objects i x → k ≫ Frame.line = arrows i x →
    σ.app _ y = x →
    ∃ L : elements i x ⟶ Arr E, ConeAt (objects i x ≫ atParam A y ≫ b) (p.apex y h) L ∧
      ∀ {n : Idx} (t : (elements i x).obj n) (a : Y.obj n)
        (_ : a = (SSet.const (X := elements i x) y).app _ t) (ha : a ∈ S.obj n)
        (e : (over i).app n (k.app n t) = σ.app n a), L.app n t = p.leg a ha (k.app n t) e

lemma Extends.univ {p : Patch i σ b S} {q : Patch i σ b U} (h : Extends p q)
    {y : Vertex Y} {hy : y ∈ S.obj _} (v : p.UniversalAt y hy) :
    q.UniversalAt y (h.le _ hy) := by
  intro x k l r m e
  obtain ⟨L,hL,u⟩ := v x k l r m e
  refine ⟨L,by rw [h.obj]; exact hL,?_⟩
  intro n t a eq ha d
  have hs : a ∈ S.obj n := by
    rw [eq]; exact S.map _ hy
  rw [h.line _ hs]; exact u t a eq hs d

lemma pullUniv (p : Patch i σ b S) (r : Z ⟶ Y) (l : R ≤ S.preimage r)
    (z : Vertex Z) (hz : z ∈ R.obj _) (v : p.UniversalAt (r.app _ z) (l _ hz)) :
    (p.pull r l).UniversalAt z hz := by
  intro x k a d m e
  obtain ⟨L,hL,u⟩ := v x k a d m e
  refine ⟨L,?_,?_⟩
  · have eq : atParam A z ≫ (A ◁ r) = atParam A (r.app _ z) := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · change SSet.const z ≫ r = SSet.const _
        rw [const_comp]
    rw [← Category.assoc (atParam A z),eq]; exact hL
  · intro n t y hy h g
    apply u t (r.app _ y)
    rw [hy,← ConcreteCategory.comp_apply,← NatTrans.comp_app,const_comp]

lemma atEqual {n : Idx} (p : Patch i σ b S) {y y' : Y.obj n}
    {h : y ∈ S.obj _} {h' : y' ∈ S.obj _} {z z' : (Comma i).obj n} {e e'}
    (a : y = y') (c : z = z') : p.leg y h z e = p.leg y' h' z' e' := by
  subst y' z'; rfl

lemma apEqual {n : Idx} (p : Patch i σ b S) {y y' : Y.obj n}
    {h : y ∈ S.obj _} {h' : y' ∈ S.obj _} (a : y = y') : p.apex y h = p.apex y' h' := by
  subst y'; rfl

def toElements (x : Vertex B) {n : Idx} (z : (Comma i).obj n)
    (h : (over i).app n z = B.map (n.unop.const _ 0).op x) : (elements i x).obj n :=
  ⟨(z.val.1.2,z.val.2),by
    have l := congrArg Prod.fst z.property
    have r := congrArg Prod.snd z.property
    exact Prod.ext l (h.symm.trans r)⟩

lemma lineExt {n : Idx} {z z' : (Comma i).obj n} (a : (over i).app _ z = (over i).app _ z')
    (b : (root i).app _ z = (root i).app _ z')
    (c : Frame.line.app _ z = Frame.line.app _ z') : z = z' :=
  Subtype.ext (Prod.ext (Prod.ext a b) c)

lemma evalEq {T W : SSet.{u}} {f g : T ⟶ W} (e : f = g) {n : Idx} (a : T.obj n) :
    f.app _ a = g.app _ a := ConcreteCategory.congr_hom (NatTrans.congr_app e _) a

lemma vertexStep [E.Quasicategory] (x : Vertex B) (hx : Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (p : Patch i (SSet.const x) b S)
    (P : Vertex Y → Prop)
    (start : ∀ (n : ℕ) (z : Y _⦋n+1⦌), z ∉ S.obj _ → P (Relative.FirstPoint z))
    (hi : ∀ y : Vertex Y, ∀ h : y ∈ S.obj _, P y → p.UniversalAt y h) :
    ∃ q : Patch i (SSet.const x) b ⊤, p.Extends q ∧
      ∀ y : Vertex Y, P y → q.UniversalAt y trivial := by
  obtain ⟨k,kp,kt,kl⟩ := fiber i x
  let J := elements i x
  let f := (objects i x ▷ Y) ≫ b
  let H : J ⊗ (S : SSet) ⟶ Arr E := {
    app n := ↾fun t => p.leg t.2.val t.2.property (k.app _ t.1) (evalEq kp t.1)
    naturality := by
      intro n m g; ext t
      refine Eq.symm ((p.ln g _ _ _ _).trans ?_)
      exact p.atEqual rfl (NatTrans.naturality_apply k g _).symm }
  have s : H ≫ src E = (J ◁ S.ι) ≫ f := by
    ext n t
    exact (p.left _ t.2.property (k.app _ t.1) (evalEq kp t.1)).trans
      (congrArg (fun u => b.app n (u,t.2.val)) (evalEq kt t.1))
  have t : H ≫ tgt E = snd _ _ ≫ p.obj := by
    ext n z; exact p.right _ z.2.property (k.app _ z.1) (evalEq kp z.1)
  have init (y : Vertex (S : SSet)) (hy : P y.val) :
      ConeAt (atParam J y.val ≫ f) (p.obj.app _ y) (atParam J y ≫ H) := by
    obtain ⟨L,hL,u⟩ := hi _ y.property hy x k kp kt kl (constVertex x y.val)
    have e : L = atParam J y ≫ H := by
      ext n z
      exact u z _ rfl _ _
    unfold f; rw [← e,atWhisker]
    exact hL
  obtain ⟨d,L,l,r,d₀,L₀,hc⟩ := vertex hx he f S p.obj H s t P start init
  let q : Patch i (SSet.const x) b ⊤ := {
    apex y _ := d.app _ y
    leg y _ z h := L.app _ (toElements x z h,y)
    an := by intro n m g y h; exact (NatTrans.naturality_apply d g y).symm
    ln := by intro n m g y h z e; exact (NatTrans.naturality_apply L g ((toElements x z e,y) : (J ⊗ Y : SSet).obj n)).symm
    left := by intro n y h z e; exact evalEq l (toElements x z e,y)
    right := by intro n y h z e; exact evalEq r (toElements x z e,y) }
  refine ⟨q,⟨le_top,?_,?_⟩,?_⟩
  · intro n y h; exact evalEq d₀ (⟨y,h⟩ : (S : SSet).obj n)
  · intro n y h z e
    let a := toElements x z e
    refine (evalEq L₀ ((a,⟨y,h⟩) : (J ⊗ (S : SSet) : SSet).obj n)).trans ?_
    exact p.atEqual rfl (lineExt ((evalEq kp a).trans e.symm) (evalEq kt a) (evalEq kl a))
  · intro y h z g a t m e
    rw [constVertex] at e
    subst z
    have hh := hc y h
    unfold f at hh
    rw [atWhisker] at hh
    refine ⟨_,hh,?_⟩
    intro n v w ew hw eg
    subst w
    have eq : toElements x (g.app n v) eg = v :=
      Subtype.ext (Prod.ext (evalEq t v) (evalEq m v))
    exact congrArg (fun u => L.app n (u,(SSet.const (X := J) y).app _ v)) eq.symm

abbrev I := (Δ[1] : SSet.{u})
abbrev time (k : Fin 2) (n : Idx) := stdSimplex.const.{u} 1 k n

lemma fixedAt {X C : SSet.{u}} (c : I ⊗ X ⟶ C) (v : Vertex X) (a : X ⟶ C)
    (h : ∀ {n : Idx} (t : I.obj n), c.app n (t,X.map (n.unop.const _ 0).op v) =
      a.app n (X.map (n.unop.const _ 0).op v)) :
    (curry c).app _ v = frozen Δ[1] (a.app _ v) := by
  have k : SSet.const (X := pt) v ≫ curry c = SSet.const v ≫ still a := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,still,uncurry_curry]
    ext n y
    exact h y.1
  rw [const_comp,const_comp,stillVertex] at k
  have e := evalEq (n := op ⦋0⦌) k (PUnit.unit : Vertex pt)
  rw [constVertex,constVertex] at e
  exact e

abbrev idx (i : A ⟶ B) (σ : Y ⟶ B) := fiberProduct σ (over i)
abbrev proj (i : A ⟶ B) (σ : Y ⟶ B) : idx i σ ⟶ Y := first _ _
abbrev ind (i : A ⟶ B) (σ : Y ⟶ B) : idx i σ ⟶ Comma i := second _ _
abbrev srcMap (i : A ⟶ B) (σ : Y ⟶ B) (b : A ⊗ Y ⟶ E) : idx i σ ⟶ E :=
  CartesianMonoidalCategory.lift (ind i σ ≫ root i) (proj i σ) ≫ b

def ofPair (a : Y ⟶ E) (H : idx i σ ⟶ Arr E) (s : H ≫ src E = srcMap i σ b)
    (t : H ≫ tgt E = proj i σ ≫ a) : Patch i σ b ⊤ where
  apex y _ := a.app _ y
  leg y _ z e := H.app _ ⟨(y,z),e.symm⟩
  an := by intro n m g y h; exact (NatTrans.naturality_apply a g y).symm
  ln := by
    intro n m g y h z e
    exact (NatTrans.naturality_apply H g (⟨(y,z),e.symm⟩ : (idx i σ).obj n)).symm
  left := by intro n y h z e; exact evalEq s ⟨(y,z),e.symm⟩
  right := by intro n y h z e; exact evalEq t ⟨(y,z),e.symm⟩

/-- Given the cone data on the boundary cylinder and its entire top,
extend backwards and retain the bottom. Stationarity on F gives both
last-vertex conditions in Cylinder.solve. -/
lemma descend [E.Quasicategory] (p : Patch i σ b S)
    (all : ∀ y : Vertex Y, y ∈ S.obj _)
    (F : Y.Subcomplex) (last : ∀ n (y : Y _⦋n+1⦌), y ∉ S.obj _ → Cylinder.lastPoint y ∈ F.obj _)
    {D : (I ⊗ Y).Subcomplex}
    (q : Patch i (snd I Y ≫ σ) ((A ◁ snd I Y) ≫ b) D)
    (top : ∀ {n} (y : Y.obj n), (time 1 n,y) ∈ D.obj n)
    (side : ∀ {n} (t : I.obj n) (y : Y.obj n), y ∈ S.obj n → (t,y) ∈ D.obj n)
    (sa : ∀ {n} (t : I.obj n) (y : Y.obj n) h, t = time 0 n ∨ y ∈ F.obj n →
      q.apex (t,y) (side t y h) = p.apex y h)
    (sl : ∀ {n} (t : I.obj n) (y : Y.obj n) h z e, t = time 0 n ∨ y ∈ F.obj n →
      q.leg (t,y) (side t y h) z e = p.leg y h z e) :
    p.Solves := by
  let J := idx i σ
  let π := proj i σ
  let R := S.preimage π
  let a : Y ⟶ E := {
    app n := ↾fun y => q.apex (time 1 n,y) (top y)
    naturality := by intro n m g; ext y; exact (q.an g _ (top y)).symm }
  let H : J ⟶ Arr E := {
    app n := ↾fun z => q.leg (time 1 n,z.val.1) (top _) z.val.2 z.property.symm
    naturality := by intro n m g; ext z; exact (q.ln g _ (top z.val.1) z.val.2 z.property.symm).symm }
  let c : I ⊗ (S : SSet) ⟶ E := {
    app n := ↾fun y => q.apex (y.1,y.2.val) (side _ _ y.2.property)
    naturality := by intro n m g; ext y; exact (q.an g _ (side y.1 _ y.2.property)).symm }
  let w : I ⊗ (R : SSet) ⟶ Arr E := {
    app n := ↾fun y => q.leg (y.1,y.2.val.val.1) (side _ _ y.2.property)
      y.2.val.val.2 y.2.val.property.symm
    naturality := by intro n m g; ext y; exact (q.ln g _ (side y.1 _ y.2.property) y.2.val.val.2 y.2.val.property.symm).symm }
  have hs : H ≫ src E = srcMap i σ b := by
    ext n z; exact q.left _ (top _) _ z.property.symm
  have ht : H ≫ tgt E = π ≫ a := by ext n z; exact q.right _ (top _) _ z.property.symm
  have ct : curry c ≫ tgt _ = S.ι ≫ a := by rw [tgt,← end_uncurry,uncurry_curry]; rfl
  have wt : curry w ≫ tgt _ = R.ι ≫ H := by rw [tgt,← end_uncurry,uncurry_curry]; rfl
  have wl : curry w ≫ act (src E) = still (R.ι ≫ srcMap i σ b) := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,still,uncurry_curry]
    ext n z; exact q.left _ (side z.1 _ z.2.property) _ z.2.val.property.symm
  have wr : curry w ≫ act (tgt E) = S.fromPreimage π ≫ curry c := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,uncurry_natural_left,uncurry_curry]
    ext n z; exact q.right _ (side z.1 _ z.2.property) _ z.2.val.property.symm
  obtain ⟨d,L,l,r,da,dh⟩ := Cylinder.solve π _ S all a H hs ht (curry c) (curry w)
    ct wt wl wr (by
      intro n x hx
      apply fixedAt c _ (S.ι ≫ a)
      intro m t
      have h := F.map (m.unop.const _ 0).op (last n x hx)
      have k := S.map (m.unop.const _ 0).op (all (Cylinder.lastPoint x))
      exact (sa t _ k (.inr h)).trans (sa (time 1 m) _ k (.inr h)).symm)
    (by
      intro n x hx
      apply fixedAt w _ (R.ι ≫ H)
      intro m t
      have h := F.map (m.unop.const _ 0).op (last n x.val.1 hx)
      let z := J.map (m.unop.const _ 0).op (Cylinder.lastPoint x)
      have k := S.map (m.unop.const _ 0).op (all (Cylinder.lastPoint x.val.1))
      exact (sl t _ k z.val.2 z.property.symm (.inr h)).trans
        (sl (time 1 m) _ k z.val.2 z.property.symm (.inr h)).symm)
  rw [src,← end_uncurry,uncurry_curry] at da dh
  refine ⟨ofPair d L l r,le_top,?_,?_⟩
  · intro n y h
    exact (evalEq da (⟨y,h⟩ : (S : SSet).obj n)).trans (sa _ _ h (.inl rfl))
  · intro n y h z e
    exact (evalEq dh (⟨⟨(y,z),e.symm⟩,h⟩ : (R : SSet).obj n)).trans (sl _ _ h z e (.inl rfl))

abbrev base (σ : Y ⟶ B) := snd I Y ≫ σ
abbrev source (b : A ⊗ Y ⟶ E) := (A ◁ snd I Y) ≫ b

structure Matches (p : Patch i σ b S) {D : (I ⊗ Y).Subcomplex}
    (q : Patch i (base σ) (source b) D) (F : Y.Subcomplex) : Prop where
  ap : ∀ {n} t y h k, t = time 0 n ∨ y ∈ F.obj n → q.apex (t,y) k = p.apex y h
  lg : ∀ {n} t y h k z e, t = time 0 n ∨ y ∈ F.obj n →
    q.leg (t,y) k z e = p.leg y h z e

lemma Matches.univ {p : Patch i σ b S} {D : (I ⊗ Y).Subcomplex}
    {q : Patch i (base σ) (source b) D} {F : Y.Subcomplex} (m : Matches p q F)
    (y : Vertex Y) {h : y ∈ S.obj _} (u : p.UniversalAt y h)
    (k : (time 0 _,y) ∈ D.obj (op ⦋0⦌)) : q.UniversalAt (time 0 _,y) k := by
  intro x a l r d e
  obtain ⟨L,hL,v⟩ := u x a l r d e
  refine ⟨L,?_,?_⟩
  · rw [m.ap _ _ h k (.inl rfl)]
    exact hL
  · intro n t z hz ha g
    subst z
    let w := Y.map (n.unop.const _ 0).op y
    have hw : w ∈ S.obj n := S.map _ h
    exact (v t w rfl hw g).trans (m.lg (time 0 n) w hw ha _ g (.inl rfl)).symm

-- Pull back the prescribed family along the deformation, lifting the
-- deformation to comma objects by push so that the source stays fixed.
set_option maxHeartbeats 600000 in
lemma deform [B.Quasicategory] (p : Patch i σ b S) (F : Y.Subcomplex)
    (D : (I ⊗ Y).Subcomplex) (c : I ⊗ Y ⟶ Y)
    (start : MappingCore.atEnd 0 Y ≫ c = 𝟙 Y)
    (fix : ∀ {n} (t : I.obj n) (y : Y.obj n), y ∈ F.obj n → c.app n (t,y) = y)
    (lands : ∀ {n} (z : (I ⊗ Y : SSet).obj n), z ∈ D.obj n → c.app n z ∈ S.obj n)
    (constB : ∀ {n} (t : I.obj n) (y : Y.obj n) (a : A.obj n),
      b.app n (a,c.app n (t,y)) = b.app n (a,y)) :
    ∃ q : Patch i (base σ) (source b) D, Matches p q F := by
  let J := idx i σ
  let π := proj i σ
  let r := ind i σ
  let R := F.preimage π
  let d := (I ◁ π) ≫ c ≫ σ
  have s : curry d ≫ src B = r ≫ Frame.proj := by
    rw [src,← end_uncurry,uncurry_curry]
    change (π ≫ MappingCore.atEnd 0 Y) ≫ c ≫ σ = _
    rw [Category.assoc,← Category.assoc (MappingCore.atEnd _ _),start,Category.id_comp]
    exact (fiberProductSquare σ (over i)).w
  have f : R.ι ≫ curry d = still (R.ι ≫ r ≫ Frame.proj) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
    ext n z
    exact (congrArg (σ.app n) (fix z.1 z.2.val.val.1 z.2.property)).trans z.2.val.property
  obtain ⟨η,u,v,w,e⟩ := push i R.ι r (curry d) s f
  let L := uncurry η
  have l : L ≫ over i = d := by
    unfold L over
    rw [← uncurry_natural_right,show η ≫ (ihom Δ[1]).map Frame.proj = _ from w,uncurry_curry]
  have t : L ≫ root i = snd I J ≫ r ≫ Frame.tip := by
    unfold L root
    rw [← uncurry_natural_right,show η ≫ (ihom Δ[1]).map Frame.tip = _ from v,still,uncurry_curry]
  have g : MappingCore.atEnd 0 J ≫ L = r := by rw [show L = uncurry η from rfl,end_uncurry]; exact u
  have j : (I ◁ R.ι) ≫ L = snd I (R : SSet) ≫ R.ι ≫ r := by
    unfold L; rw [← uncurry_natural_left,e,still,uncurry_curry]
  let a {n} (z : (I ⊗ Y : SSet).obj n) (x : (Comma i).obj n)
      (h : (over i).app n x = (base σ).app n z) : (I ⊗ J : SSet).obj n := (z.1,⟨(z.2,x),h.symm⟩)
  let q : Patch i (base σ) (source b) D := {
    apex z h := p.apex (c.app _ z) (lands z h)
    leg z h x hx := p.leg _ (lands z h) (L.app _ (a z x hx)) (evalEq l (a z x hx))
    an := by
      intro n m α z h
      rw [p.an]; exact p.apEqual (NatTrans.naturality_apply c α z).symm
    ln := by
      intro n m α z h x hx
      refine (p.ln α _ (lands z h) _ (evalEq l (a z x hx))).trans ?_
      exact p.atEqual (NatTrans.naturality_apply c α z).symm (NatTrans.naturality_apply L α (a z x hx)).symm
    left := by
      intro n z h x hx
      refine (p.left _ (lands z h) _ (evalEq l (a z x hx))).trans ?_
      have ht : (root i).app n (L.app _ (a z x hx)) = (root i).app _ x := evalEq t (a z x hx)
      exact (congrArg (fun w => b.app n (w,c.app n z)) ht).trans (constB z.1 z.2 _)
    right := by intro n z h x hx; exact p.right _ _ _ _ }
  have eq {n} (t : I.obj n) (y : Y.obj n) (h : t = time 0 n ∨ y ∈ F.obj n) :
      c.app n (t,y) = y := by
    rcases h with rfl|h
    · exact evalEq start y
    · exact fix t y h
  refine ⟨q,fun t y _ _ h => p.apEqual (eq t y h),?_⟩
  intro n t y h k z hz hh
  refine p.atEqual (eq t y hh) ?_
  rcases hh with rfl|hh
  · exact evalEq g (⟨(y,z),hz.symm⟩ : J.obj n)
  · exact evalEq j ((t,⟨⟨(y,z),hz.symm⟩,hh⟩) : (I ⊗ (R : SSet) : SSet).obj n)

end Patch
end GeoVolumeTwo.MotYonedaFree.Coherence

namespace GeoVolumeTwo.MotYonedaFree.Coherence
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open Border MappingUniversal Pointwise Pointwise.Comparison SSet Diagram Transport Family
variable {A B Y Z E K : SSet.{u}} {i : A ⟶ B}
local notation "Idx" => SimplexCategoryᵒᵖ
namespace Patch
variable {n : ℕ} {m : Idx}

abbrev domain (K : SSet.{u}) (n : ℕ) := (Δ[n] : SSet.{u}) ⊗ K
abbrev rim (n : ℕ) (S : K.Subcomplex) := (∂Δ[n]).unionProd S

def misses (x : (Δ[n+1] : SSet.{u}).obj m) : Prop :=
  ∃ j : Fin (n+1), ∀ a, stdSimplex.asOrderHom x a ≠ j.castSucc

def collapse (K : SSet.{u}) (n : ℕ) : I ⊗ domain K (n+1) ⟶ domain K (n+1) where
  app _ := ↾fun z => (stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom z.1 j = 0 then stdSimplex.asOrderHom z.2.1 j else Fin.last _, by
      intro a b h
      have w := (stdSimplex.asOrderHom z.1).monotone h
      have t := (stdSimplex.asOrderHom z.2.1).monotone h
      dsimp only
      split_ifs with ha hb hc
      · exact t
      · exact Fin.le_last _
      · exact False.elim (ha (le_antisymm (w.trans_eq hc) (Fin.zero_le _)))
      · exact le_rfl⟩, z.2.2)
  naturality := by intros; rfl

def fixed (K : SSet.{u}) (n : ℕ) : (domain K (n+1)).Subcomplex where
  obj _ := {x | ∀ a, stdSimplex.asOrderHom x.1 a = Fin.last _}
  map := by intro m l f x h j; exact h (f.unop.toOrderHom j)

/-- Part of the cylinder where contraction to the last vertex can use
the original boundary data. The remaining face is treated recursively. -/
def old (n : ℕ) (S : K.Subcomplex) : (I ⊗ domain K (n+1)).Subcomplex where
  obj m := {z | z.2.2 ∈ S.obj m ∨ misses z.2.1 ∨ z.1 = time 1 m ∨
      z.1 = time 0 m ∧ z.2.1 ∈ (∂Δ[n+1]).obj m}
  map := by
    intro m l f z h
    rcases z with ⟨z,x,k⟩
    rcases h with h|⟨j,h⟩|h|⟨h,h'⟩
    · exact .inl (S.map f h)
    · exact .inr (.inl ⟨j,fun a => h (f.unop.toOrderHom a)⟩)
    · change z = _ at h; subst z; exact .inr (.inr (.inl rfl))
    · change z = _ at h; subst z; exact .inr (.inr (.inr ⟨rfl,(∂Δ[n+1]).map f h'⟩))

lemma lands (S : K.Subcomplex) (z : (I ⊗ domain K (n+1) : SSet).obj m) (h : z ∈ (old n S).obj m) :
    (collapse K n).app m z ∈ (rim (n+1) S).obj m := by
  apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
  rcases z with ⟨t,x,k⟩
  rcases h with h|⟨j,h⟩|h|⟨h,h'⟩
  · exact .inl h
  · right
    intro g
    obtain ⟨a,ha⟩ := g j.castSucc
    change (if stdSimplex.asOrderHom t a = 0 then stdSimplex.asOrderHom x a else Fin.last _) = j.castSucc at ha
    split at ha
    · exact h a ha
    · exact (Fin.castSucc_lt_last _).ne ha.symm
  · change t = _ at h; subst t; right
    intro g
    obtain ⟨a,ha⟩ := g 0
    exact (Fin.castSucc_lt_last (0 : Fin (n+1))).ne (Eq.symm ha)
  · change t = _ at h; subst t
    exact .inr h'

def front (K : SSet.{u}) (n : ℕ) : domain (I ⊗ K) n ⟶ I ⊗ domain K (n+1) where
  app m := ↾fun z => (z.2.1, (stdSimplex.δ (Fin.last (n+1))).app m z.1,z.2.2)
  naturality := by intros; rfl

lemma frontVal (x : (Δ[n] : SSet.{u}).obj m) (a) :
    stdSimplex.asOrderHom ((stdSimplex.δ (Fin.last (n+1))).app m x) a =
    (stdSimplex.asOrderHom x a).castSucc := by
  change (Fin.last (n+1)).succAbove _ = _
  rw [Fin.succAbove_last]
  rfl

lemma timeBd (t : I.obj m) : t ∈ (∂Δ[1]).obj m ↔ t = time 1 m ∨ t = time 0 m := by
  constructor
  · intro h
    change ¬ Function.Surjective (stdSimplex.asOrderHom t) at h
    unfold Function.Surjective at h
    push Not at h
    obtain ⟨j,h⟩ := h
    fin_cases j
    · left; apply stdSimplex.ext; intro a
      have e : stdSimplex.asOrderHom t a ≠ 0 := h a
      change stdSimplex.asOrderHom t a = 1
      exact (show ∀ i : Fin 2, i ≠ 0 → i = 1 by decide) _ e
    · right; apply stdSimplex.ext; intro a
      have e : stdSimplex.asOrderHom t a ≠ 1 := h a
      change stdSimplex.asOrderHom t a = 0
      exact (show ∀ i : Fin 2, i ≠ 1 → i = 0 by decide) _ e
  · rintro (rfl|rfl) h
    · obtain ⟨j,hj⟩ := h 0; exact (by decide : (1 : Fin 2) ≠ 0) (show (1 : Fin 2) = 0 from hj)
    · obtain ⟨j,hj⟩ := h 1; exact (by decide : (0 : Fin 2) ≠ 1) (show (0 : Fin 2) = 1 from hj)

lemma frontRim (S : K.Subcomplex) (z : (domain (I ⊗ K) n).obj m) :
    (front K n).app m z ∈ (old n S).obj m ↔ z ∈ (rim n (rim 1 S)).obj m := by
  rcases z with ⟨x,t,k⟩
  erw [rim,rim,Subcomplex.mem_unionProd_iff,Subcomplex.mem_unionProd_iff,timeBd]
  let y := (stdSimplex.δ (Fin.last (n+1))).app m x
  have hy : y ∈ (∂Δ[n+1]).obj m := by
    intro h
    obtain ⟨a,ha⟩ := h (Fin.last _)
    exact (Fin.castSucc_lt_last _).ne ((frontVal x a).symm.trans ha)
  have e : misses y ↔ x ∈ (∂Δ[n]).obj m := by
    change misses y ↔ ¬ Function.Surjective (stdSimplex.asOrderHom x)
    constructor
    · rintro ⟨j,h⟩ s
      obtain ⟨a,ha⟩ := s j
      exact h a ((frontVal x a).trans (congrArg Fin.castSucc ha))
    · intro h; unfold Function.Surjective at h; push Not at h
      obtain ⟨j,h⟩ := h
      exact ⟨j,fun a ha => h a (Fin.castSucc_injective _ ((frontVal x a).symm.trans ha))⟩
  change (k ∈ S.obj m ∨ misses y ∨ t = time 1 m ∨ t = time 0 m ∧ y ∈ (∂Δ[n+1]).obj m) ↔
    (k ∈ S.obj m ∨ t = time 1 m ∨ t = time 0 m) ∨ x ∈ (∂Δ[n]).obj m
  rw [e]
  tauto

abbrev whole (n : ℕ) (S : K.Subcomplex) :=
  old n S ⊔ (rim (n+1) S).preimage (snd I (domain K (n+1)))

lemma frontIn (S : K.Subcomplex) (z : (domain (I ⊗ K) n).obj m) :
    (front K n).app m z ∈ (whole n S).obj m := by
  right
  apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
  right
  intro h
  obtain ⟨a,ha⟩ := h (Fin.last _)
  exact (Fin.castSucc_lt_last _).ne ((frontVal z.1 a).symm.trans ha)

lemma frontCover (S : K.Subcomplex) (z : (I ⊗ domain K (n+1) : SSet).obj m)
    (h : z ∈ (whole n S).obj m) (u : z ∉ (old n S).obj m) :
    ∃ t, (front K n).app m t = z := by
  rcases z with ⟨t,x,k⟩
  rcases h with h|h
  · exact (u h).elim
  have hx : x ∈ (∂Δ[n+1]).obj m := ((Subcomplex.mem_unionProd_iff _ _ _).mp
    (show (x,k) ∈ (rim (n+1) S).obj m from h)).resolve_left (fun w => u (.inl w))
  change ¬ Function.Surjective (stdSimplex.asOrderHom x) at hx
  unfold Function.Surjective at hx; push Not at hx
  obtain ⟨j,hj⟩ := hx
  induction j using Fin.lastCases with
  | cast j => exact (u (.inr (.inl ⟨j,hj⟩))).elim
  | last =>
    obtain ⟨f,hf⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (stdSimplex.objEquiv x) _ hj
    exact ⟨(stdSimplex.objEquiv.symm f,t,k),Prod.ext rfl
      (Prod.ext (stdSimplex.objEquiv.injective hf.symm) rfl)⟩

lemma frontInj (a b : (domain (I ⊗ K) n).obj m) (h : (front K n).app m a = (front K n).app m b) :
    a = b := by
  have e := congrArg (fun z => z.2.1) h
  refine Prod.ext ?_ (Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.2) h))
  apply stdSimplex.ext
  intro j
  apply Fin.castSucc_injective
  exact (frontVal a.1 j).symm.trans ((congrArg (fun x => stdSimplex.asOrderHom x j) e).trans
    (frontVal b.1 j))

lemma collapseFix (t : I.obj m) (x : (domain K (n+1)).obj m) (h : x ∈ (fixed K n).obj m) :
    (collapse K n).app m (t,x) = x := by
  refine Prod.ext ?_ rfl
  apply stdSimplex.ext
  intro a
  change (if stdSimplex.asOrderHom t a = 0 then stdSimplex.asOrderHom x.1 a else Fin.last _) =
    stdSimplex.asOrderHom x.1 a
  rw [h a]; simp

lemma lastFixed (S : K.Subcomplex) (d : ℕ) (x : (domain K (n+1)) _⦋d+1⦌)
    (h : x ∉ (rim (n+1) S).obj _) : Cylinder.lastPoint x ∈ (fixed K n).obj _ := by
  have s : Function.Surjective (stdSimplex.asOrderHom x.1) :=
    not_not.mp fun k => h ((Subcomplex.mem_unionProd_iff _ _ x).mpr (.inr k))
  obtain ⟨a,ha⟩ := s (Fin.last _)
  intro j
  exact le_antisymm (Fin.le_last _) (ha ▸ (stdSimplex.asOrderHom x.1).monotone (Fin.le_last a))

lemma oldSide {S : K.Subcomplex} {t : I.obj m} {y : (domain K (n+1)).obj m}
    (h : y ∈ (rim (n+1) S).obj m) (g : t = time 0 m ∨ y ∈ (fixed K n).obj m) :
    (t,y) ∈ (old n S).obj m := by
  rcases g with g|g
  · rcases (Subcomplex.mem_unionProd_iff _ _ y).mp h with e|e
    · exact .inl e
    · exact .inr (.inr (.inr ⟨g,e⟩))
  · exact .inr (.inl ⟨0,fun a => by rw [g a]; exact (Fin.castSucc_lt_last _).ne'⟩)

lemma rimAll (S : K.Subcomplex) (x : Vertex (domain K (n+1))) :
    x ∈ (rim (n+1) S).obj _ := by
  apply (Subcomplex.mem_unionProd_iff _ _ x).mpr
  right; rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial

lemma finish [E.Quasicategory] {σ : domain K (n+1) ⟶ B}
    {b : A ⊗ domain K (n+1) ⟶ E} {S : K.Subcomplex}
    {p : Patch i σ b (rim (n+1) S)}
    {q : Patch i (base σ) (source b) (old n S)} (e : Matches p q (fixed K n))
    (h : (q.pull (front K n) (R := rim n (rim 1 S))
      (fun _ _ hz => (frontRim S _).mpr hz)).Solves) :
    p.Solves := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨g,eg,_,_⟩ := attach q (front K n) (fun _ _ h => (frontRim S _).mpr h)
    (fun _ _ h => (frontRim S _).mp h) (fun a b _ => frontInj a b)
    (U := whole n S) le_sup_left (frontIn S) (frontCover S) z hz
  apply descend p (rimAll S) (fixed K n) (lastFixed S) g
    (fun _ => .inl (.inr (.inr (.inl rfl)))) (fun _ _ h => .inr h)
  · intro m t y h hy
    exact (eg.obj _ (oldSide h hy)).trans (e.ap t y h _ hy)
  · intro m t y h w hw hy
    exact (eg.line _ (oldSide h hy) w hw).trans (e.lg t y h _ w hw hy)

abbrev zeroV (n : ℕ) := stdSimplex.obj₀Equiv.{u} (n := n) |>.symm <| 0

def Start (S : K.Subcomplex) (P : Vertex K → Prop) : Prop :=
  ∀ (d : ℕ) (x : K _⦋d⦌), x ∉ S.obj _ → P (Relative.FirstPoint x)

def nextP (P : Vertex K → Prop) (t : Vertex (I ⊗ K)) : Prop :=
  t.1 = time 0 _ ∧ P t.2

lemma nextStart {S : K.Subcomplex} {P : Vertex K → Prop} (h : Start S P) :
    Start (rim 1 S) (nextP P) := by
  intro d x hx
  have hh := mt (Subcomplex.mem_unionProd_iff _ _ x).mpr hx
  have s : Function.Surjective (stdSimplex.asOrderHom x.1) :=
    not_not.mp (fun k => hh (.inr k))
  obtain ⟨j,hj⟩ := s 0
  refine ⟨?_,h d x.2 (fun k => hh (.inl k))⟩
  apply stdSimplex.obj₀Equiv.injective
  exact le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)

abbrev along (K : SSet.{u}) (α : Δ[n] ⟶ B) := fst Δ[n] K ≫ α
abbrev family (n : ℕ) (b : A ⊗ K ⟶ E) := (A ◁ snd Δ[n] K) ≫ b

lemma zeroStep [E.Quasicategory] (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (α : Δ[0] ⟶ B) (b : A ⊗ K ⟶ E)
    (S : K.Subcomplex) (P : Vertex K → Prop) (st : Start S P)
    (p : Patch i (along K α) (family 0 b) (rim 0 S))
    (hi : ∀ (k : Vertex K) (h : (zeroV 0,k) ∈ (rim 0 S).obj (op ⦋0⦌)), P k →
      p.UniversalAt (zeroV 0,k) h) : p.Solves := by
  obtain ⟨x,rfl⟩ := SSet.yonedaEquiv.symm.surjective α
  revert p
  unfold along
  rw [yonedaEquiv_symm_zero,comp_const]
  intro p hi
  obtain ⟨q,e,_⟩ := vertexStep x (hs x) he p (fun y => P y.2)
    (fun n z h => st (n+1) z.2 (fun hz => h ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl hz))))
    (by
      rintro ⟨y,k⟩ h hk
      have eq : y = zeroV 0 := by apply stdSimplex.obj₀Equiv.injective; exact @Subsingleton.elim (Fin 1) _ _ _
      subst y; exact hi k h hk)
  exact ⟨q,e⟩

/-- Fill over a simplex and a relative parameter space. For the face
opposite the last vertex, adjoin the deformation interval to the parameters.
Every new parameter simplex starts at time zero, where the original
universal cone is still available. -/
theorem simplex [B.Quasicategory] [E.Quasicategory] (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (n : ℕ) (α : Δ[n] ⟶ B) (b : A ⊗ K ⟶ E)
    (S : K.Subcomplex) (P : Vertex K → Prop) (st : Start S P)
    (p : Patch i (along K α) (family n b) (rim n S))
    (hi : ∀ (k : Vertex K) (h : (zeroV n,k) ∈ (rim n S).obj (op ⦋0⦌)), P k →
      p.UniversalAt (zeroV n,k) h) : p.Solves := by
  induction n generalizing K with
  | zero => exact zeroStep hs he α b S P st p hi
  | succ n ih =>
    have cs : MappingCore.atEnd 0 (domain K (n+1)) ≫ collapse K n = 𝟙 _ := by
      apply NatTrans.ext; funext m; ext z
      refine Prod.ext ?_ rfl
      apply stdSimplex.ext; intro a; rfl
    obtain ⟨q,e⟩ := deform p (fixed K n) (old n S) (collapse K n) cs
      (collapseFix) (lands S) (by intros; rfl)
    apply finish e
    let r := front K n
    let l : rim n (rim 1 S) ≤ (old n S).preimage r := fun _ _ hz => (frontRim S _).mpr hz
    let a := stdSimplex.δ (Fin.last (n+1)) ≫ α
    let f := (A ◁ snd I K) ≫ b
    apply ih a f (rim 1 S) (nextP P) (nextStart st) (q.pull r l)
    intro k h hk
    apply pullUniv
    rcases k with ⟨t,y⟩
    rcases hk with ⟨ht,hy⟩
    change t = _ at ht
    subst t
    have eq : r.app _ (zeroV n,(time 0 _,y)) = (time 0 _,(zeroV (n+1),y)) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      apply stdSimplex.ext; intro j
      exact frontVal (zeroV.{u} n) j
    have u := hi y (rimAll S _) hy
    generalize_proofs k₀
    revert k₀
    rw [eq]
    exact e.univ _ u

end Patch
end GeoVolumeTwo.MotYonedaFree.Coherence

namespace GeoVolumeTwo.MotYonedaFree.Coherence
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open Border MappingUniversal Pointwise Pointwise.Comparison SSet Diagram Transport Family
variable {A B Y Z E K : SSet.{u}} {i : A ⟶ B}
local notation "Idx" => SimplexCategoryᵒᵖ
namespace Patch
variable {σ : Y ⟶ B} {b : A ⊗ Y ⟶ E} {S U : Y.Subcomplex}
  {R : Z.Subcomplex}

def Valid (p : Patch i σ b S) : Prop :=
  ∀ (y : Vertex Y) h, p.UniversalAt y h

lemma reflect (p : Patch i σ b S) (r : Z ⟶ Y) (l : R ≤ S.preimage r)
    (z : Vertex Z) (hz : z ∈ R.obj _) (v : (p.pull r l).UniversalAt z hz) :
    p.UniversalAt (r.app _ z) (l _ hz) := by
  intro x k a d m e
  obtain ⟨L,hL,u⟩ := v x k a d m e
  refine ⟨L,?_,?_⟩
  · have eq : atParam A z ≫ (A ◁ r) = atParam A (r.app _ z) := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · change SSet.const z ≫ r = SSet.const _
        rw [const_comp]
    rw [← Category.assoc (atParam A z),eq] at hL; exact hL
  · intro n t y hy h g
    let w := Z.map (n.unop.const _ 0).op z
    have eq : r.app n w = y := by
      rw [hy,← const_comp]
      rfl
    have hw : w ∈ R.obj _ := R.map _ hz
    have eg : (over i).app n (k.app n t) = σ.app _ (r.app n w) := by rw [eq,g]
    exact (u t w rfl hw eg).trans (p.extLeg eq)

lemma eqPatch {p q : Patch i σ b S}
    (a : ∀ {n} (y : Y.obj n) h, p.apex y h = q.apex y h)
    (f : ∀ {n} (y : Y.obj n) h z e, p.leg y h z e = q.leg y h z e) : p = q := by
  cases p; cases q
  congr
  · funext n y h; exact a y h
  · funext n y h z e; exact f y h z e

lemma attachValid (p : Patch i σ b S) (v : p.Valid) (r : Z ⟶ Y) (l : R ≤ S.preimage r)
    (back : S.preimage r ≤ R)
    (inj : ∀ {n} (z w : Z.obj n), z ∉ R.obj n → r.app n z = r.app n w → z = w)
    (old : S ≤ U) (inside : ∀ {n} (z : Z.obj n), r.app n z ∈ U.obj n)
    (cover : ∀ {n} (y : Y.obj n), y ∈ U.obj n → y ∉ S.obj n → ∃ z, r.app n z = y)
    (q : Patch i (r ≫ σ) ((A ◁ r) ≫ b) ⊤) (hq : Extends (p.pull r l) q) (vq : q.Valid) :
    ∃ d : Patch i σ b U, Extends p d ∧ d.Valid ∧
      (∀ {n} (z : Z.obj n), d.apex (r.app n z) (inside z) = q.apex z trivial) ∧
      ∀ {n} (z : Z.obj n) w e, d.leg (r.app n z) (inside z) w e = q.leg z trivial w e := by
  obtain ⟨d,e,a,f⟩ := attach p r l back inj old inside cover q hq
  have h : d.pull r (R := ⊤) (fun _ z _ => inside z) = q :=
    eqPatch (fun z _ => a z) (fun z _ => f z)
  refine ⟨d,e,?_,a,f⟩
  intro y hy
  by_cases k : y ∈ S.obj _
  · exact e.univ (v y k)
  obtain ⟨z,rfl⟩ := cover y hy k
  apply reflect d r (R := ⊤) (fun _ z _ => inside z) z trivial
  rw [h]; exact vq _ _

lemma fillValid [B.Quasicategory] [E.Quasicategory] (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (n : ℕ) (α : Δ[n] ⟶ B) (b : A ⊗ K ⟶ E)
    (S : K.Subcomplex) (p : Patch i (along K α) (family n b) (rim n S)) (v : p.Valid) :
    ∃ q : Patch i (along K α) (family n b) ⊤, Extends p q ∧ q.Valid := by
  cases n with
  | zero =>
    obtain ⟨x,rfl⟩ := SSet.yonedaEquiv.symm.surjective α
    revert p
    unfold along; rw [yonedaEquiv_symm_zero,comp_const]
    intro p v
    obtain ⟨q,e,h⟩ := vertexStep x (hs x) he p (fun _ => True)
      (fun _ _ _ => trivial) (fun y hy _ => v y hy)
    exact ⟨q,e,fun y _ => h y trivial⟩
  | succ n =>
    obtain ⟨q,e⟩ := simplex hs he _ α b S (fun _ => True) (fun _ _ _ => trivial)
      p (fun k h _ => v _ h)
    exact ⟨q,e,fun y _ => e.univ (v y (rimAll S y))⟩

/-- A compatible extension over a subcomplex of the base, retaining the
prescribed parameter boundary everywhere and universality at every vertex. -/
structure Stage (i : A ⟶ B) (b : A ⊗ K ⟶ E) (S : K.Subcomplex) where
  region : B.Subcomplex
  data : Patch i (fst B K) ((A ◁ snd B K) ≫ b) (region.unionProd S)
  valid : data.Valid

namespace Stage
variable {b₀ : A ⊗ K ⟶ E} {S₀ : K.Subcomplex}
instance : Preorder (Stage i b₀ S₀) where
  le p q := p.region ≤ q.region ∧ p.data.Extends q.data
  le_refl p := ⟨le_rfl,le_rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  le_trans p q r h k := ⟨h.1.trans k.1,h.2.le.trans k.2.le,
    fun y hy => (k.2.obj y _).trans (h.2.obj y hy),
    fun y hy z e => (k.2.line y _ z e).trans (h.2.line y hy z e)⟩

lemma bound (c : Set (Stage i b₀ S₀)) (hc : IsChain (· ≤ ·) c)
    (p : Stage i b₀ S₀) (hp : p ∈ c) : ∃ ub, ∀ z ∈ c, z ≤ ub := by
  classical
  let V : B.Subcomplex := {
    obj n := {x | ∃ d ∈ c, x ∈ d.region.obj n}
    map := by
      rintro n m g x ⟨d,hd,h⟩
      exact ⟨d,hd,d.region.map g h⟩ }
  let W := V.unionProd S₀
  have up (d : Stage i b₀ S₀) (hd : d ∈ c) : d.region.unionProd S₀ ≤ W := by
    intro n y h
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    exact ((Subcomplex.mem_unionProd_iff _ _ _).mp h).imp_right fun e => ⟨d,hd,e⟩
  have get {n} (y : (B ⊗ K : SSet).obj n) (h : y ∈ W.obj n) :
      ∃ d ∈ c, y ∈ (d.region.unionProd S₀).obj n := by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp h with h|⟨d,hd,h⟩
    · exact ⟨p,hp,(Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl h)⟩
    · exact ⟨d,hd,(Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr h)⟩
  let a {n} (y : (B ⊗ K : SSet).obj n) (h : y ∈ W.obj n) :=
    (get y h).choose.data.apex y (get y h).choose_spec.2
  let f {n} (y : (B ⊗ K : SSet).obj n) (h : y ∈ W.obj n) (z : (Comma i).obj n)
      (e : (over i).app n z = (fst B K).app n y) :=
    (get y h).choose.data.leg y (get y h).choose_spec.2 z e
  have aa (d : Stage i b₀ S₀) (hd : d ∈ c) {n} (y : (B ⊗ K : SSet).obj n)
      (h : y ∈ (d.region.unionProd S₀).obj n) : a y (up d hd n h) = d.data.apex y h := by
    let e := get y (up d hd n h)
    rcases hc.total hd e.choose_spec.1 with k|k
    · exact k.2.obj _ h
    · exact (k.2.obj _ e.choose_spec.2).symm
  have ff (d : Stage i b₀ S₀) (hd : d ∈ c) {n} (y : (B ⊗ K : SSet).obj n)
      (h : y ∈ (d.region.unionProd S₀).obj n) z e :
      f y (up d hd n h) z e = d.data.leg y h z e := by
    let l := get y (up d hd n h)
    rcases hc.total hd l.choose_spec.1 with k|k
    · exact k.2.line _ h z e
    · exact (k.2.line _ l.choose_spec.2 z e).symm
  let q : Patch i (fst B K) ((A ◁ snd B K) ≫ b₀) W := {
    apex := a
    leg := f
    an := by
      intro n m g y h
      let e := get y h
      exact (e.choose.data.an g _ e.choose_spec.2).trans
        (aa e.choose e.choose_spec.1 _ ((e.choose.region.unionProd S₀).map g e.choose_spec.2)).symm
    ln := by
      intro n m g y h z k
      let e := get y h
      exact (e.choose.data.ln g _ e.choose_spec.2 z k).trans
        (ff e.choose e.choose_spec.1 _ ((e.choose.region.unionProd S₀).map g e.choose_spec.2) _ _).symm
    left := fun y h z e => (get y h).choose.data.left _ _ z e
    right := fun y h z e => (get y h).choose.data.right _ _ z e }
  have ex (d : Stage i b₀ S₀) (hd : d ∈ c) : d.data.Extends q :=
    ⟨up d hd,aa d hd,ff d hd⟩
  have v : q.Valid := by
    intro y h
    obtain ⟨d,hd,l⟩ := get y h
    exact (ex d hd).univ (d.valid y l)
  exact ⟨⟨V,q,v⟩,fun d hd => ⟨fun _ _ h => ⟨d,hd,h⟩,ex d hd⟩⟩

lemma missing (V : B.Subcomplex) (hv : ¬ ⊤ ≤ V) :
    ∃ (n : ℕ) (x : B.nonDegenerate n), V.preimage (SSet.yonedaEquiv.symm x.val) = ∂Δ[n] := by
  classical
  have ex : ∃ n : ℕ, ∃ x : B.nonDegenerate n, x.val ∉ V.obj _ := by
    by_contra! e
    apply hv
    intro m y _
    obtain ⟨k,f,_,z,rfl⟩ := B.exists_nonDegenerate y
    exact V.map f.op (e k z)
  let n := Nat.find ex
  obtain ⟨x,hx⟩ := Nat.find_spec ex
  change B.nonDegenerate n at x
  refine ⟨n,x,le_antisymm ?_ ?_⟩
  · intro m y h k
    obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective y
    have : Epi f := SimplexCategory.epi_iff_surjective.mpr k
    exact hx ((Subcomplex.ofSimplex_le_iff _ V).mp (by
      rw [← Subcomplex.ofSimplex_map_of_epi f x.val]
      exact (Subcomplex.ofSimplex_le_iff _ V).mpr h))
  · have small (d : ℕ) (hd : d < n) (y : B _⦋d⦌) : y ∈ V.obj _ := by
      obtain ⟨k,f,_,z,rfl⟩ := B.exists_nonDegenerate y
      apply V.map f.op
      by_contra h
      exact (Nat.not_le_of_lt ((SimplexCategory.le_of_epi f).trans_lt hd)) (Nat.find_min' ex ⟨z,h⟩)
    clear hx
    intro m y h
    obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective y
    change B.map f.op x.val ∈ V.obj _
    generalize n = d at x f small h ⊢
    cases d with
    | zero => rw [boundary_zero] at h; contradiction
    | succ d =>
      obtain ⟨j,g,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f h
      rw [op_comp,B.map_comp,ConcreteCategory.comp_apply]
      exact V.map g.op (small d (Nat.lt_succ_self _) _)

lemma attachCell [B.Quasicategory] [E.Quasicategory] (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (p : Stage i b₀ S₀) (n : ℕ) (x : B.nonDegenerate n)
    (hx : p.region.preimage (SSet.yonedaEquiv.symm x.val) = ∂Δ[n]) :
    ∃ q, p ≤ q ∧ x.val ∈ q.region.obj _ := by
  let α := SSet.yonedaEquiv.symm x.val
  let r := α ▷ K
  let V := p.region ⊔ Subcomplex.range α
  have lens {m} (z : (domain K n).obj m) :
      r.app m z ∈ (p.region.unionProd S₀).obj m ↔ z ∈ (rim n S₀).obj m := by
    erw [Subcomplex.mem_unionProd_iff,rim,Subcomplex.mem_unionProd_iff,← hx]
    rfl
  have l : rim n S₀ ≤ (p.region.unionProd S₀).preimage r := fun _ z => (lens z).mpr
  have inj {m} (z w : (domain K n).obj m) (h : z ∉ (rim n S₀).obj m)
      (e : r.app m z = r.app m w) : z = w := by
    have miss : z.1 ∉ (∂Δ[n]).obj _ :=
      fun k => h ((Subcomplex.mem_unionProd_iff _ _ z).mpr (.inr k))
    have eq : α.app _ z.1 = α.app _ w.1 := congrArg (fun v => v.1) e
    refine Prod.ext ?_ (congrArg (fun v => v.2) e)
    obtain ⟨f,hf⟩ := stdSimplex.objEquiv.symm.surjective z.1
    obtain ⟨g,hg⟩ := stdSimplex.objEquiv.symm.surjective w.1
    rw [← hf] at miss eq ⊢
    rw [← hg] at eq ⊢
    have : Epi f := SimplexCategory.epi_iff_surjective.mpr (not_not.mp miss)
    exact congrArg stdSimplex.objEquiv.symm (B.unique_nonDegenerate_map _ f x rfl g x eq)
  have old : p.region.unionProd S₀ ≤ V.unionProd S₀ := by
    intro m y h
    exact (Subcomplex.mem_unionProd_iff _ _ y).mpr
      (((Subcomplex.mem_unionProd_iff _ _ y).mp h).imp_right Or.inl)
  have inside {m} (z : (domain K n).obj m) : r.app m z ∈ (V.unionProd S₀).obj m :=
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (.inr ⟨z.1,rfl⟩))
  have cover {m} (y : (B ⊗ K : SSet).obj m) (h : y ∈ (V.unionProd S₀).obj m)
      (u : y ∉ (p.region.unionProd S₀).obj m) : ∃ z, r.app m z = y := by
    rcases (Subcomplex.mem_unionProd_iff _ _ y).mp h with h|h|⟨z,h⟩
    · exact (u ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl h))).elim
    · exact (u ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr h))).elim
    · exact ⟨(z,y.2),Prod.ext h rfl⟩
  have valid : (p.data.pull r l).Valid := fun z hz =>
    pullUniv p.data r l z hz (p.valid _ _)
  obtain ⟨q,e,hq⟩ := fillValid hs he n α b₀ S₀ (p.data.pull r l) valid
  obtain ⟨d,t,u,_,_⟩ := attachValid p.data p.valid r l (fun _ z => (lens z).mp)
    inj old inside cover q e hq
  refine ⟨⟨V,d,u⟩,⟨le_sup_left,t⟩,.inr ?_⟩
  change x.val ∈ (Subcomplex.range (SSet.yonedaEquiv.symm x.val)).obj _
  rw [Subcomplex.range_eq_ofSimplex,Equiv.apply_symm_apply]
  exact (Subcomplex.ofSimplex_le_iff _ _).mp le_rfl

/-- A maximal compatible extension covers the base. Otherwise a missing
nondegenerate simplex of minimal dimension can be attached along its boundary. -/
lemma complete [B.Quasicategory] [E.Quasicategory] (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (p : Stage i b₀ S₀) :
    ∃ q : Patch i (fst B K) ((A ◁ snd B K) ≫ b₀) ⊤, p.data.Extends q ∧ q.Valid := by
  obtain ⟨d,e,h⟩ := zorn_le_nonempty_Ici₀ p (fun c _ => bound c) p le_rfl
  have f : ⊤ ≤ d.region := by
    by_contra ne
    obtain ⟨n,x,hx⟩ := missing d.region ne
    obtain ⟨q,u,v⟩ := attachCell hs he d n x hx
    have k : x.val ∈ d.region.obj _ := (h u).1 _ v
    have s : SSet.yonedaEquiv (𝟙 Δ[n]) ∈
        (d.region.preimage (SSet.yonedaEquiv.symm x.val)).obj (op ⦋n⦌) := by
      change (SSet.yonedaEquiv.symm x.val).app _ (SSet.yonedaEquiv (𝟙 Δ[n])) ∈ d.region.obj _
      rw [← SSet.yonedaEquiv_comp,Category.id_comp,Equiv.apply_symm_apply]
      exact k
    rw [hx] at s
    exact s Function.surjective_id
  have eq : d.region.unionProd S₀ = ⊤ := top_unique (fun _ y _ =>
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (f _ (Set.mem_univ y.1))))
  have aux (U : (B ⊗ K : SSet).Subcomplex) (a : Patch i (fst B K) ((A ◁ snd B K) ≫ b₀) U)
      (ha : p.data.Extends a) (v : a.Valid) (w : U = ⊤) :
      ∃ q : Patch i (fst B K) ((A ◁ snd B K) ≫ b₀) ⊤, p.data.Extends q ∧ q.Valid := by
    subst U
    exact ⟨a,ha,v⟩
  exact aux _ _ e.2 d.valid eq
end Stage

variable {m : Arr A ⟶ Comma i} {b₀ : A ⊗ K ⟶ E} {S₀ : K.Subcomplex}
  {a : B ⊗ (S₀ : SSet) ⟶ E} {H : Comma i ⊗ (S₀ : SSet) ⟶ Arr E}
  {G : Arr A ⊗ K ⟶ Arr E}

abbrev param (B : SSet.{u}) (S : K.Subcomplex) := S.preimage (snd B K)
abbrev input (B : SSet.{u}) (b : A ⊗ K ⟶ E) := (A ◁ snd B K) ≫ b

def prescribed (h : ConesOver i ((A ◁ S₀.ι) ≫ b₀) a H) :
    Patch i (fst B K) (input B b₀) (param B S₀) where
  apex y hy := a.app _ (y.1,⟨y.2,hy⟩)
  leg y hy z _ := H.app _ (z,⟨y.2,hy⟩)
  an := by
    intro n l g y hy
    exact (NatTrans.naturality_apply a g ((y.1,⟨y.2,hy⟩) : (B ⊗ (S₀ : SSet) : SSet).obj n)).symm
  ln := by
    intro n l g y hy z e
    exact (NatTrans.naturality_apply H g ((z,⟨y.2,hy⟩) : (Comma i ⊗ (S₀ : SSet) : SSet).obj n)).symm
  left := by intro n y hy z e; exact evalEq h.left (z,⟨y.2,hy⟩)
  right := by
    intro n y hy z e
    exact (evalEq h.right (z,⟨y.2,hy⟩)).trans
      (congrArg (fun u => a.app n (u,⟨y.2,hy⟩)) e)

lemma paramZero (a : A ⊗ K ⟶ E) (x : Vertex A) (t : Vertex K) :
    (atParam A t ≫ a).app _ x = a.app _ (x,t) := by
  change a.app _ (x,(SSet.const (X := A) t).app _ x) = _
  rw [constVertex]

lemma prescribeValid (h : ConesOver i ((A ◁ S₀.ι) ≫ b₀) a H) :
    (prescribed h).Valid := by
  rintro ⟨y,t⟩ ht x k l r d e
  change y = x at e; subst x
  have f := h.fibers ⟨t,ht⟩ y k l r d
  rw [paramZero] at f
  refine ⟨_,f,?_⟩
  intro n v w hw ha g
  subst w
  rfl

lemma arrowMono [Mono i] (hm : ImageSquare i m) : Mono m := by
  constructor
  intro T x y e
  apply uncurry_injective
  apply (cancel_mono i).mp
  rw [← uncurry_natural_right,← uncurry_natural_right]
  apply congrArg uncurry
  change x ≫ act i = y ≫ act i
  rw [← hm.line,← Category.assoc,← Category.assoc,e]

lemma imageLevel (hm : ImageSquare i m) {n : Idx} (y : A.obj n) (z : (Comma i).obj n)
    (e : (over i).app n z = i.app n y) :
    ∃ d : (Arr A).obj n, (tgt A).app _ d = y ∧ m.app _ d = z := by
  obtain ⟨d,u,v⟩ := hm.lift _ (SSet.yonedaEquiv.symm y) (SSet.yonedaEquiv.symm z) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact e)
  exact ⟨SSet.yonedaEquiv d,by rw [← SSet.yonedaEquiv_comp,u,Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp,v,Equiv.apply_symm_apply]⟩

lemma injApp {X W : SSet.{u}} (f : X ⟶ W) [Mono f] (n : Idx) :
    Function.Injective (f.app n) :=
  (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance _)

def imageData [Mono i] (hm : ImageSquare i m) (h : RelativeData i m S₀ b₀ a H G) :
    Patch i ((i ▷ K) ≫ fst B K) ((A ◁ (i ▷ K)) ≫ input B b₀) ⊤ where
  apex y _ := b₀.app _ y
  leg y _ z e := G.app _ ((imageLevel hm y.1 z e).choose,y.2)
  an := by intro n l g y _; exact (NatTrans.naturality_apply b₀ g y).symm
  ln := by
    intro n l g y hy z e
    have : Mono m := arrowMono hm
    let x := imageLevel hm y.1 z e
    refine (NatTrans.naturality_apply G g ((x.choose,y.2) : (Arr A ⊗ K : SSet).obj n)).symm.trans ?_
    apply congrArg (G.app l)
    refine Prod.ext ?_ rfl
    apply injApp m l
    have he : (over i).app l ((Comma i).map g z) = i.app l (A.map g y.1) := by
      rw [NatTrans.naturality_apply,NatTrans.naturality_apply]; exact congrArg (B.map g) e
    exact (NatTrans.naturality_apply m g x.choose).trans ((congrArg ((Comma i).map g) x.choose_spec.2).trans
      (imageLevel hm _ _ he).choose_spec.2.symm)
  left := by
    intro n y hy z e
    let x := imageLevel hm y.1 z e
    refine (evalEq h.left (x.choose,y.2)).trans ?_
    have eq : (root i).app n z = (src A).app n x.choose :=
      (congrArg ((root i).app n) x.choose_spec.2.symm).trans (evalEq hm.tip _)
    exact congrArg (fun w => b₀.app n (w,y.2)) eq.symm
  right := by
    intro n y hy z e
    let x := imageLevel hm y.1 z e
    exact (evalEq h.right (x.choose,y.2)).trans
      (congrArg (fun w => b₀.app n (w,y.2)) x.choose_spec.1)

lemma imageLeg [Mono i] (hm : ImageSquare i m) (h : RelativeData i m S₀ b₀ a H G)
    {n : Idx} (y : (A ⊗ K : SSet).obj n) (z : (Comma i).obj n)
    (e : (over i).app n z = i.app n y.1) (d : (Arr A).obj n) (hd : m.app n d = z) :
    (imageData hm h).leg y trivial z e = G.app n (d,y.2) := by
  have : Mono m := arrowMono hm
  exact congrArg (fun w => G.app n (w,y.2))
    (injApp m n ((imageLevel hm y.1 z e).choose_spec.2.trans hd.symm))

lemma imageValid [Mono i] (hm : ImageSquare i m) (h : RelativeData i m S₀ b₀ a H G) :
    (imageData hm h).Valid := by
  rintro ⟨y,t⟩ ht x k l r d e
  change i.app _ y = x at e; subst x
  obtain ⟨z,_,zm⟩ := hm.lift _ (SSet.const y) k (by rw [const_comp]; exact l)
  have zl : z ≫ act i = arrows i _ := by rw [← hm.line,← Category.assoc,zm,d]
  have f := h.image t y z zl
  rw [paramZero] at f
  refine ⟨_,f,?_⟩
  intro n v w hw ha g
  subst w
  exact (imageLeg hm h _ _ g (z.app _ v) (evalEq zm v)).symm

lemma startStage [Mono i] (hm : ImageSquare i m) (h : RelativeData i m S₀ b₀ a H G) :
    ∃ p : Stage i b₀ S₀, (prescribed h.boundary).Extends p.data ∧
      ∃ l : ∀ {n} (z : (A ⊗ K : SSet).obj n), (i ▷ K).app n z ∈ (p.region.unionProd S₀).obj n,
        (∀ {n} (z : (A ⊗ K : SSet).obj n), p.data.apex ((i ▷ K).app n z) (l z) = b₀.app n z) ∧
        ∀ {n} (z : (A ⊗ K : SSet).obj n) w e,
          p.data.leg ((i ▷ K).app n z) (l z) w e = (imageData hm h).leg z trivial w e := by
  let V := Subcomplex.range i
  let U := V.unionProd S₀
  let r := i ▷ K
  let l : param A S₀ ≤ (param B S₀).preimage r := fun _ _ h => h
  have inj {n} (z w : (A ⊗ K : SSet).obj n) (_ : z ∉ (param A S₀).obj n)
      (e : r.app n z = r.app n w) : z = w :=
    Prod.ext (injApp i n (congrArg (fun y => y.1) e)) (congrArg (fun y => y.2) e)
  have old : param B S₀ ≤ U := fun _ y hy => (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl hy)
  have inside {n} (z : (A ⊗ K : SSet).obj n) : r.app n z ∈ U.obj n :=
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr ⟨z.1,rfl⟩)
  have cover {n} (y : (B ⊗ K : SSet).obj n) (k : y ∈ U.obj n) (u : y ∉ (param B S₀).obj n) :
      ∃ z, r.app n z = y := by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp k with k|⟨x,hx⟩
    · exact (u k).elim
    · exact ⟨(x,y.2),Prod.ext hx rfl⟩
  have eq : ((prescribed h.boundary).pull r l).Extends (imageData hm h) := by
    refine ⟨le_top,?_,?_⟩
    · intro n y hy
      exact (evalEq h.agree (y.1,⟨y.2,hy⟩)).symm
    · intro n y hy z e
      let t := imageLevel hm y.1 z e
      refine (evalEq h.agreeLine (t.choose,⟨y.2,hy⟩)).symm.trans ?_
      exact congrArg (fun w => H.app n (w,⟨y.2,hy⟩)) t.choose_spec.2
  obtain ⟨d,k,v,ap,lg⟩ := attachValid (prescribed h.boundary) (prescribeValid _) r l
    (fun _ _ h => h) inj old inside cover _ eq (imageValid hm h)
  exact ⟨⟨V,d,v⟩,k,inside,ap,lg⟩

variable (q : Patch i (fst B K) (input B b₀) ⊤)

def result : B ⊗ K ⟶ E where
  app _ := ↾fun y => q.apex y trivial
  naturality := by intro n l g; ext y; exact (q.an g y trivial).symm

def lines : Comma i ⊗ K ⟶ Arr E where
  app n := ↾fun z => q.leg ((over i).app n z.1,z.2) trivial z.1 rfl
  naturality := by
    intro n l g; ext z
    refine Eq.symm ((q.ln g _ trivial z.1 (show (over i).app n z.1 =
      (fst B K).app n ((over i).app n z.1,z.2) from rfl)).trans ?_)
    apply q.extLeg; apply Prod.ext
    · exact (NatTrans.naturality_apply (over i) g z.1).symm
    · rfl

lemma resultCones (v : q.Valid) : ConesOver i b₀ q.result q.lines := by
  constructor
  · ext n z; exact q.left ((over i).app n z.1,z.2) trivial z.1 rfl
  · ext n z; exact q.right ((over i).app n z.1,z.2) trivial z.1 rfl
  · intro t x k l r d
    obtain ⟨L,hL,u⟩ := v (x,t) trivial x k l r d rfl
    have eq : L = k ≫ atParam (Comma i) t ≫ q.lines := by
      ext n z
      refine (u z _ rfl trivial (evalEq l z)).trans ?_
      exact q.extLeg (Prod.ext (evalEq l z).symm rfl)
    rw [paramZero,← eq]
    exact hL

theorem extend [B.Quasicategory] [E.Quasicategory] (i : A ⟶ B) [Mono i]
    (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) : ExtensionProblem i E := by
  intro m hm K S b a H G h
  obtain ⟨p,k,l,ap,lg⟩ := startStage hm h
  obtain ⟨q,t,v⟩ := Stage.complete hs he p
  refine ⟨q.result,q.lines,resultCones q v,?_,?_,?_,?_⟩
  · ext n y
    exact (t.obj _ (k.le n (show (y.1,y.2.val) ∈ (param B S).obj n from y.2.property))).trans
      (k.obj _ y.2.property)
  · ext n z
    exact (t.obj _ (l z)).trans (ap z)
  · ext n y
    have u : ((over i).app n y.1,y.2.val) ∈ (param B S).obj n := y.2.property
    exact (t.line _ (k.le n u) y.1 rfl).trans (k.line _ u y.1 rfl)
  · ext n z
    let y : (A ⊗ K : SSet).obj n := ((tgt A).app n z.1,z.2)
    have e : (over i).app n (m.app n z.1) = i.app n y.1 := evalEq hm.proj z.1
    refine (q.extLeg (x := ((over i).app n (m.app n z.1),z.2)) (y := (i ▷ K).app n y)
      (h := trivial) (k := trivial) (z := m.app n z.1) (e := rfl) (e' := e) (Prod.ext e rfl)).trans ?_
    exact (t.line _ (l y) _ e).trans ((lg y _ e).trans (imageLeg hm h y _ e z.1 rfl))

end Patch
end GeoVolumeTwo.MotYonedaFree.Coherence

namespace GeoVolumeTwo.MotYonedaFree
theorem families : Expected.families.{u,v} := by
  apply familiesOfExtension.{u,v}
  intro A B E hE hB i mono _ hs he
  exact Coherence.Patch.extend i hs he
end GeoVolumeTwo.MotYonedaFree
