import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSpanExpansion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifierLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredBoundaryExtension

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Based.Expansion
open GeoVolumeTwo Mot Motivic MappingCore MappingUniversal MotMappingCore
open MotMappingCore.Pointwise Comparison MotMappingPointwise SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {U T C : SSet.{u+1}}
abbrev I := (Δ[1] : SSet.{v})

variable {A : SSet.{v}}
lemma trivialUnit (h : Contractible A) : Kan.Trivial (toUnit A) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨d, e⟩ := h n a
  exact ⟨⟨d, e, SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩

lemma extendArrows [C.Quasicategory] (f g : T ⟶ C)
    (ht : ∀ x y : Vertex T, Contractible (mappingSpace (f.app _ x) (g.app _ y)))
    (j : U ⟶ T) [Mono j] (a : U ⟶ Arr C) (s : a ≫ src _ = j ≫ f) (t : a ≫ tgt _ = j ≫ g) :
    ∃ e : T ⟶ Arr C, e ≫ src _ = f ∧ e ≫ tgt _ = g ∧ j ≫ e = a := by
  have := unitKan.{u+1}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hl (x y : Vertex T) : Border.Local (toUnit C) (f.app _ x) (g.app _ y) := by
    intro V U e d l r _ _ _
    have : HasLiftingProperty U.ι (toUnit (mappingSpace (f.app _ x) (g.app _ y))) :=
      trivialUnit (ht x y) _ (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (restrictTo e l r) U.ι (toUnit _) (toUnit V) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨_,(mem sq.lift).1,(mem sq.lift).2,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · exact uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  obtain ⟨H,l,r,_,k⟩ := Border.relArrow (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) hl j a s t
    (uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _))
  exact ⟨H,l,r,k⟩

lemma connected [C.Quasicategory] (z : Vertex C) (h : Terminal z)
    (a b : T ⟶ Arr C) (s : a ≫ src C = b ≫ src C)
    (t : a ≫ tgt C = SSet.const z) (t' : b ≫ tgt C = SSet.const z) :
    ∃ H : I ⊗ T ⟶ Arr C, H ≫ src _ = snd _ _ ≫ b ≫ src _ ∧
      H ≫ tgt _ = snd _ _ ≫ b ≫ tgt _ ∧ atEnd 0 T ≫ H = a ∧ atEnd 1 T ≫ H = b := by
  let f := snd I T ≫ b ≫ src C
  let g := snd I T ≫ b ≫ tgt C
  let j := (β_ T (∂Δ[1] : SSet)).hom ≫ (∂Δ[1].ι ▷ T)
  have : Mono j := by
    constructor
    intro V a b e
    apply CartesianMonoidalCategory.hom_ext
    · exact congrArg (· ≫ snd I T) e
    · apply (cancel_mono ∂Δ[1].ι).mp
      exact congrArg (· ≫ fst I T) e
  obtain ⟨H,l,r,k⟩ := extendArrows f g
    (by intro x y; unfold g; rw [t',comp_const,constVertex]; exact h _) j (MotKan.both a b)
    (MotKan.both_ext s rfl) (MotKan.both_ext (t.trans t'.symm) rfl)
  exact ⟨H,l,r,congrArg (MotKan.ins T 0 ≫ ·) k,congrArg (MotKan.ins T 1 ≫ ·) k⟩
end
variable {J K C : SSet.{u+1}}

/-- The comparison uses both branches with their actual common source. -/
lemma common (s : Motivic.Span ⟶ C) :
    (src C).app _ (Named (branch 1 (by decide) ≫ s)) =
      (src C).app _ (Named (branch 2 (by decide) ≫ s)) := by
  suffices SSet.const (X := 𝟙_ SSet) (Named (branch 1 (by decide) ≫ s)) ≫ src C =
      SSet.const (X := 𝟙_ SSet) (Named (branch 2 (by decide) ≫ s)) ≫ src C by
    rw [const_comp,const_comp] at this
    simpa only [constVertex] using ConcreteCategory.congr_hom
      (NatTrans.congr_app this (Opposite.op ⦋0⦌)) PUnit.unit
  rw [src,← end_uncurry,← end_uncurry,constName,constName]
  unfold Mot.name
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry]
  let p := atEnd 0 (𝟙_ SSet.{u+1}) ≫ (Δ[1] ◁ toUnit _) ≫ (ρ_ _).hom
  suffices p ≫ branch 1 (by decide) = p ≫ branch 2 (by decide) by
    simpa only [p,Category.assoc] using congrArg (· ≫ s) this
  apply (cancel_mono Λ[2,0].ι).mp
  simp only [Category.assoc,branch,horn.ι_ι]
  rfl

lemma attach (i : J ⟶ K) (f : K ⟶ C) (z : Vertex C) (α : J ⟶ Arr C)
    (hs : α ≫ src C = i ≫ f) (ht : α ≫ tgt C = SSet.const z) :
    ∃ (B W : SSet.{u+1}) (o : 𝟙_ SSet ⟶ B) (l : Δ[1] ⊗ J ⟶ B)
      (uK : K ⟶ W) (m : B ⟶ W) (D : W ⟶ C),
      IsPushout (toUnit J) (atEnd 1 J) o l ∧ IsPushout i (atEnd 0 J ≫ l) uK m ∧
      uK ≫ D = f ∧ o ≫ m ≫ D = SSet.const z ∧ l ≫ m ≫ D = uncurry α := by
  have p := IsPushout.of_hasPushout (toUnit J) (atEnd 1 J)
  obtain ⟨g,go,gl⟩ := p.exists_desc (SSet.const z) (uncurry α)
    (by rw [comp_const,end_uncurry]; exact ht.symm)
  have q := IsPushout.of_hasPushout i (atEnd 0 J ≫ Limits.pushout.inr (toUnit J) (atEnd 1 J))
  obtain ⟨D,d,e⟩ := q.exists_desc f g (by rw [Category.assoc,gl,end_uncurry]; exact hs.symm)
  exact ⟨_,_,_,_,_,_,D,p,q,d,by rw [e,go],by rw [e,gl]⟩

/-- A prescribed diagonal into the terminal object can be used as the composite. -/
lemma terminalTriangle [C.Quasicategory] (z : Vertex C) (hz : Terminal z)
    (e r α : J ⟶ Arr C) (matchEnds : e ≫ tgt C = r ≫ src C)
    (s : α ≫ src C = e ≫ src C) (t : α ≫ tgt C = SSet.const z)
    (k : r ≫ tgt C = SSet.const z) :
    ∃ w : J ⟶ Tri C, w ≫ edgeRestriction C 2 = e ∧ w ≫ edgeRestriction C 0 = r ∧
      w ≫ edgeRestriction C 1 = α := by
  obtain ⟨w,l,m⟩ := Comparison.compose e r matchEnds
  obtain ⟨H,p,q,b,d⟩ := connected z hz α (w ≫ edgeRestriction C 1)
    (by rw [(faceEnds w).1,l,s]) t (by rw [(faceEnds w).2.1,m,k])
  let E := curry H
  have st : E ≫ src _ = α := by rw [src,← end_uncurry]; unfold E; rw [uncurry_curry,b]
  have en : E ≫ tgt _ = w ≫ edgeRestriction C 1 := by
    rw [tgt,← end_uncurry]; unfold E; rw [uncurry_curry,d]
  obtain ⟨v,v₀,v₁,v₂⟩ := MotCompact.Reflect.paste w (Square.tri E 1) (deg 0 e)
    (by rw [Square.top,en]) (l.trans (degId 0 e 0 (.inl rfl)).symm)
    (by
      rw [Square.left,MotMappingExistence.degOther 0 e 2 (.inl ⟨rfl,rfl⟩)]
      apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_curry]
      rw [uncurry_curry,p,(faceEnds w).1,l])
  obtain ⟨u,u₀,u₂,u₁,_⟩ := rectify (Limits.initial.to J) 1 v (Square.tri E 0)
    (Limits.initial.to _) (v₁.trans (Square.seam E).symm)
    (by
      change Square.tri E 0 ≫ edgeRestriction C 0 = deg 1 (v ≫ edgeRestriction C 0) ≫ edgeRestriction C 0
      rw [Square.right,v₀,m,MotMappingExistence.degOther 1 r 0 (.inr ⟨rfl,rfl⟩)]
      apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_curry]
      rw [uncurry_curry,q,(faceEnds w).2.1,m]) (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  exact ⟨u,u₂.trans (v₂.trans (degId 0 e 1 (.inr rfl))),u₀.trans (v₀.trans m),
    u₁.trans ((Square.bottom E).trans st)⟩

lemma compareZero [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (s : Motivic.Span ⟶ C) (z : Vertex C) (hz : Terminal z)
    (start : (src C).app _ (Named (branch 2 (by decide) ≫ s)) = apex _ c)
    (finish : (tgt C).app _ (Named (branch 1 (by decide) ≫ s)) = z)
    (α : J ⟶ Arr C) (p : α ≫ src C = f) (q : α ≫ tgt C = SSet.const z) :
    ∃ w : J ⟶ Tri C, w ≫ edgeRestriction C 2 = legs _ c ∧
      w ≫ edgeRestriction C 0 = SSet.const (Named (branch 1 (by decide) ≫ s)) ∧
      w ≫ edgeRestriction C 1 = α := by
  have leg := MotFilteredCompactClosure.legEnds f c
  exact terminalTriangle z hz _ _ _ (by rw [leg.2,const_comp,common,start])
    (p.trans leg.1.symm) q (by rw [const_comp,finish])

section
variable {A T U : SSet.{u+1}}
open Square

/-- Relative factorization of a family of cones through an initial cone,
allowing its target to vary over the parameter simplicial set. -/
lemma factorFamily [A.Quasicategory] [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (y : Vertex C) (g : A ⟶ C) (F : A ⟶ C) (eq : F = SSet.const y) (c : Vertex (paths F g)) (hc : Initial c)
    (x : T ⟶ A) (z : T ⟶ Arr C) (zs : z ≫ src _ = SSet.const y) (zt : z ≫ tgt _ = x ≫ g)
    (d : U ⟶ Arr A) (ds : d ≫ src _ = SSet.const (foot c)) (dt : d ≫ tgt _ = j ≫ x)
    (v : U ⟶ Tri C) (l : v ≫ edgeRestriction C 2 = SSet.const (bar c))
    (r : v ≫ edgeRestriction C 0 = d ≫ act g) (t : v ≫ edgeRestriction C 1 = j ≫ z) :
    ∃ (D : T ⟶ Arr A) (w : T ⟶ Tri C), j ≫ D = d ∧ j ≫ w = v ∧
      D ≫ src _ = SSet.const (foot c) ∧ D ≫ tgt _ = x ∧
      w ≫ edgeRestriction C 2 = SSet.const (bar c) ∧ w ≫ edgeRestriction C 0 = D ≫ act g ∧
      w ≫ edgeRestriction C 1 = z := by
  subst F
  let b := pack (f := SSet.const y) (g := g) x z (by rw [comp_const,zs]) zt
  let a := v ≫ edgeRestriction C 1
  have hs : a ≫ src C = SSet.const y := by unfold a; rw [t,Category.assoc,zs,comp_const]
  obtain ⟨w,p,q⟩ := Square.glue v (deg 0 a) (degId 0 a 1 (.inr rfl)).symm
  obtain ⟨e,eb,el⟩ := bundle (f := SSet.const y) (g := g) d w
    (by rw [← left,q]; exact degConst 0 a d y 2 hs (.inl ⟨rfl,rfl⟩))
    (by rw [← right,p,r])
  have es : e ≫ src _ = SSet.const c := by
    apply over_ext
    · erw [src,← ev,eb,const_comp]; exact ds
    · erw [src,← ev,el,const_comp]; exact (bottom w).symm.trans (by rw [p,l]; rfl)
  have et : e ≫ tgt _ = j ≫ b := by
    apply over_ext
    · erw [tgt,← ev,eb]; exact dt
    · erw [tgt,← ev,el,← top,q,degId 0 a 0 (.inl rfl)]; exact t
  have : (paths (SSet.const y) g).Quasicategory := pathsQuasi _ _
  obtain ⟨E,sE,tE,k⟩ := extendArrows (SSet.const c) b
    (by intro i h; rw [constVertex]; exact hc _) j e (by rw [es,comp_const]) et
  let W := E ≫ act (leg (SSet.const y) g)
  have jW : j ≫ W = w := by unfold W; rw [← Category.assoc,k,el]
  have B : tri W 0 ≫ edgeRestriction C 2 = SSet.const (bar c) := by
    rw [bottom]; unfold W; rw [src,ev,sE,const_comp]; rfl
  have H : tri W 1 ≫ edgeRestriction C 0 = z := by
    rw [top]; unfold W; rw [tgt,ev,tE]; rfl
  obtain ⟨u,u₂,u₀,u₁,ju⟩ := rectify j 0 (tri W 0) (tri W 1) v (seam W)
    (by
      change tri W 1 ≫ edgeRestriction C 2 = deg 0 (tri W 0 ≫ edgeRestriction C 2) ≫ edgeRestriction C 2
      rw [left,B,(arrSides E).1]
      exact (degConst 0 _ _ y 2 (by rw [atI,(barEnds c _).1,comp_const]) (.inl ⟨rfl,rfl⟩)).symm)
    (by rw [← triPre,jW,p]) (by rw [← triPre,jW,q])
  exact ⟨E ≫ act (base _ _),u,by rw [← Category.assoc,k,eb],ju,
    by rw [src,ev,sE,const_comp]; rfl,by rw [tgt,ev,tE]; rfl,u₂.trans B,
    u₀.trans ((right W).trans (arrSides E).2),u₁.trans H⟩
end

open Border MotCompact.Sections
variable {U T : SSet.{u+1}}

lemma swapBar (f : J ⟶ C) (c : Vertex (cocones f)) (T : SSet.{u+1}) :
    swap (SSet.const (X := T) c.val.2) = fst J T ≫ legs f c := by
  rw [← comp_const (toUnit T) c.val.2,swapLeft]
  apply uncurry_injective
  unfold legs
  dsimp only
  rw [uncurry_natural_left,Border.swap,uncurry_curry,uncurry_natural_left,uncurry_curry,
    uncurry_natural_left]
  rfl

lemma swapDiag (J : SSet.{u+1}) (e : T ⟶ Arr C) :
    swap (e ≫ act (Mot.diagonal J C)) = snd J T ≫ e := by
  apply uncurry_injective
  rw [Border.swap,uncurry_curry,act,uncurry_natural_right,uncurry_natural_left,Mot.diagonal,
    uncurry_curry,uncurry_natural_left]
  rfl

lemma triChange (e : T ⟶ Tri (Mapping J C)) (i : U ⟶ T) :
    swapTri (i ≫ e) = (J ◁ i) ≫ swapTri e := by
  apply uncurry_injective
  rw [swapTri,uncurry_curry,uncurry_natural_left,uncurry_natural_left,
    uncurry_natural_left,swapTri,uncurry_curry]
  rfl

lemma triDetect {a b : T ⟶ Tri (Mapping J C)} (h : swapTri a = swapTri b) : a = b := by
  apply uncurry_injective
  apply uncurry_injective
  have k := congrArg uncurry h
  rw [swapTri,swapTri,uncurry_curry,uncurry_curry] at k
  exact (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp k))

/-- A relative extension in the pointwise coordinates of the attachment. -/
lemma factorLegs [C.Quasicategory] (j : U ⟶ T) [Mono j]
    (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c)
    (x : T ⟶ C) (z : J ⊗ T ⟶ Arr C)
    (zs : z ≫ src _ = fst _ _ ≫ f) (zt : z ≫ tgt _ = snd _ _ ≫ x)
    (d : U ⟶ Arr C) (ds : d ≫ src _ = SSet.const (apex _ c)) (dt : d ≫ tgt _ = j ≫ x)
    (v : J ⊗ U ⟶ Tri C) (l : v ≫ edgeRestriction C 2 = fst _ _ ≫ legs _ c)
    (r : v ≫ edgeRestriction C 0 = snd _ _ ≫ d) (t : v ≫ edgeRestriction C 1 = (J ◁ j) ≫ z) :
    ∃ (D : T ⟶ Arr C) (w : J ⊗ T ⟶ Tri C), j ≫ D = d ∧ (J ◁ j) ≫ w = v ∧
      D ≫ src _ = SSet.const (apex _ c) ∧ D ≫ tgt _ = x ∧
      w ≫ edgeRestriction C 2 = fst _ _ ≫ legs _ c ∧
      w ≫ edgeRestriction C 0 = snd _ _ ≫ D ∧ w ≫ edgeRestriction C 1 = z := by
  obtain ⟨b,rfl⟩ := swapSurj z
  obtain ⟨a,rfl⟩ := swapTriSurj v
  have start : b ≫ src _ = SSet.const (Named f) := by
    apply uncurry_injective
    rw [src,← swapEnd,zs,constName,Mot.name,uncurry_natural_left,uncurry_curry]
    rfl
  have finish : b ≫ tgt _ = x ≫ Mot.diagonal J C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,zt,Mot.diagonal,uncurry_natural_left,uncurry_curry]
    rfl
  have eq : fixedDiagram f = SSet.const (Named f) := (constName _ f).symm
  obtain ⟨D,w,hD,hw,s,e,k,m,n⟩ := factorFamily j (Named f) (Mot.diagonal J C) _ eq c hc
    x b start finish d ds dt a (swapInj (by rw [swapFace,l,swapBar f c]))
    (swapInj (by rw [swapFace,r,swapDiag])) (swapInj (by rw [swapFace,t,swapLeft]))
  exact ⟨D,swapTri w,hD,by rw [← triChange,hw],s,e,by rw [← swapFace,k,swapBar f c],
    by rw [← swapFace,m,swapDiag],by rw [← swapFace,n]⟩

open Triangle
/-- Restrict a cocone to one edge, removing the identity along the top
of the resulting naturality square. -/
lemma alongEdge [C.Quasicategory] (s : K ⟶ C) (h : Vertex (cocones s))
    (p : T ⟶ Arr K) :
    Composite (p ≫ act s) (p ≫ tgt K ≫ legs _ h) (p ≫ src K ≫ legs _ h) := by
  let w := p ≫ act (legs _ h)
  have e := MotFilteredCompactClosure.legEnds s h
  have a : Square.tri w 1 ≫ edgeRestriction C 2 = p ≫ act s := by
    rw [Square.left,actComp,e.1]
  have b : Square.tri w 1 ≫ edgeRestriction C 0 = p ≫ tgt K ≫ legs _ h := by
    rw [Square.top]; unfold w; rw [tgt,ev,Category.assoc]
  obtain ⟨d,d₀,d₂,d₁,_⟩ := rectify (Limits.initial.to T) 1 (Square.tri w 1) (Square.tri w 0)
    (Limits.initial.to _) (Square.seam w).symm
    (by
      change Square.tri w 0 ≫ edgeRestriction C 0 =
        deg 1 (Square.tri w 1 ≫ edgeRestriction C 0) ≫ edgeRestriction C 0
      rw [Square.right,b,actComp,e.2]
      exact (degConst 1 _ p (apex _ h) 0
        (by rw [atI,Category.assoc,Category.assoc,e.2,comp_const,comp_const]) (.inr ⟨rfl,rfl⟩)).symm)
    (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  refine ⟨d,d₂.trans a,d₀.trans b,d₁.trans ?_⟩
  change Square.tri w 0 ≫ edgeRestriction C 2 = _
  rw [Square.bottom]; unfold w; rw [src,ev,Category.assoc]

lemma nameAct (q : Δ[1] ⟶ K) (s : K ⟶ C) :
    SSet.const (X := T) (Named q) ≫ act s = SSet.const (Named (q ≫ s)) := by
  rw [constName,constName,Category.assoc]
  congr 1

def endLeg (s : K ⟶ C) (h : Vertex (cocones s)) (q : Δ[1] ⟶ K) :=
  (legs s h).app _ ((tgt K).app _ (Named q))

lemma endLegEnds (s : K ⟶ C) (h : Vertex (cocones s)) (q : Δ[1] ⟶ K) :
    SSet.const (X := T) (endLeg s h q) ≫ src C = SSet.const ((tgt C).app _ (Named (q ≫ s))) ∧
    SSet.const (X := T) (endLeg s h q) ≫ tgt C = SSet.const (apex _ h) := by
  have e := MotFilteredCompactClosure.legEnds s h
  rw [endLeg,← const_comp,← const_comp,Category.assoc,Category.assoc,Category.assoc,
    Category.assoc,e.1,e.2,comp_const,comp_const]
  refine ⟨?_,rfl⟩
  rw [← Category.assoc,tgt,← ev,nameAct,const_comp]

lemma namedTriangle [C.Quasicategory] (s : K ⟶ C) (h : Vertex (cocones s)) (q : Δ[1] ⟶ K) :
    Composite (SSet.const (X := T) (Named (q ≫ s))) (SSet.const (endLeg s h q))
      (SSet.const ((legs s h).app _ ((src K).app _ (Named q)))) := by
  have a := alongEdge s h (SSet.const (X := T) (Named q))
  rw [nameAct,← Category.assoc,← Category.assoc (SSet.const _) (src K),
    const_comp,const_comp,const_comp,const_comp] at a
  exact a

lemma startEq :
    (src Motivic.Span.{u}).app _ (Named (branch 1 (by decide))) =
      (src Motivic.Span.{u}).app _ (Named (branch 2 (by decide))) := by
  simpa only [Category.comp_id] using common (𝟙 Motivic.Span.{u})

abbrev leftBranch := branch.{u} 2 (by decide)
abbrev zeroBranch := branch.{u} 1 (by decide)

/-- Reassociate the specified triangles across the common span leg. -/
lemma outerLegs [C.Quasicategory] (i : J ⟶ K) (f : K ⟶ C)
    (c : Vertex (cocones (i ≫ f))) (d : Vertex (cocones f))
    (s : Motivic.Span ⟶ C) (h : Vertex (cocones s)) (α : J ⟶ Arr C)
    (hd : (tgt C).app _ (Named (leftBranch ≫ s)) = apex _ d)
    (p : Composite (legs _ c) (SSet.const (Named (leftBranch ≫ s))) (i ≫ legs _ d))
    (q : Composite (legs _ c) (SSet.const (Named (zeroBranch ≫ s))) α) :
    ∃ e : K ⟶ Arr C, e ≫ src C = f ∧ e ≫ tgt C = SSet.const (apex _ h) ∧
      Composite (legs _ d) (SSet.const (endLeg s h leftBranch)) e ∧
      Composite α (SSet.const (endLeg s h zeroBranch)) (i ≫ e) := by
  have L := MotFilteredCompactClosure.legEnds f d
  have R := endLegEnds (T := K) s h leftBranch
  obtain ⟨v,l,r⟩ := Comparison.compose (legs _ d) (SSet.const (endLeg s h leftBranch))
    (by rw [L.2,R.1,hd])
  let e := v ≫ edgeRestriction C 1
  have m : Composite (legs _ d) (SSet.const (endLeg s h leftBranch)) e := ⟨v,l,r,rfl⟩
  have k := m.pre i
  rw [comp_const] at k
  have a := assocR p (namedTriangle s h leftBranch) k
  have b := namedTriangle (T := J) s h zeroBranch
  rw [show (src _).app _ (Named zeroBranch.{u}) = (src _).app _ (Named leftBranch) from startEq] at b
  exact ⟨e,by unfold e; rw [(faceEnds v).1,l,L.1],by unfold e; rw [(faceEnds v).2.1,r,R.2],
    m,assocL q b a⟩

lemma coneWithLegs (f : J ⟶ C) (x : Vertex C) (a : J ⟶ Arr C)
    (s : a ≫ src C = f) (t : a ≫ tgt C = SSet.const x) :
    ∃ h : Vertex (cocones f), apex _ h = x ∧ legs _ h = a := by
  obtain ⟨e,he⟩ := swapSurj (fst J (𝟙_ SSet) ≫ a)
  have u : e ≫ src _ = SSet.const x ≫ fixedDiagram f := by
    apply uncurry_injective
    rw [src,← swapEnd,he,Category.assoc,s,fixedDiagram,Mot.name,uncurry_natural_left,
      uncurry_natural_left,uncurry_curry]
    rfl
  have v : e ≫ tgt _ = SSet.const x ≫ Mot.diagonal J C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,he,Category.assoc,t,Mot.diagonal,uncurry_natural_left,uncurry_curry,
      comp_const]; exact (comp_const (snd J (𝟙_ SSet)) x).symm
  let P := pack _ e u v
  let h : Vertex (cocones f) := P.app _ PUnit.unit
  refine ⟨h,constVertex x (A := 𝟙_ SSet) PUnit.unit,?_⟩
  apply (cancel_epi (ρ_ J).hom).mp
  change fst J (𝟙_ SSet) ≫ legs _ h = fst _ _ ≫ a
  rw [← swapBar,← he]
  apply congrArg Border.swap
  change SSet.const (X := 𝟙_ SSet) (e.app _ PUnit.unit) = e
  rw [← const_comp,show SSet.const (X := 𝟙_ SSet) (Y := 𝟙_ SSet) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma swapSide (w : J ⟶ Arr (Arr C)) (i : Fin 2) :
    atEnd i J ≫ Border.swap w = w ≫ act (evalAt _ 1 i) := by
  apply uncurry_injective
  rw [uncurry_natural_left,Border.swap,uncurry_curry,act,uncurry_natural_right,← end_uncurry]
  rfl

lemma legCylinder (α a b : J ⟶ Arr C) (x : Vertex C)
    (t : a ≫ tgt C = SSet.const x) (m : Composite α b a) :
    ∃ w : Δ[1] ⊗ J ⟶ Arr C, w ≫ src C = uncurry α ∧ w ≫ tgt C = SSet.const x ∧
      atEnd 0 J ≫ w = a ∧ atEnd 1 J ≫ w = b := by
  obtain ⟨v,v₂,v₀,v₁⟩ := m
  obtain ⟨w,l,r⟩ := Square.glue v (deg 1 a) (v₁.trans (degId 1 a 1 (.inl rfl)).symm)
  refine ⟨Border.swap w,?_,?_,?_,?_⟩
  · rw [src,swapEnd,← Square.bottom,l,v₂]
  · rw [tgt,swapEnd,← Square.top,r,MotMappingExistence.degOther 1 a 0 (.inr ⟨rfl,rfl⟩),
      uncurry_curry,atI,t,comp_const]
  · rw [swapSide,← Square.left,r,degId 1 a 2 (.inr rfl)]
  · rw [swapSide,← Square.right,l,v₀]

variable {B W : SSet.{u+1}} {i : J ⟶ K} {o : 𝟙_ SSet ⟶ B}
  {l : Δ[1] ⊗ J ⟶ B} {uK : K ⟶ W} {m : B ⟶ W}

lemma glueLegs (P : IsPushout (toUnit J) (atEnd 1 J) o l)
    (Q : IsPushout i (atEnd 0 J ≫ l) uK m)
    (D : W ⟶ C) (x : Vertex C) (e : K ⟶ Arr C) (r : Vertex (Arr C)) (α : J ⟶ Arr C)
    (es : e ≫ src C = uK ≫ D) (et : e ≫ tgt C = SSet.const x)
    (rs : SSet.const r ≫ src C = o ≫ m ≫ D)
    (rt : SSet.const (X := 𝟙_ SSet) r ≫ tgt C = SSet.const x)
    (la : l ≫ m ≫ D = uncurry α) (h : Composite α (SSet.const r) (i ≫ e)) :
    ∃ d, apex D d = x ∧ uK ≫ legs D d = e ∧ o ≫ m ≫ legs D d = SSet.const r := by
  obtain ⟨w,ws,wt,w₀,w₁⟩ := legCylinder α (i ≫ e) (SSet.const r) x
    (by rw [Category.assoc,et,comp_const]) h
  obtain ⟨g,go,gl⟩ := P.exists_desc (SSet.const r) w (by rw [comp_const,w₁])
  obtain ⟨a,ak,am⟩ := Q.exists_desc e g (by rw [Category.assoc,gl,w₀])
  have s : a ≫ src C = D := by
    apply Q.hom_ext
    · rw [← Category.assoc,ak,es]
    rw [← Category.assoc,am]
    apply P.hom_ext
    · rw [← Category.assoc,go,rs]
    · rw [← Category.assoc,gl,ws,la]
  have t : a ≫ tgt C = SSet.const x := by
    apply Q.hom_ext
    · rw [← Category.assoc,ak,et,comp_const]
    rw [← Category.assoc,am,comp_const]
    apply P.hom_ext
    · rw [← Category.assoc,go,rt,comp_const]
    · rw [← Category.assoc,gl,wt,comp_const]
  obtain ⟨d,hx,he⟩ := coneWithLegs D x a s t
  exact ⟨d,hx,by rw [he,ak],by rw [he,am,go]⟩

/-- A cocone at the exact specified vertex, retaining the two factorizations
used to produce its legs. -/
lemma expandCocone [C.Quasicategory] (P : IsPushout (toUnit J) (atEnd 1 J) o l)
    (Q : IsPushout i (atEnd 0 J ≫ l) uK m) (f : K ⟶ C)
    (c : Vertex (cocones (i ≫ f))) (d : Vertex (cocones f))
    (s : Motivic.Span ⟶ C) (h : Vertex (cocones s)) (α : J ⟶ Arr C)
    (hd : (tgt C).app _ (Named (leftBranch ≫ s)) = apex _ d)
    (p : Composite (legs _ c) (SSet.const (Named (leftBranch ≫ s))) (i ≫ legs _ d))
    (q : Composite (legs _ c) (SSet.const (Named (zeroBranch ≫ s))) α)
    (D : W ⟶ C) (k : uK ≫ D = f)
    (z : o ≫ m ≫ D = SSet.const ((tgt C).app _ (Named (zeroBranch ≫ s))))
    (b : l ≫ m ≫ D = uncurry α) :
    ∃ a, apex D a = apex _ h ∧
      o ≫ m ≫ legs D a = SSet.const (endLeg s h zeroBranch) ∧
      Composite (legs _ d) (SSet.const (endLeg s h leftBranch)) (uK ≫ legs D a) ∧
      Composite α (SSet.const (endLeg s h zeroBranch)) (i ≫ uK ≫ legs D a) := by
  obtain ⟨e,es,et,r,t⟩ := outerLegs i f c d s h α hd p q
  obtain ⟨a,x,y,w⟩ := glueLegs P Q D (apex _ h) e (endLeg s h zeroBranch) α
    (es.trans k.symm) et ((endLegEnds s h zeroBranch).1.trans z.symm)
    (endLegEnds s h zeroBranch).2 b t
  exact ⟨a,x,w,by rw [y]; exact r,by rw [y]; exact t⟩

/-- Reduction to comparison of colimits with both compatibility triangles supplied. -/
def Transfer : Prop :=
  ∀ {C J K B W : SSet.{u+1}} [C.Quasicategory]
    {i : J ⟶ K} {o : 𝟙_ SSet ⟶ B} {l : Δ[1] ⊗ J ⟶ B} {uK : K ⟶ W} {m : B ⟶ W},
    IsPushout (toUnit J) (atEnd 1 J) o l → IsPushout i (atEnd 0 J ≫ l) uK m →
    ∀ (f : K ⟶ C) (c : Vertex (cocones (i ≫ f))) (d : Vertex (cocones f))
      (s : Motivic.Span ⟶ C) (h : Vertex (cocones s)) (α : J ⟶ Arr C),
    IsColimit _ c → IsColimit _ d → IsColimit _ h →
    (src C).app _ (Named (leftBranch ≫ s)) = apex _ c →
    (tgt C).app _ (Named (leftBranch ≫ s)) = apex _ d →
    Composite (legs _ c) (SSet.const (Named (leftBranch ≫ s))) (i ≫ legs _ d) →
    Composite (legs _ c) (SSet.const (Named (zeroBranch ≫ s))) α →
    ∀ D : W ⟶ C, uK ≫ D = f →
    o ≫ m ≫ D = SSet.const ((tgt C).app _ (Named (zeroBranch ≫ s))) →
    l ≫ m ≫ D = uncurry α → ∃ a, IsColimit D a ∧ apex D a = apex _ h

lemma ofTransfer (tr : Transfer.{u}) : Expected.spanExpansion.{u} := by
  intro C J K _ _ _ _ i f c d a b v w hc hd ca db va vb w₂ w₀ w₁ z s h x _ hz sv sz hh hx α p q
  have sa : (src C).app _ (Named (leftBranch ≫ s)) = apex _ c :=
    (congrArg ((src C).app _) sv).trans (va.trans ca.symm)
  have sb : (tgt C).app _ (Named (leftBranch ≫ s)) = apex _ d :=
    (congrArg ((tgt C).app _) sv).trans (vb.trans db.symm)
  have t : Composite (legs _ c) (SSet.const (Named (leftBranch ≫ s))) (i ≫ legs _ d) :=
    ⟨w,w₂,w₀.trans (congrArg SSet.const sv.symm),w₁⟩
  have u := compareZero (i ≫ f) c s z hz sa sz α p q
  obtain ⟨B,W,o,l,uK,m,D,P,Q,k,r,b'⟩ := attach i f z α p q
  obtain ⟨e,he,ex⟩ := tr P Q f c d s h α hc hd hh sa sb t u D k
    (r.trans (congrArg SSet.const sz.symm)) b'
  exact ⟨B,W,o,l,uK,m,D,P,Q,k,r,b',e,he,ex.trans hx⟩


namespace Relative
open MotYoneda.Pointed.Classifier
open MotYoneda.Pointed.Classifier.Transport
variable {A : SSet.{u+1}} {y : Vertex C} {g : A ⟶ C}
  {c : Vertex (paths (SSet.const y) g)}

structure Factor (c : Vertex (paths (SSet.const y) g)) (x : T ⟶ A) (z : T ⟶ Arr C)
    (a : T ⟶ Arr A) (v : T ⟶ Tri C) : Prop where
  start : a ≫ src A = SSet.const (foot c)
  finish : a ≫ tgt A = x
  first : v ≫ edgeRestriction C 2 = SSet.const (bar c)
  last : v ≫ edgeRestriction C 0 = a ≫ act g
  diag : v ≫ edgeRestriction C 1 = z

variable {x : T ⟶ A} {z : T ⟶ Arr C} {a b : T ⟶ Arr A} {v w : T ⟶ Tri C}

lemma Factor.pre (h : Factor c x z a v) (i : U ⟶ T) :
    Factor c (i ≫ x) (i ≫ z) (i ≫ a) (i ≫ v) :=
  ⟨by rw [Category.assoc,h.start,comp_const],by rw [Category.assoc,h.finish],
    by rw [Category.assoc,h.first,comp_const],by rw [Category.assoc,h.last,Category.assoc],
    by rw [Category.assoc,h.diag]⟩

/-- The entire space of factorizations is relatively contractible over
a varying cone. The diagonal stays fixed throughout the deformation. -/
lemma joinFactors [A.Quasicategory] [C.Quasicategory] (hc : Initial c)
    (S : T.Subcomplex) (ha : Factor c x z a v) (hb : Factor c x z b w)
    (e : S.ι ≫ a = S.ι ≫ b) (f : S.ι ≫ v = S.ι ≫ w) :
    ∃ (d : Δ[1] ⊗ T ⟶ Arr A) (m : Δ[1] ⊗ T ⟶ Tri C),
      Factor c (snd _ _ ≫ x) (snd _ _ ≫ z) d m ∧
      atEnd 0 T ≫ d = a ∧ atEnd 1 T ≫ d = b ∧ atEnd 0 T ≫ m = v ∧ atEnd 1 T ≫ m = w ∧
      (Δ[1] ◁ S.ι) ≫ d = snd _ _ ≫ S.ι ≫ a ∧
      (Δ[1] ◁ S.ι) ≫ m = snd _ _ ≫ S.ι ≫ v := by
  let L := (∂Δ[1]).unionProd S
  obtain ⟨d,d₁,d₂⟩ := Source.paste S a b e
  obtain ⟨m,m₁,m₂⟩ := Source.paste S v w f
  let i := Subcomplex.unionProd.ι₁ ∂Δ[1] S
  let j (k : Fin 2) := MotKan.ins T k ≫ (β_ _ _).hom ≫ Subcomplex.unionProd.ι₂ ∂Δ[1] S
  have d₀ : j 0 ≫ d = a := by unfold j; rw [Category.assoc,Category.assoc,d₂]; rfl
  have d₃ : j 1 ≫ d = b := by unfold j; rw [Category.assoc,Category.assoc,d₂]; rfl
  have m₀ : j 0 ≫ m = v := by unfold j; rw [Category.assoc,Category.assoc,m₂]; rfl
  have m₃ : j 1 ≫ m = w := by unfold j; rw [Category.assoc,Category.assoc,m₂]; rfl
  have aux (k : Fin 2) : Factor c (j k ≫ L.ι ≫ snd _ _ ≫ x) (j k ≫ L.ι ≫ snd _ _ ≫ z)
      (j k ≫ d) (j k ≫ m) := by
    fin_cases k
    · erw [d₀,m₀]; exact ha
    · erw [d₃,m₃]; exact hb
  have h₁ : Factor c (i ≫ L.ι ≫ snd _ _ ≫ x) (i ≫ L.ι ≫ snd _ _ ≫ z) (i ≫ d) (i ≫ m) := by
    unfold i; rw [d₁,m₁]; exact ha.pre (snd _ _ ≫ S.ι)
  have h : Factor c (L.ι ≫ snd _ _ ≫ x) (L.ι ≫ snd _ _ ≫ z) d m := by
    constructor <;> apply Source.pastedExt S
    · rw [comp_const,← Category.assoc]; exact h₁.start
    · intro k; rw [comp_const,← Category.assoc]; exact (aux k).start
    · exact h₁.finish
    · intro k; exact (aux k).finish
    · rw [comp_const,← Category.assoc]; exact h₁.first
    · intro k; rw [comp_const,← Category.assoc]; exact (aux k).first
    · exact h₁.last
    · intro k; exact (aux k).last
    · exact h₁.diag
    · intro k; exact (aux k).diag
  have zs : z ≫ src _ = SSet.const y := by
    rw [← ha.diag,(faceEnds v).1,ha.first,(barEnds c _).1,comp_const]
  have zt : z ≫ tgt _ = x ≫ g := by
    rw [← ha.diag,(faceEnds v).2.1,ha.last,tgt,ev,ha.finish]
  obtain ⟨r,t,rd,tm,s,k,l,n,o⟩ := factorFamily L.ι y g _ rfl c hc (snd _ _ ≫ x)
    (snd _ _ ≫ z) (by rw [Category.assoc,zs,comp_const]) (by rw [Category.assoc,zt,Category.assoc])
    d h.start h.finish m h.first h.last h.diag
  exact ⟨r,t,⟨s,k,l,n,o⟩,(congrArg (j 0 ≫ ·) rd).trans d₀,(congrArg (j 1 ≫ ·) rd).trans d₃,
    (congrArg (j 0 ≫ ·) tm).trans m₀,(congrArg (j 1 ≫ ·) tm).trans m₃,
    (congrArg (i ≫ ·) rd).trans d₁,(congrArg (i ≫ ·) tm).trans m₁⟩

/-- A relative outer horn over the universal edge. The missing face
comes from A, and the family of terminal vertices may vary. -/
lemma liftOuter [A.Quasicategory] [C.Quasicategory] (hc : Initial c) (S : T.Subcomplex)
    (p q : T ⟶ Arr A) (pq : p ≫ tgt _ = q ≫ src _) (qt : q ≫ tgt _ = x)
    (d : (S : SSet) ⟶ Tri A) (u : (S : SSet) ⟶ Tet C) (r t : T ⟶ Tri C)
    (h : Factor c x z b w)
    (l : d ≫ edgeRestriction A 2 = S.ι ≫ p)
    (m : d ≫ edgeRestriction A 0 = S.ι ≫ q)
    (k : d ≫ edgeRestriction A 1 = S.ι ≫ b)
    (u₀ : u ≫ side C 0 = d ≫ post g) (u₁ : u ≫ side C 1 = S.ι ≫ r)
    (u₂ : u ≫ side C 2 = S.ι ≫ w) (u₃ : u ≫ side C 3 = S.ι ≫ t)
    (r₀ : r ≫ edgeRestriction C 0 = q ≫ act g)
    (t₀ : t ≫ edgeRestriction C 0 = p ≫ act g)
    (r₂ : r ≫ edgeRestriction C 2 = t ≫ edgeRestriction C 1)
    (r₁ : r ≫ edgeRestriction C 1 = z)
    (t₂ : t ≫ edgeRestriction C 2 = SSet.const (bar c))
    (ps : p ≫ src _ = SSet.const (foot c)) :
    ∃ (V : T ⟶ Tet C) (D : T ⟶ Tri A), S.ι ≫ V = u ∧ S.ι ≫ D = d ∧
      V ≫ side C 0 = D ≫ post g ∧ V ≫ side C 1 = r ∧
      V ≫ side C 2 = w ∧ V ≫ side C 3 = t ∧
      D ≫ edgeRestriction A 0 = q ∧ D ≫ edgeRestriction A 1 = b ∧
      D ≫ edgeRestriction A 2 = p := by
  obtain ⟨D,D₂,D₀,iD⟩ := liftSpine S.ι p q d pq l m
  obtain ⟨V,V₀,V₁,V₃,iV⟩ := liftMiddle S.ι u (D ≫ post g) r t
    (by rw [postFace,D₀,r₀]) (by rw [postFace,D₂,t₀]) r₂
    (by rw [← Category.assoc,iD,u₀]) u₁ u₃
  have hv : Factor c x z (D ≫ edgeRestriction A 1) (V ≫ side C 2) := by
    have e : (V ≫ side C 2) ≫ edgeRestriction C 2 =
        (V ≫ side C 3) ≫ edgeRestriction C 2 := overlapSide V 2 3 (by decide)
    have f : (V ≫ side C 0) ≫ edgeRestriction C 1 =
        (V ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide V 0 2 (by decide)
    have a : (V ≫ side C 1) ≫ edgeRestriction C 1 =
        (V ≫ side C 2) ≫ edgeRestriction C 1 := overlapSide V 1 2 (by decide)
    exact ⟨by rw [(faceEnds D).1,D₂,ps],by rw [(faceEnds D).2.1,D₀,qt],
      by rw [e,V₃,t₂],by rw [← f,V₀,postFace],by rw [← a,V₁,r₁]⟩
  obtain ⟨B,M,H,B₀,B₁,M₀,M₁,iB,iM⟩ := joinFactors hc S h hv
    (by rw [← Category.assoc,iD,k]) (by rw [← Category.assoc,iV,u₂])
  obtain ⟨N,iN,N₀,N₁,N₂,Nt⟩ := moveMiddle S.ι D B
    (by rw [hv.start,comp_const]; exact H.start)
    (by rw [hv.finish]; exact H.finish) B₁
    (by rw [iB,← k,← iD,Category.assoc])
  have fixed (i : Fin 3) (e : N ≫ edgeRestriction A i = snd _ _ ≫ D ≫ edgeRestriction A i) :
      (N ≫ post g) ≫ edgeRestriction C i = snd _ _ ≫ (V ≫ side C 0) ≫ edgeRestriction C i := by
    rw [V₀,postFace,postFace,e]; simp only [Category.assoc]
  obtain ⟨R,iR,R₀,R₁,R₂,R₃⟩ := correct S.ι V (N ≫ post g) M
    (by rw [← Category.assoc,Nt,V₀]) M₁
    (by rw [← Category.assoc,iN,V₀]; simp only [Category.assoc])
    (by rw [iM,← u₂,← iV,Category.assoc]) (fixed 0 N₀) (fixed 2 N₂)
    (by rw [hv.diag,H.diag]) (by rw [hv.first,H.first,comp_const])
    (by rw [postFace,N₁,H.last])
  refine ⟨R,atEnd 0 T ≫ N,iR.trans iV,?_,?_,R₁.trans V₁,R₂.trans M₀,R₃.trans V₃,?_,?_,?_⟩
  · exact (congrArg (atEnd 0 (S : SSet) ≫ ·) iN).trans iD
  · rw [R₀,Category.assoc]
  · rw [Category.assoc,N₀]; exact D₀
  · rw [Category.assoc,N₁,B₀]
  · rw [Category.assoc,N₂]; exact D₂
end Relative

namespace Reduce
open MotYoneda.Pointed.Classifier.Transport
open Square

lemma lastRaw {A : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory]
    (p : C ⟶ A) [InnerFibration p] (y : A _⦋3⦌) (a b c : C _⦋2⦌)
    (ab : C.δ 0 a = C.δ 0 b) (ac : C.δ 1 a = C.δ 0 c) (bc : C.δ 1 b = C.δ 1 c)
    (h : Good (C.δ 0 a))
    (pa : p.app _ a = A.δ 0 y) (pb : p.app _ b = A.δ 1 y) (pc : p.app _ c = A.δ 2 y) :
    ∃ z : C _⦋3⦌, C.δ 0 z = a ∧ C.δ 1 z = b ∧ C.δ 2 z = c ∧ p.app _ z = y := by
  have := quasiOp C
  have := quasiOp A
  have := innerOp p
  obtain ⟨z,l,m,r,e⟩ := MotFilteredLimits.Boundary.lift30 (opFunctor.map p) (opObjEquiv.symm y)
    (opObjEquiv.symm c) (opObjEquiv.symm b) (opObjEquiv.symm a)
    (by rw [op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg _ bc.symm)
    (by rw [op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg _ ac.symm)
    (by rw [op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg _ ab.symm)
    (by rw [op_δ,Equiv.apply_symm_apply]; exact op_good h)
    (by rw [opFunctor_map,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg _ pc)
    (by rw [opFunctor_map,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg _ pb)
    (by rw [opFunctor_map,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg _ pa)
  refine ⟨opObjEquiv z,?_,?_,?_,congrArg opObjEquiv e⟩
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv r
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv m
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv l

lemma liftLast [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (r : T ⟶ Arr C) (b c : T ⟶ Tri C)
    (ab : deg 1 r ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (ac : r = c ≫ edgeRestriction C 0)
    (bc : b ≫ edgeRestriction C 1 = c ≫ edgeRestriction C 1)
    (u : v ≫ side C 0 = j ≫ deg 1 r) (m : v ≫ side C 1 = j ≫ b)
    (n : v ≫ side C 2 = j ≫ c) :
    ∃ z : T ⟶ Tet C, z ≫ side C 0 = deg 1 r ∧ z ≫ side C 1 = b ∧
      z ≫ side C 2 = c ∧ j ≫ z = v := by
  obtain ⟨z,l,h,s,t⟩ := lastRaw ((pre j).app C) ((Pointwise.flip U C 3).symm v)
    ((Pointwise.flip T C 2).symm (deg 1 r)) ((Pointwise.flip T C 2).symm b)
    ((Pointwise.flip T C 2).symm c) (by rw [face_flip,face_flip,ab])
    (by rw [face_flip,face_flip,degId 1 r 1 (.inl rfl),ac]) (by rw [face_flip,face_flip,bc])
    (by erw [flipDeg,δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide)]; exact goodConstant _ _)
    (by rw [pre_flip,sideFlip,u]) (by rw [pre_flip,sideFlip,m]) (by rw [pre_flip,sideFlip,n])
  refine ⟨Pointwise.flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,h]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,s]
  · rw [← flip_pre,t,Equiv.apply_symm_apply]

/-- A triangle witnesses the composite of two arrows with a chosen diagonal. -/
structure Face (p q r : T ⟶ Arr C) (v : T ⟶ Tri C) : Prop where
  first : v ≫ edgeRestriction C 2 = p
  last : v ≫ edgeRestriction C 0 = q
  diag : v ≫ edgeRestriction C 1 = r

structure Box (p q r : T ⟶ Arr C) (s : T ⟶ Arr (Arr C)) : Prop where
  bottom : s ≫ src _ = p
  right : s ≫ act (tgt C) = q
  left : s ≫ act (src C) = r
  top : s ≫ tgt _ = still (q ≫ tgt C)

structure Link (q : T ⟶ Arr C) (s : T ⟶ Arr (Arr C)) (v : T ⟶ Tri C)
    (z : T ⟶ Tet C) : Prop where
  zero : z ≫ side C 0 = deg 1 q
  one : z ≫ side C 1 = tri s 1
  two : z ≫ side C 2 = tri s 0
  three : z ≫ side C 3 = v

variable {p q r : T ⟶ Arr C} {s : T ⟶ Arr (Arr C)} {v : T ⟶ Tri C} {z : T ⟶ Tet C}

lemma degPre (i : U ⟶ T) (e : T ⟶ Arr C) :
    deg 1 (i ≫ e) = i ≫ deg 1 e := by
  apply uncurry_injective
  rw [deg,uncurry_curry,uncurry_natural_left,uncurry_natural_left,deg,uncurry_curry]
  rfl

lemma Link.pre (h : Link q s v z) (i : U ⟶ T) :
    Link (i ≫ q) (i ≫ s) (i ≫ v) (i ≫ z) :=
  ⟨by rw [Category.assoc,h.zero,degPre],by rw [Category.assoc,h.one,triPre],
    by rw [Category.assoc,h.two,triPre],by rw [Category.assoc,h.three]⟩

lemma Link.face (h : Link q s v z) (k : Box p q r s) : Face p q r v := by
  have e : (z ≫ side C 2) ≫ edgeRestriction C 2 =
      (z ≫ side C 3) ≫ edgeRestriction C 2 := overlapSide z 2 3 (by decide)
  have f : (z ≫ side C 0) ≫ edgeRestriction C 2 =
      (z ≫ side C 3) ≫ edgeRestriction C 0 := overlapSide z 0 3 (by decide)
  have g : (z ≫ side C 1) ≫ edgeRestriction C 2 =
      (z ≫ side C 3) ≫ edgeRestriction C 1 := overlapSide z 1 3 (by decide)
  rw [← h.three]
  exact ⟨by rw [← e,h.two,bottom,k.bottom],by rw [← f,h.zero,degId 1 q 2 (.inr rfl)],
    by rw [← g,h.one,left,k.left]⟩

lemma fromBox [C.Quasicategory] (j : U ⟶ T) [Mono j] (h : Box p q r s)
    (d : U ⟶ Tri C) (u : U ⟶ Tet C) (k : Link (j ≫ q) (j ≫ s) d u) :
    ∃ (v : T ⟶ Tri C) (z : T ⟶ Tet C), j ≫ v = d ∧ j ≫ z = u ∧
      Link q s v z ∧ Face p q r v := by
  obtain ⟨Z,l,m,n,iZ⟩ := liftLast j u q (tri s 1) (tri s 0)
    (by rw [top,h.top,MotMappingExistence.degOther 1 q 0 (.inr ⟨rfl,rfl⟩)]; rfl)
    (by rw [right,h.right]) (seam s).symm (by rw [k.zero,degPre])
    (by rw [k.one,triPre]) (by rw [k.two,triPre])
  have H : Link q s (Z ≫ side C 3) Z := ⟨l,m,n,rfl⟩
  exact ⟨_,Z,by rw [← Category.assoc,iZ,k.three],iZ,H,H.face h⟩

lemma fromFace [C.Quasicategory] (j : U ⟶ T) [Mono j] (h : Face p q r v)
    (d : U ⟶ Arr (Arr C)) (u : U ⟶ Tet C) (k : Link (j ≫ q) d (j ≫ v) u)
    (b : Box (j ≫ p) (j ≫ q) (j ≫ r) d) :
    ∃ (s : T ⟶ Arr (Arr C)) (z : T ⟶ Tet C), j ≫ s = d ∧ j ≫ z = u ∧
      Link q s v z ∧ Box p q r s := by
  have rt : r ≫ tgt C = q ≫ tgt C := by rw [← h.diag,← h.last,(faceEnds v).2.1]
  obtain ⟨a,a₂,a₀,ia⟩ := liftSpine j r (deg 1 q ≫ edgeRestriction C 0) (tri d 1)
    (by rw [MotMappingExistence.degOther 1 q 0 (.inr ⟨rfl,rfl⟩),src,← end_uncurry _ 0,
          uncurry_curry,rt]; rfl)
    (by rw [left,b.left])
    (by rw [top,b.top,← Category.assoc,← degPre,
          MotMappingExistence.degOther 1 _ 0 (.inr ⟨rfl,rfl⟩)]; rfl)
  obtain ⟨Z,l,m,n,iZ⟩ := liftMiddle j u (deg 1 q) a v a₀.symm
    (by rw [degId 1 q 2 (.inr rfl),h.last]) (a₂.trans h.diag.symm)
    (by rw [k.zero,degPre]) (by rw [k.one,ia]) k.three
  have e : (Z ≫ side C 2) ≫ edgeRestriction C 1 = a ≫ edgeRestriction C 1 := by
    rw [← m]; exact (overlapSide Z 1 2 (by decide)).symm
  obtain ⟨S,g,f⟩ := Square.glue (Z ≫ side C 2) a e
  have r₂ : (Z ≫ side C 2) ≫ edgeRestriction C 2 =
      (Z ≫ side C 3) ≫ edgeRestriction C 2 := overlapSide Z 2 3 (by decide)
  have r₀ : (Z ≫ side C 0) ≫ edgeRestriction C 1 =
      (Z ≫ side C 2) ≫ edgeRestriction C 0 := overlapSide Z 0 2 (by decide)
  refine ⟨S,Z,?_,iZ,⟨l,m.trans f.symm,g.symm,n⟩,?_,?_,?_,?_⟩
  · apply Square.ext
    · rw [triPre,g,← Category.assoc,iZ,k.two]
    · rw [triPre,f,ia]
  · rw [← bottom,g,r₂,n,h.first]
  · rw [← right,g,← r₀,l,degId 1 q 1 (.inl rfl)]
  · rw [← left,f,a₂]
  · rw [← top,f,a₀,MotMappingExistence.degOther 1 q 0 (.inr ⟨rfl,rfl⟩)]; rfl
end Reduce

namespace Bridge
open MotYoneda.Pointed.Classifier.Stage

/-- Families of compatible data admitting gluing over the boundary of
a cylinder. No representability assumption is required. -/
structure System where
  obj : SSet.{u+1} → Type (u+1)
  res : ∀ {U T}, (U ⟶ T) → obj T → obj U
  comp : ∀ {U T V} (i : U ⟶ T) (j : T ⟶ V) (a : obj V),
    res i (res j a) = res (i ≫ j) a
  glue : ∀ {T : SSet.{u+1}} (L : T.Subcomplex) (a : obj (I ⊗ (L : SSet))) (x y : obj T),
    res (atEnd 0 _) a = res L.ι x → res (atEnd 1 _) a = res L.ι y →
    ∃ b : obj (S L : SSet), res (sub L) b = a ∧ res (endAt L 0) b = x ∧ res (endAt L 1) b = y

variable {A : SSet.{u+1}} {R : System.{u}}
structure Projection (R : System.{u}) (A : SSet.{u+1}) where
  map : ∀ {T}, R.obj T → (T ⟶ A)
  natural : ∀ {U T} (i : U ⟶ T) (a : R.obj T), map (R.res i a) = i ≫ map a
  extend : ∀ {T : SSet.{u+1}} (L : T.Subcomplex) (a : R.obj L) (f : T ⟶ A),
    map a = L.ι ≫ f → ∃ b : R.obj T, R.res L.ι b = a ∧ map b = f

abbrev point := (𝟙_ SSet.{u+1})
def value (p : Projection R A) (x : R.obj point) : Vertex A := (p.map x).app (Opposite.op ⦋0⦌) PUnit.unit

lemma pointMap (p : Projection R A) (x : R.obj point) (T : SSet.{u+1}) :
    p.map (R.res (toUnit T) x) = SSet.const (value p x) := by
  rw [p.natural,value,← const_comp]
  congr 1

lemma surjective (p : Projection R A) (empty : R.obj (⊥ : point.Subcomplex)) (x : Vertex A) :
    ∃ a, value p a = x := by
  obtain ⟨a,_,h⟩ := p.extend ⊥ empty (SSet.const x) (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨a,by rw [value,h,constVertex]⟩

def Path (x y : R.obj point) (a : R.obj (I ⊗ T)) : Prop :=
  R.res (atEnd 0 _) a = R.res (toUnit T) x ∧ R.res (atEnd 1 _) a = R.res (toUnit T) y

lemma liftPath (p : Projection R A) (L : T.Subcomplex) (x y : R.obj point)
    (a : R.obj (I ⊗ (L : SSet))) (h : Path x y a) (b : T ⟶ Arr A)
    (s : b ≫ src _ = SSet.const (value p x)) (t : b ≫ tgt _ = SSet.const (value p y))
    (e : p.map a = (I ◁ L.ι) ≫ uncurry b) :
    ∃ d : R.obj (I ⊗ T), Path x y d ∧ R.res (I ◁ L.ι) d = a ∧ p.map d = uncurry b := by
  obtain ⟨k,w,l,r⟩ := R.glue L a (R.res (toUnit T) x) (R.res (toUnit T) y)
    (by rw [h.1,R.comp,SemiCartesianMonoidalCategory.toUnit_unique (L.ι ≫ toUnit T) (toUnit _)])
    (by rw [h.2,R.comp,SemiCartesianMonoidalCategory.toUnit_unique (L.ι ≫ toUnit T) (toUnit _)])
  have eq : p.map k = (MotYoneda.Pointed.Classifier.Stage.S L).ι ≫ uncurry b := by
    apply test
    · rw [← p.natural,w,e,← Category.assoc,subι]
    · rw [← p.natural,l,pointMap,← Category.assoc,endι,end_uncurry]; exact s.symm
    · rw [← p.natural,r,pointMap,← Category.assoc,endι,end_uncurry]; exact t.symm
  obtain ⟨d,q,f⟩ := p.extend (MotYoneda.Pointed.Classifier.Stage.S L) k _ eq
  exact ⟨d,⟨by rw [← endι L 0,← R.comp,q,l],by rw [← endι L 1,← R.comp,q,r]⟩,
    by rw [← subι,← R.comp,q,w],f⟩

def EmptyUnique (R : System.{u}) : Prop :=
  ∀ (T : SSet.{u+1}), Subsingleton (R.obj (⊥ : T.Subcomplex))

lemma anyPath (p : Projection R A) (empty : EmptyUnique R) (x y : R.obj point)
    (b : T ⟶ Arr A) (s : b ≫ src _ = SSet.const (value p x))
    (t : b ≫ tgt _ = SSet.const (value p y)) :
    ∃ d : R.obj (I ⊗ T), Path x y d ∧ p.map d = uncurry b := by
  let L : T.Subcomplex := ⊥
  have := empty T
  obtain ⟨d,h,_,e⟩ := liftPath p L x y (R.res (toUnit _) x)
    ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩ b s t
    (curry_injective (Subcomplex.isInitialBot.hom_ext _ _))
  exact ⟨d,h,e⟩

lemma pathEnds (p : Projection R A) {x y : R.obj point} {a : R.obj (I ⊗ T)}
    (h : Path x y a) :
    curry (p.map a) ≫ src _ = SSet.const (value p x) ∧
    curry (p.map a) ≫ tgt _ = SSet.const (value p y) :=
  ⟨by rw [src,← end_uncurry,uncurry_curry,← p.natural,h.1,pointMap],
    by rw [tgt,← end_uncurry,uncurry_curry,← p.natural,h.2,pointMap]⟩

/-- Pass initiality across two projections with relative extension.
Only the gluing of paths with prescribed ends and boundary is used. -/
lemma transfer (p : Projection R A) (q : Projection R C) (empty : EmptyUnique R)
    (x : R.obj point) (h : Initial (value p x)) : Initial (value q x) := by
  intro y n a
  obtain ⟨z,rfl⟩ := surjective q (R.res (toUnit _) x) y
  obtain ⟨d,hd,e⟩ := anyPath q empty x z (a ≫ forgetEndpoints _ _) (mem a).1 (mem a).2
  obtain ⟨s,t⟩ := pathEnds p hd
  obtain ⟨b,l,r,k⟩ := extendFixed (h (value p z)) _ s t
  obtain ⟨w,hw,iw,_⟩ := liftPath p ∂Δ[n] x z d hd b l r
    (by rw [← uncurry_natural_left,k,uncurry_curry])
  obtain ⟨s',t'⟩ := pathEnds q hw
  refine ⟨restrictTo _ s' t',mapExt ?_⟩
  change ∂Δ[n].ι ≫ curry (q.map w) = a ≫ forgetEndpoints _ _
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,← q.natural,iw,e]
end Bridge

namespace Assembly
variable {T U C J K : SSet.{u+1}}
open Reduce MotYoneda.Pointed.Classifier.Transport
variable {X Y : SSet.{u+1}}

structure Setup (C X Y : SSet.{u+1}) where
  F : C ⟶ X
  G : C ⟶ Y
  R : X ⟶ Y
  eq : F ≫ R = G
  f : Vertex X
  y : Vertex Y
  fy : R.app _ f = y
  c : Vertex (paths (SSet.const y) G)
  d : Vertex (paths (SSet.const f) F)
  p : Vertex (Arr C)
  q : Vertex (Arr C)
  z : Vertex C
  ps : (src C).app _ p = foot c
  pt : (tgt C).app _ p = foot d
  qs : (src C).app _ q = foot c
  qt : (tgt C).app _ q = z
  α : Vertex (Arr Y)
  t : Vertex (Tri Y)
  u : Vertex (Tri Y)
  tFace : ∀ {T : SSet.{u+1}}, Face (SSet.const (X := T) (bar c))
    (SSet.const p ≫ act G) (SSet.const (bar d) ≫ act R) (SSet.const t)
  uFace : ∀ {T : SSet.{u+1}}, Face (SSet.const (X := T) (bar c))
    (SSet.const q ≫ act G) (SSet.const α) (SSet.const u)

variable (L : Setup C X Y)

structure SpanData (L : Setup C X Y) (T : SSet.{u+1}) where
  x : T ⟶ C
  a : T ⟶ Arr C
  b : T ⟶ Arr C
  z : T ⟶ Arr C
  P : T ⟶ Arr (Arr C)
  Q : T ⟶ Arr (Arr C)
  a₀ : a ≫ src C = SSet.const (foot L.c)
  a₁ : a ≫ tgt C = x
  b₀ : b ≫ src C = SSet.const (foot L.d)
  b₁ : b ≫ tgt C = x
  z₀ : z ≫ src C = SSet.const L.z
  z₁ : z ≫ tgt C = x
  left : Box (SSet.const L.p) b a P
  right : Box (SSet.const L.q) z a Q

structure Expanded (L : Setup C X Y) (T : SSet.{u+1}) where
  x : T ⟶ C
  z : T ⟶ Arr C
  e : T ⟶ Arr X
  H : T ⟶ Arr (Arr Y)
  z₀ : z ≫ src C = SSet.const L.z
  z₁ : z ≫ tgt C = x
  e₀ : e ≫ src X = SSet.const L.f
  e₁ : e ≫ tgt X = x ≫ L.F
  box : Box (SSet.const L.α) (z ≫ act L.G) (e ≫ act L.R) H

variable {L}
lemma boxPre {p q r : T ⟶ Arr C} {w : T ⟶ Arr (Arr C)}
    (h : Box p q r w) (j : U ⟶ T) : Box (j ≫ p) (j ≫ q) (j ≫ r) (j ≫ w) := by
  refine ⟨by rw [Category.assoc,h.bottom],by rw [Category.assoc,h.right],
    by rw [Category.assoc,h.left],?_⟩
  rw [Category.assoc,h.top,Border.still,Border.still,← curry_natural_left,Category.assoc]
  rfl

lemma facePre {p q r : T ⟶ Arr C} {w : T ⟶ Tri C}
    (h : Face p q r w) (j : U ⟶ T) : Face (j ≫ p) (j ≫ q) (j ≫ r) (j ≫ w) :=
  ⟨by rw [Category.assoc,h.first],by rw [Category.assoc,h.last],by rw [Category.assoc,h.diag]⟩

def SpanData.pre (j : U ⟶ T) (s : SpanData L T) : SpanData L U :=
  ⟨j ≫ s.x,j ≫ s.a,j ≫ s.b,j ≫ s.z,j ≫ s.P,j ≫ s.Q,
    by rw [Category.assoc,s.a₀,comp_const],by rw [Category.assoc,s.a₁],
    by rw [Category.assoc,s.b₀,comp_const],by rw [Category.assoc,s.b₁],
    by rw [Category.assoc,s.z₀,comp_const],by rw [Category.assoc,s.z₁],
    by simpa only [comp_const] using boxPre s.left j,
    by simpa only [comp_const] using boxPre s.right j⟩

def Expanded.pre (j : U ⟶ T) (e : Expanded L T) : Expanded L U :=
  ⟨j ≫ e.x,j ≫ e.z,j ≫ e.e,j ≫ e.H,
    by rw [Category.assoc,e.z₀,comp_const],by rw [Category.assoc,e.z₁],
    by rw [Category.assoc,e.e₀,comp_const],by rw [Category.assoc,e.e₁,Category.assoc],
    by simpa only [comp_const,Category.assoc] using boxPre e.box j⟩

structure Joint (L : Setup C X Y) (T : SSet.{u+1}) where
  s : SpanData L T
  e : Expanded L T
  P : T ⟶ Tet C
  Q : T ⟶ Tet C
  H : T ⟶ Tet Y
  D : T ⟶ Tri X
  M : T ⟶ Tet Y
  N : T ⟶ Tet Y
  x : s.x = e.x
  z : s.z = e.z
  lp : Link s.b s.P (P ≫ side C 3) P
  lq : Link s.z s.Q (Q ≫ side C 3) Q
  lh : Link (e.z ≫ act L.G) e.H (H ≫ side Y 3) H
  fd : Face (SSet.const (bar L.d)) (s.b ≫ act L.F) e.e D
  m₀ : M ≫ side Y 0 = (P ≫ side C 3) ≫ post L.G
  m₁ : M ≫ side Y 1 = D ≫ post L.R
  m₃ : M ≫ side Y 3 = SSet.const L.t
  n₀ : N ≫ side Y 0 = (Q ≫ side C 3) ≫ post L.G
  n₁ : N ≫ side Y 1 = H ≫ side Y 3
  n₂ : N ≫ side Y 2 = M ≫ side Y 2
  n₃ : N ≫ side Y 3 = SSet.const L.u

def Joint.pre (j : U ⟶ T) (a : Joint L T) : Joint L U :=
  ⟨a.s.pre j,a.e.pre j,j ≫ a.P,j ≫ a.Q,j ≫ a.H,j ≫ a.D,j ≫ a.M,j ≫ a.N,
    congrArg (j ≫ ·) a.x,congrArg (j ≫ ·) a.z,a.lp.pre j,a.lq.pre j,a.lh.pre j,
    by have f := facePre a.fd j; rw [comp_const] at f; exact f,
    by rw [Category.assoc,a.m₀]; rfl,by rw [Category.assoc,a.m₁]; rfl,
    by rw [Category.assoc,a.m₃,comp_const],by rw [Category.assoc,a.n₀]; rfl,
    by rw [Category.assoc,a.n₁]; rfl,by rw [Category.assoc,a.n₂]; rfl,
    by rw [Category.assoc,a.n₃,comp_const]⟩

open Border

@[ext] lemma spanExt {a b : SpanData L T} (x : a.x = b.x) (y : a.a = b.a)
    (k : a.b = b.b) (l : a.z = b.z) (p : a.P = b.P) (q : a.Q = b.Q) : a = b := by
  cases a; cases b; congr
@[ext] lemma expandedExt {a b : Expanded L T} (x : a.x = b.x) (y : a.z = b.z)
    (k : a.e = b.e) (h : a.H = b.H) : a = b := by cases a; cases b; congr
@[ext] lemma jointExt {a b : Joint L T} (s : a.s = b.s) (e : a.e = b.e)
    (p : a.P = b.P) (q : a.Q = b.Q) (h : a.H = b.H) (d : a.D = b.D)
    (m : a.M = b.M) (n : a.N = b.N) : a = b := by cases a; cases b; congr

lemma overlaps (V : T ⟶ Tet C) :
    (V ≫ side C 0) ≫ edgeRestriction C 0 = (V ≫ side C 1) ≫ edgeRestriction C 0 ∧
    (V ≫ side C 0) ≫ edgeRestriction C 1 = (V ≫ side C 2) ≫ edgeRestriction C 0 ∧
    (V ≫ side C 1) ≫ edgeRestriction C 1 = (V ≫ side C 2) ≫ edgeRestriction C 1 ∧
    (V ≫ side C 1) ≫ edgeRestriction C 2 = (V ≫ side C 3) ≫ edgeRestriction C 1 ∧
    (V ≫ side C 2) ≫ edgeRestriction C 2 = (V ≫ side C 3) ≫ edgeRestriction C 2 :=
  ⟨overlapSide V 0 1 (by decide),overlapSide V 0 2 (by decide),
    overlapSide V 1 2 (by decide),overlapSide V 1 3 (by decide),overlapSide V 2 3 (by decide)⟩

lemma forward [C.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (j : U ⟶ T) [Mono j] (u : Joint L U) (s : SpanData L T) (hs : s.pre j = u.s) :
    ∃ a : Joint L T, a.pre j = u ∧ a.s = s := by
  have sb : j ≫ s.b = u.s.b := congrArg SpanData.b hs
  have sz : j ≫ s.z = u.s.z := congrArg SpanData.z hs
  have sp : j ≫ s.P = u.s.P := congrArg SpanData.P hs
  have sq : j ≫ s.Q = u.s.Q := congrArg SpanData.Q hs
  obtain ⟨p,P,_,iP,Lp,hp⟩ := fromBox j s.left _ u.P (by rw [sb,sp]; exact u.lp)
  obtain ⟨q,Q,_,iQ,Lq,hq⟩ := fromBox j s.right _ u.Q (by rw [sz,sq]; exact u.lq)
  obtain ⟨D,d₂,d₀,iD⟩ := liftSpine j (SSet.const (bar L.d)) (s.b ≫ act L.F) u.D
    (by rw [(barEnds L.d _).2,src,ev,s.b₀])
    (by rw [comp_const,u.fd.first]) (by rw [← Category.assoc,sb,u.fd.last])
  obtain ⟨M,m₀,m₁,m₃,iM⟩ := liftMiddle j u.M (p ≫ post L.G) (D ≫ post L.R)
    (SSet.const L.t)
    (by rw [postFace,postFace,hp.last,d₀,actComp,L.eq])
    (by rw [postFace,hp.first,L.tFace.last])
    (by rw [postFace,d₂,L.tFace.diag])
    (by rw [← Lp.three,← Category.assoc,← Category.assoc,iP,u.m₀])
    (by rw [← Category.assoc,iD,u.m₁]) (by rw [comp_const,u.m₃])
  obtain ⟨_,ma,mb,_,mc⟩ := overlaps M
  rw [m₀,postFace,hp.diag] at ma
  rw [m₁,postFace] at mb
  rw [m₃,L.tFace.first] at mc
  obtain ⟨N,n₀,n₂,n₃,iN⟩ := GeoVolumeTwo.MotYoneda.Pointed.Classifier.Cylinder.liftOutside j u.N (q ≫ post L.G) (M ≫ side Y 2)
    (SSet.const L.u)
    (by rw [postFace,hq.diag,ma]) (by rw [postFace,hq.first,L.uFace.last])
    (by rw [mc,L.uFace.first])
    (by rw [← Lq.three,← Category.assoc,← Category.assoc,iQ,u.n₀])
    (by rw [← Category.assoc,iM,u.n₂]) (by rw [comp_const,u.n₃])
  obtain ⟨na,_,nb,nc,_⟩ := overlaps N
  rw [n₀,postFace,hq.last] at na
  rw [n₂,← mb] at nb
  rw [n₃,L.uFace.diag] at nc
  let e := D ≫ edgeRestriction X 1
  have h : Face (SSet.const L.α) (s.z ≫ act L.G) (e ≫ act L.R) (N ≫ side Y 1) :=
    ⟨nc,na.symm,nb⟩
  have ie : j ≫ e = u.e.e := by unfold e; rw [← Category.assoc,iD,u.fd.diag]
  obtain ⟨w,H,iw,iH,LH,hw⟩ := fromFace j h u.e.H u.H
    (by rw [← Category.assoc,sz,u.z,← Category.assoc,iN,u.n₁]; exact u.lh)
    (by rw [comp_const,← Category.assoc,sz,u.z,← Category.assoc j e,ie]; exact u.e.box)
  let E : Expanded L T := ⟨s.x,s.z,e,w,s.z₀,s.z₁,
    by unfold e; rw [(faceEnds D).1,d₂,(barEnds L.d _).1,comp_const],
    by unfold e; rw [(faceEnds D).2.1,d₀,tgt,ev,s.b₁],hw⟩
  have iE : E.pre j = u.e := expandedExt ((congrArg SpanData.x hs).trans u.x)
    (sz.trans u.z) ie iw
  let A : Joint L T := ⟨s,E,P,Q,H,D,M,N,rfl,rfl,by rw [Lp.three]; exact Lp,
    by rw [Lq.three]; exact Lq,by rw [LH.three]; exact LH,⟨d₂,d₀,rfl⟩,
    by rw [Lp.three,m₀],m₁,m₃,by rw [Lq.three,n₀],LH.three.symm,n₂,n₃⟩
  exact ⟨A,jointExt hs iE iP iQ iH iD iM iN,rfl⟩

lemma backward [C.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (c : Initial L.c) (d : Initial L.d)
    (S : T.Subcomplex) (u : Joint L S) (e : Expanded L T) (he : e.pre S.ι = u.e) :
    ∃ a : Joint L T, a.pre S.ι = u ∧ a.e = e := by
  have ee : S.ι ≫ e.e = u.e.e := congrArg Expanded.e he
  have ez : S.ι ≫ e.z = u.e.z := congrArg Expanded.z he
  have ex : S.ι ≫ e.x = u.e.x := congrArg Expanded.x he
  have eh : S.ι ≫ e.H = u.e.H := congrArg Expanded.H he
  obtain ⟨h,H,ih,iH,LH,hh⟩ := fromBox S.ι e.box (u.H ≫ side Y 3) u.H
    (by rw [← Category.assoc,ez,eh]; exact u.lh)
  obtain ⟨b,D,ib,iD,bs,bt,d₂,d₀,d₁⟩ := factorFamily S.ι L.f L.F _ rfl L.d d e.x e.e
    e.e₀ e.e₁ u.s.b u.s.b₀ (by rw [u.s.b₁,u.x,ex]) u.D u.fd.first u.fd.last
    (by rw [u.fd.diag,ee])
  obtain ⟨_,ma,mb,_,mc⟩ := overlaps u.M
  rw [u.m₀,postFace,(u.lp.face u.s.left).diag] at ma
  rw [u.m₁,postFace,u.fd.diag] at mb
  rw [u.m₃,L.tFace.first] at mc
  obtain ⟨a,V,ia,iV,as',at',v₂,v₀,v₁⟩ := factorFamily S.ι L.y L.G _ rfl L.c c e.x
    (e.e ≫ act L.R)
    (by rw [src,ev,e.e₀,const_comp,L.fy])
    (by rw [tgt,ev,e.e₁,Category.assoc,L.eq])
    u.s.a u.s.a₀ (by rw [u.s.a₁,u.x,ex]) (u.M ≫ side Y 2) mc ma.symm
    (by rw [← Category.assoc,ee,mb])
  have hv : Relative.Factor L.c e.x (e.e ≫ act L.R) a V := ⟨as',at',v₂,v₀,v₁⟩
  have fl := u.lp.face u.s.left
  have fr := u.lq.face u.s.right
  obtain ⟨M,p,iM,ip,m₀,m₁,m₂,m₃,p₀,p₁,p₂⟩ :=
    Relative.liftOuter c S (SSet.const L.p) b (by rw [const_comp,L.pt,bs]) bt
      (u.P ≫ side C 3) u.M (D ≫ post L.R) (SSet.const L.t) hv
      (by rw [comp_const,fl.first]) (fl.last.trans ib.symm) (fl.diag.trans ia.symm)
      u.m₀ (by rw [← Category.assoc,iD,u.m₁]) iV.symm
      (by rw [comp_const,u.m₃]) (by rw [postFace,d₀,actComp,L.eq]) L.tFace.last
      (by rw [postFace,d₂,L.tFace.diag]) (by rw [postFace,d₁]) L.tFace.first
      (by rw [const_comp,L.ps])
  obtain ⟨N,q,iN,iq,n₀,n₁,n₂,n₃,q₀,q₁,q₂⟩ :=
    Relative.liftOuter c S (SSet.const L.q) e.z (by rw [const_comp,L.qt,e.z₀]) e.z₁
      (u.Q ≫ side C 3) u.N h (SSet.const L.u) hv
      (by rw [comp_const,fr.first]) (by rw [fr.last,u.z,ez]) (fr.diag.trans ia.symm)
      u.n₀ (u.n₁.trans ih.symm) (u.n₂.trans iV.symm) (by rw [comp_const,u.n₃])
      hh.last L.uFace.last (hh.first.trans L.uFace.diag.symm) hh.diag L.uFace.first
      (by rw [const_comp,L.qs])
  obtain ⟨l,P,il,iP,Lp,bl⟩ := fromFace S.ι (show Face _ _ _ p from ⟨p₂,p₀,p₁⟩)
    u.s.P u.P (by rw [ib,ip]; exact u.lp) (by rw [comp_const,ib,ia]; exact u.s.left)
  obtain ⟨r,Q,ir,iQ,Lq,br⟩ := fromFace S.ι (show Face _ _ _ q from ⟨q₂,q₀,q₁⟩)
    u.s.Q u.Q (by rw [ez,← u.z,iq]; exact u.lq) (by rw [comp_const,ez,← u.z,ia]; exact u.s.right)
  let s : SpanData L T := ⟨e.x,a,b,e.z,l,r,as',at',bs,bt,e.z₀,e.z₁,bl,br⟩
  have iS : s.pre S.ι = u.s := spanExt (ex.trans u.x.symm) ia ib (ez.trans u.z.symm) il ir
  let A : Joint L T := ⟨s,e,P,Q,H,D,M,N,rfl,rfl,by rw [Lp.three]; exact Lp,
    by rw [Lq.three]; exact Lq,by rw [LH.three]; exact LH,⟨d₂,d₀,d₁⟩,
    by rw [Lp.three,m₀],m₁,m₃,by rw [Lq.three,n₀],n₁.trans LH.three.symm,n₂.trans m₂.symm,n₃⟩
  exact ⟨A,jointExt iS he iP iQ iH iD iM iN,rfl⟩

open GeoVolumeTwo.MotYoneda.Pointed.Classifier.Stage (sub endAt)
open MotYoneda.Pointed.Classifier
abbrev Rim (S : T.Subcomplex) := (Stage.S S : SSet)
structure Patch (S : T.Subcomplex) (x : Rim S ⟶ C) (a : I ⊗ (S : SSet) ⟶ C) (b c : T ⟶ C) : Prop where
  middle : sub S ≫ x = a
  zero : endAt S 0 ≫ x = b
  one : endAt S 1 ≫ x = c

section
variable {S : T.Subcomplex} {x : Rim S ⟶ C} {a : I ⊗ (S : SSet) ⟶ C} {b c : T ⟶ C}
lemma Patch.map (h : Patch S x a b c) {Y : SSet.{u+1}} (f : C ⟶ Y) :
    Patch S (x ≫ f) (a ≫ f) (b ≫ f) (c ≫ f) :=
  ⟨by rw [← Category.assoc,h.middle],by rw [← Category.assoc,h.zero],
   by rw [← Category.assoc,h.one]⟩

lemma Patch.eq (h : Patch S x a b c)
    {y : Rim S ⟶ C} {d : I ⊗ (S : SSet) ⟶ C} {e f : T ⟶ C}
    (k : Patch S y d e f) (l : a = d) (m : b = e) (n : c = f) : x = y :=
  Stage.test (h.middle.trans (l.trans k.middle.symm)) (h.zero.trans (m.trans k.zero.symm))
    (h.one.trans (n.trans k.one.symm))

lemma fixed (S : T.Subcomplex) (v : Vertex C) :
    Patch S (SSet.const v) (SSet.const v) (SSet.const v) (SSet.const v) :=
  ⟨comp_const _ _,comp_const _ _,comp_const _ _⟩

lemma Patch.stay (h : Patch S x a b c) :
    Patch S (still x) (still a) (still b) (still c) := by
  constructor
  · rw [← h.middle,still,← curry_natural_left,still]; rfl
  · rw [← h.zero,still,← curry_natural_left,still]; rfl
  · rw [← h.one,still,← curry_natural_left,still]; rfl

lemma patchExists (s : atEnd 0 _ ≫ a = S.ι ≫ b) (t : atEnd 1 _ ≫ a = S.ι ≫ c) :
    ∃ x, Patch S x a b c := by
  obtain ⟨x,l,r,k⟩ := Stage.join S a b c s t
  exact ⟨x,l,r,k⟩
end

lemma patchFace {S : T.Subcomplex}
    {px : Rim S ⟶ Arr C} {pa : I ⊗ (S : SSet) ⟶ Arr C} {pb : T ⟶ Arr C} {pc : T ⟶ Arr C}
    {qx : Rim S ⟶ Arr C} {qa : I ⊗ (S : SSet) ⟶ Arr C} {qb : T ⟶ Arr C} {qc : T ⟶ Arr C}
    {rx : Rim S ⟶ Arr C} {ra : I ⊗ (S : SSet) ⟶ Arr C} {rb : T ⟶ Arr C} {rc : T ⟶ Arr C}
    {wx : Rim S ⟶ Tri C} {wa : I ⊗ (S : SSet) ⟶ Tri C} {wb : T ⟶ Tri C} {wc : T ⟶ Tri C}
    (hp : Patch S px pa pb pc)
    (hq : Patch S qx qa qb qc)
    (hr : Patch S rx ra rb rc)
    (hw : Patch S wx wa wb wc)
    (ha : Face pa qa ra wa)
    (hb : Face pb qb rb wb)
    (hc : Face pc qc rc wc)
    : Face px qx rx wx := 
  ⟨(hw.map (edgeRestriction C 2)).eq hp ha.first hb.first hc.first,
    (hw.map (edgeRestriction C 0)).eq hq ha.last hb.last hc.last,
    (hw.map (edgeRestriction C 1)).eq hr ha.diag hb.diag hc.diag⟩

lemma patchBox {S : T.Subcomplex}
    {px : Rim S ⟶ Arr C} {pa : I ⊗ (S : SSet) ⟶ Arr C} {pb : T ⟶ Arr C} {pc : T ⟶ Arr C}
    {qx : Rim S ⟶ Arr C} {qa : I ⊗ (S : SSet) ⟶ Arr C} {qb : T ⟶ Arr C} {qc : T ⟶ Arr C}
    {rx : Rim S ⟶ Arr C} {ra : I ⊗ (S : SSet) ⟶ Arr C} {rb : T ⟶ Arr C} {rc : T ⟶ Arr C}
    {wx : Rim S ⟶ Arr (Arr C)} {wa : I ⊗ (S : SSet) ⟶ Arr (Arr C)} {wb : T ⟶ Arr (Arr C)} {wc : T ⟶ Arr (Arr C)}
    (hp : Patch S px pa pb pc)
    (hq : Patch S qx qa qb qc)
    (hr : Patch S rx ra rb rc)
    (hw : Patch S wx wa wb wc)
    (ha : Box pa qa ra wa)
    (hb : Box pb qb rb wb)
    (hc : Box pc qc rc wc)
    : Box px qx rx wx := 
  ⟨(hw.map (src _)).eq hp ha.bottom hb.bottom hc.bottom,
    (hw.map (act (tgt C))).eq hq ha.right hb.right hc.right,
    (hw.map (act (src C))).eq hr ha.left hb.left hc.left,
    (hw.map (tgt _)).eq ((hq.map (tgt C)).stay) ha.top hb.top hc.top⟩

lemma patchLink {S : T.Subcomplex}
    {qx : Rim S ⟶ Arr C} {qa : I ⊗ (S : SSet) ⟶ Arr C} {qb : T ⟶ Arr C} {qc : T ⟶ Arr C}
    {sx : Rim S ⟶ Arr (Arr C)} {sa : I ⊗ (S : SSet) ⟶ Arr (Arr C)} {sb : T ⟶ Arr (Arr C)} {sc : T ⟶ Arr (Arr C)}
    {vx : Rim S ⟶ Tri C} {va : I ⊗ (S : SSet) ⟶ Tri C} {vb : T ⟶ Tri C} {vc : T ⟶ Tri C}
    {wx : Rim S ⟶ Tet C} {wa : I ⊗ (S : SSet) ⟶ Tet C} {wb : T ⟶ Tet C} {wc : T ⟶ Tet C}
    (hq : Patch S qx qa qb qc)
    (hs : Patch S sx sa sb sc)
    (hv : Patch S vx va vb vc)
    (hw : Patch S wx wa wb wc)
    (ha : Link qa sa va wa)
    (hb : Link qb sb vb wb)
    (hc : Link qc sc vc wc)
    : Link qx sx vx wx := by
  have k : Patch S (deg 1 qx) (deg 1 qa) (deg 1 qb) (deg 1 qc) :=
    ⟨by rw [← hq.middle,degPre],by rw [← hq.zero,degPre],by rw [← hq.one,degPre]⟩
  have l (i : Fin 2) : Patch S (Square.tri sx i) (Square.tri sa i) (Square.tri sb i) (Square.tri sc i) :=
    ⟨by rw [← hs.middle,Square.triPre],by rw [← hs.zero,Square.triPre],by rw [← hs.one,Square.triPre]⟩
  exact ⟨(hw.map (side C 0)).eq k ha.zero hb.zero hc.zero,(hw.map (side C 1)).eq (l 1) ha.one hb.one hc.one,
    (hw.map (side C 2)).eq (l 0) ha.two hb.two hc.two,(hw.map (side C 3)).eq hv ha.three hb.three hc.three⟩


set_option maxHeartbeats 2000000 in
lemma glue {S : T.Subcomplex} (a : Joint L (I ⊗ (S : SSet))) (b c : Joint L T)
    (l : a.pre (atEnd 0 _) = b.pre S.ι) (r : a.pre (atEnd 1 _) = c.pre S.ι) :
    ∃ d : Joint L (Rim S), d.pre (sub S) = a ∧ d.pre (endAt S 0) = b ∧ d.pre (endAt S 1) = c := by
  obtain ⟨sx,hsx⟩ := patchExists (S := S) (a := a.s.x) (b := b.s.x) (c := c.s.x)
    (congrArg (fun v => v.s.x) l) (congrArg (fun v => v.s.x) r)
  obtain ⟨sa,hsa⟩ := patchExists (S := S) (a := a.s.a) (b := b.s.a) (c := c.s.a)
    (congrArg (fun v => v.s.a) l) (congrArg (fun v => v.s.a) r)
  obtain ⟨sb,hsb⟩ := patchExists (S := S) (a := a.s.b) (b := b.s.b) (c := c.s.b)
    (congrArg (fun v => v.s.b) l) (congrArg (fun v => v.s.b) r)
  obtain ⟨sz,hsz⟩ := patchExists (S := S) (a := a.s.z) (b := b.s.z) (c := c.s.z)
    (congrArg (fun v => v.s.z) l) (congrArg (fun v => v.s.z) r)
  obtain ⟨sP,hsP⟩ := patchExists (S := S) (a := a.s.P) (b := b.s.P) (c := c.s.P)
    (congrArg (fun v => v.s.P) l) (congrArg (fun v => v.s.P) r)
  obtain ⟨sQ,hsQ⟩ := patchExists (S := S) (a := a.s.Q) (b := b.s.Q) (c := c.s.Q)
    (congrArg (fun v => v.s.Q) l) (congrArg (fun v => v.s.Q) r)
  obtain ⟨ex,hex⟩ := patchExists (S := S) (a := a.e.x) (b := b.e.x) (c := c.e.x)
    (congrArg (fun v => v.e.x) l) (congrArg (fun v => v.e.x) r)
  obtain ⟨ez,hez⟩ := patchExists (S := S) (a := a.e.z) (b := b.e.z) (c := c.e.z)
    (congrArg (fun v => v.e.z) l) (congrArg (fun v => v.e.z) r)
  obtain ⟨ee,hee⟩ := patchExists (S := S) (a := a.e.e) (b := b.e.e) (c := c.e.e)
    (congrArg (fun v => v.e.e) l) (congrArg (fun v => v.e.e) r)
  obtain ⟨eH,heH⟩ := patchExists (S := S) (a := a.e.H) (b := b.e.H) (c := c.e.H)
    (congrArg (fun v => v.e.H) l) (congrArg (fun v => v.e.H) r)
  obtain ⟨P,hP⟩ := patchExists (S := S) (a := a.P) (b := b.P) (c := c.P)
    (congrArg (fun v => v.P) l) (congrArg (fun v => v.P) r)
  obtain ⟨Q,hQ⟩ := patchExists (S := S) (a := a.Q) (b := b.Q) (c := c.Q)
    (congrArg (fun v => v.Q) l) (congrArg (fun v => v.Q) r)
  obtain ⟨H,hH⟩ := patchExists (S := S) (a := a.H) (b := b.H) (c := c.H)
    (congrArg (fun v => v.H) l) (congrArg (fun v => v.H) r)
  obtain ⟨D,hD⟩ := patchExists (S := S) (a := a.D) (b := b.D) (c := c.D)
    (congrArg (fun v => v.D) l) (congrArg (fun v => v.D) r)
  obtain ⟨M,hM⟩ := patchExists (S := S) (a := a.M) (b := b.M) (c := c.M)
    (congrArg (fun v => v.M) l) (congrArg (fun v => v.M) r)
  obtain ⟨N,hN⟩ := patchExists (S := S) (a := a.N) (b := b.N) (c := c.N)
    (congrArg (fun v => v.N) l) (congrArg (fun v => v.N) r)
  let s : SpanData L (Rim S) := ⟨sx,sa,sb,sz,sP,sQ,
    (hsa.map (src C)).eq (fixed S _) a.s.a₀ b.s.a₀ c.s.a₀,
    (hsa.map (tgt C)).eq hsx a.s.a₁ b.s.a₁ c.s.a₁,
    (hsb.map (src C)).eq (fixed S _) a.s.b₀ b.s.b₀ c.s.b₀,
    (hsb.map (tgt C)).eq hsx a.s.b₁ b.s.b₁ c.s.b₁,
    (hsz.map (src C)).eq (fixed S _) a.s.z₀ b.s.z₀ c.s.z₀,
    (hsz.map (tgt C)).eq hsx a.s.z₁ b.s.z₁ c.s.z₁,
    patchBox (fixed S _) hsb hsa hsP a.s.left b.s.left c.s.left,
    patchBox (fixed S _) hsz hsa hsQ a.s.right b.s.right c.s.right⟩
  let e : Expanded L (Rim S) := ⟨ex,ez,ee,eH,
    (hez.map (src C)).eq (fixed S _) a.e.z₀ b.e.z₀ c.e.z₀,
    (hez.map (tgt C)).eq hex a.e.z₁ b.e.z₁ c.e.z₁,
    (hee.map (src X)).eq (fixed S _) a.e.e₀ b.e.e₀ c.e.e₀,
    (hee.map (tgt X)).eq (hex.map L.F) a.e.e₁ b.e.e₁ c.e.e₁,
    patchBox (fixed S _) (hez.map (act L.G)) (hee.map (act L.R)) heH a.e.box b.e.box c.e.box⟩
  let d : Joint L (Rim S) := ⟨s,e,P,Q,H,D,M,N,
    hsx.eq hex a.x b.x c.x,hsz.eq hez a.z b.z c.z,
    patchLink hsb hsP (hP.map (side C 3)) hP a.lp b.lp c.lp,
    patchLink hsz hsQ (hQ.map (side C 3)) hQ a.lq b.lq c.lq,
    patchLink (hez.map (act L.G)) heH (hH.map (side Y 3)) hH a.lh b.lh c.lh,
    patchFace (fixed S _) (hsb.map (act L.F)) hee hD a.fd b.fd c.fd,
    (hM.map (side Y 0)).eq ((hP.map (side C 3)).map (post L.G)) a.m₀ b.m₀ c.m₀,
    (hM.map (side Y 1)).eq (hD.map (post L.R)) a.m₁ b.m₁ c.m₁,
    (hM.map (side Y 3)).eq (fixed S _) a.m₃ b.m₃ c.m₃,
    (hN.map (side Y 0)).eq ((hQ.map (side C 3)).map (post L.G)) a.n₀ b.n₀ c.n₀,
    (hN.map (side Y 1)).eq (hH.map (side Y 3)) a.n₁ b.n₁ c.n₁,
    (hN.map (side Y 2)).eq (hM.map (side Y 2)) a.n₂ b.n₂ c.n₂,
    (hN.map (side Y 3)).eq (fixed S _) a.n₃ b.n₃ c.n₃⟩
  refine ⟨d,?_,?_,?_⟩
  · exact jointExt (spanExt hsx.middle hsa.middle hsb.middle hsz.middle hsP.middle hsQ.middle)
      (expandedExt hex.middle hez.middle hee.middle heH.middle)
      hP.middle hQ.middle hH.middle hD.middle hM.middle hN.middle
  · exact jointExt (spanExt hsx.zero hsa.zero hsb.zero hsz.zero hsP.zero hsQ.zero)
      (expandedExt hex.zero hez.zero hee.zero heH.zero)
      hP.zero hQ.zero hH.zero hD.zero hM.zero hN.zero
  · exact jointExt (spanExt hsx.one hsa.one hsb.one hsz.one hsP.one hsQ.one)
      (expandedExt hex.one hez.one hee.one heH.one)
      hP.one hQ.one hH.one hD.one hM.one hN.one

def system (L : Setup C X Y) : Bridge.System.{u} where
  obj := Joint L
  res := Joint.pre
  comp _ _ _ := rfl
  glue _ := glue

lemma emptyUnique (L : Setup C X Y) : Bridge.EmptyUnique (system L) := by
  intro T
  constructor
  intro x y
  apply jointExt
  · apply spanExt <;> exact Subcomplex.isInitialBot.hom_ext _ _
  · apply expandedExt <;> exact Subcomplex.isInitialBot.hom_ext _ _
  all_goals exact Subcomplex.isInitialBot.hom_ext _ _


lemma empty (L : Setup C X Y) : Nonempty ((system L).obj (⊥ : Bridge.point.Subcomplex)) := by
  let V := ((⊥ : Bridge.point.{u}.Subcomplex) : SSet)
  have h : Limits.IsInitial V := Subcomplex.isInitialBot
  let s : SpanData L V := ⟨h.to _,h.to _,h.to _,h.to _,h.to _,h.to _,
    h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _,
    by constructor <;> exact h.hom_ext _ _,by constructor <;> exact h.hom_ext _ _⟩
  let e : Expanded L V := ⟨h.to _,h.to _,h.to _,h.to _,h.hom_ext _ _,h.hom_ext _ _,
    h.hom_ext _ _,h.hom_ext _ _,by constructor <;> exact h.hom_ext _ _⟩
  change Nonempty (Joint L V)
  refine ⟨⟨s,e,h.to _,h.to _,h.to _,h.to _,h.to _,h.to _,h.hom_ext _ _,h.hom_ext _ _,
    ?_,?_,?_,?_,h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _,
    h.hom_ext _ _,h.hom_ext _ _,h.hom_ext _ _⟩⟩ <;> constructor <;> exact h.hom_ext _ _

structure Chart (D : SSet.{u+1} → Type (u+1)) (f : J ⟶ C)
    (res : ∀ {U T : SSet.{u+1}}, (U ⟶ T) → D T → D U) (x : ∀ {T}, D T → (T ⟶ C)) where
  rel : ∀ {T}, D T → (T ⟶ cocones f) → Prop
  out : ∀ {T} (a : D T), ∃ b, rel a b
  into : ∀ {T} (b : T ⟶ cocones f), ∃ a, rel a b
  left : ∀ {T} {a a' : D T} {b}, rel a b → rel a' b → a = a'
  right : ∀ {T} {a : D T} {b b'}, rel a b → rel a b' → b = b'
  pre : ∀ {T U} {a : D T} {b} (i : U ⟶ T), rel a b → rel (res i a) (i ≫ b)
  tip : ∀ {T} {a : D T} {b}, rel a b → b ≫ base _ _ = x a

section
variable {D : SSet.{u+1} → Type (u+1)} {f : J ⟶ C}
    {res : ∀ {U T : SSet.{u+1}}, (U ⟶ T) → D T → D U} {x : ∀ {T}, D T → (T ⟶ C)}
    (chart : Chart D f (@res) (@x)) (field : ∀ {T}, Joint L T → D T)
    (nat : ∀ {T U} (i : U ⟶ T) (a : Joint L T), field (a.pre i) = res i (field a))
    (ext : ∀ {T : SSet.{u+1}} (S : T.Subcomplex) (u : Joint L S) (d : D T),
      res S.ι d = field u → ∃ a : Joint L T, a.pre S.ι = u ∧ field a = d)

include chart field nat ext in
def project : Bridge.Projection (system L) (cocones f) where
  map a := (chart.out (field a)).choose
  natural i a := chart.right (chart.out _).choose_spec
    (by change chart.rel (field (Joint.pre i a)) _; rw [nat]; exact chart.pre i (chart.out _).choose_spec)
  extend S u b h := by
    obtain ⟨d,hd⟩ := chart.into b
    obtain ⟨a,w,l⟩ := ext S u d (chart.left (chart.pre S.ι hd) (by rw [← h]; exact (chart.out _).choose_spec))
    exact ⟨a,w,chart.right (chart.out _).choose_spec (by rw [l]; exact hd)⟩
end
abbrev tip (f : J ⟶ C) := base (fixedDiagram f) (diagonal J C)
def arm {f : J ⟶ C} (a : T ⟶ cocones f) : J ⊗ T ⟶ Arr C :=
  Border.swap (a ≫ leg _ _)

lemma armPre {f : J ⟶ C} (a : T ⟶ cocones f) (i : U ⟶ T) :
    arm (i ≫ a) = (J ◁ i) ≫ arm a := by rw [arm,Category.assoc,swapLeft]; rfl

lemma armEnds {f : J ⟶ C} (a : T ⟶ cocones f) :
    arm a ≫ src C = fst _ _ ≫ f ∧ arm a ≫ tgt C = snd _ _ ≫ a ≫ tip f := by
  unfold arm
  constructor
  · rw [src,swapEnd,(endsOf a).1]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl
  · rw [tgt,swapEnd,(endsOf a).2]
    change uncurry ((a ≫ tip f) ≫ Mot.diagonal J C) = _
    rw [Mot.diagonal,uncurry_natural_left,uncurry_curry]; rfl

lemma coneExt {f : J ⟶ C} {a b : T ⟶ cocones f} (ha : a ≫ tip f = b ≫ tip f)
    (hb : arm a = arm b) : a = b := over_ext ha (swapInj hb)

lemma realize (f : J ⟶ C) (b : T ⟶ C) (e : J ⊗ T ⟶ Arr C)
    (s : e ≫ src C = fst _ _ ≫ f) (t : e ≫ tgt C = snd _ _ ≫ b) :
    ∃ a : T ⟶ cocones f, a ≫ tip f = b ∧ arm a = e := by
  obtain ⟨w,rfl⟩ := swapSurj e
  have l : w ≫ src _ = b ≫ fixedDiagram f := by
    apply uncurry_injective
    rw [src,← swapEnd]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    exact s
  have r : w ≫ tgt _ = b ≫ Mot.diagonal J C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,Mot.diagonal,uncurry_natural_left,uncurry_curry]
    exact t
  refine ⟨pack b w l r,rfl,?_⟩
  unfold arm
  rw [show pack b w l r ≫ leg _ _ = w from rfl]

section Decode

lemma uncName (f : J ⟶ C) (T : SSet.{u+1}) :
    uncurry (SSet.const (X := T) (Named f)) = fst _ _ ≫ f := by
  rw [constName,Mot.name,uncurry_natural_left,uncurry_curry]; rfl

lemma stillEnd (x : T ⟶ C) (i : Fin 2) : still x ≫ evalAt C 1 i = x := by
  rw [still,← end_uncurry,uncurry_curry]; rfl

lemma sides {w : T ⟶ Arr (Arr C)} {p : T ⟶ Arr C} {x : T ⟶ C}
    (l : w ≫ src _ = p) (r : w ≫ tgt _ = still x) (i : Fin 2) :
    (w ≫ act (evalAt C 1 i)) ≫ src C = p ≫ evalAt C 1 i ∧
    (w ≫ act (evalAt C 1 i)) ≫ tgt C = x :=
  ⟨by rw [src,ev,l],by rw [tgt,ev,r,stillEnd]⟩

lemma branchSides {s : Motivic.Span ⟶ C} (a : T ⟶ cocones s) (p : Δ[1] ⟶ Motivic.Span)
    {w : T ⟶ Arr (Arr C)} (h : Border.swap w = (p ▷ T) ≫ arm a) :
    w ≫ src _ = SSet.const (Named (p ≫ s)) ∧ w ≫ tgt _ = still (a ≫ tip s) := by
  constructor <;> apply uncurry_injective
  · rw [src,← swapEnd,h,Category.assoc,(armEnds a).1,uncName]; rfl
  · rw [tgt,← swapEnd,h,Category.assoc,(armEnds a).2,still,uncurry_curry]; rfl

lemma spanPO (T : SSet.{u+1}) :
    IsPushout (stdSimplex.δ (1 : Fin 2) ▷ T) (stdSimplex.δ (1 : Fin 2) ▷ T)
      (leftBranch ▷ T) (zeroBranch ▷ T) := horn₂₀.isPushout.map (tensorRight T)

lemma atSource (w : T ⟶ Arr (Arr C)) :
    (stdSimplex.δ (1 : Fin 2) ▷ T) ≫ Border.swap w = snd _ _ ≫ w ≫ act (src C) := by
  rw [src,← swapSide,← Category.assoc]
  have d : stdSimplex.δ.{u+1} (1 : Fin 2) = SSet.const (X := Δ[0]) (stdSimplex.const 1 0 _) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  rw [d]; rfl

structure SpanRel {L : Setup C X Y} (s : Motivic.Span ⟶ C)
    (d : SpanData L T) (a : T ⟶ cocones s) : Prop where
  tipEq : a ≫ tip s = d.x
  l : Border.swap d.P = (leftBranch ▷ T) ≫ arm a
  r : Border.swap d.Q = (zeroBranch ▷ T) ≫ arm a

variable (L : Setup C X Y) (s : Motivic.Span ⟶ C)
  (p : Named (leftBranch ≫ s) = L.p) (q : Named (zeroBranch ≫ s) = L.q)
include p q in
lemma spanOut (d : SpanData L T) : ∃ a, SpanRel s d a := by
  obtain ⟨g,gl,gr⟩ := (spanPO T).exists_desc (Border.swap d.P) (Border.swap d.Q)
    (by rw [atSource,atSource,d.left.left,d.right.left])
  have l : g ≫ src C = fst _ _ ≫ s := by
    apply (spanPO T).hom_ext
    · rw [← Category.assoc,gl,src,swapEnd,d.left.bottom,← p,uncName]; rfl
    · rw [← Category.assoc,gr,src,swapEnd,d.right.bottom,← q,uncName]; rfl
  have r : g ≫ tgt C = snd _ _ ≫ d.x := by
    apply (spanPO T).hom_ext
    · rw [← Category.assoc,gl,tgt,swapEnd,d.left.top,d.b₁,still,uncurry_curry]; rfl
    · rw [← Category.assoc,gr,tgt,swapEnd,d.right.top,d.z₁,still,uncurry_curry]; rfl
  obtain ⟨a,h,k⟩ := realize s _ _ l r
  exact ⟨a,h,by rw [k,gl],by rw [k,gr]⟩

include p q in
lemma spanInto (a : T ⟶ cocones s) : ∃ d : SpanData L T, SpanRel s d a := by
  obtain ⟨P,hP⟩ := swapSurj ((leftBranch ▷ T) ≫ arm a)
  obtain ⟨Q,hQ⟩ := swapSurj ((zeroBranch ▷ T) ≫ arm a)
  obtain ⟨l,r⟩ := branchSides a _ hP
  obtain ⟨b,c⟩ := branchSides a _ hQ
  rw [p] at l
  rw [q] at b
  have e : Q ≫ act (src C) = P ≫ act (src C) := by
    have h := congrArg (· ≫ arm a) (spanPO T).w
    simp only [Category.assoc,← hP,← hQ,atSource] at h
    exact congrArg (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 T) ≫ ·) h.symm
  have y := sides l r 0
  have t := sides l r 1
  have z := sides b c 1
  refine ⟨⟨a ≫ tip s,P ≫ act (src C),P ≫ act (tgt C),Q ≫ act (tgt C),P,Q,
    y.1.trans ?_,y.2,t.1.trans ?_,t.2,z.1.trans ?_,z.2,⟨l,rfl,rfl,?_⟩,
    ⟨b,rfl,e,?_⟩⟩,rfl,hP,hQ⟩
  · exact (const_comp _ _).trans (congrArg SSet.const L.ps)
  · exact (const_comp _ _).trans (congrArg SSet.const L.pt)
  · exact (const_comp _ _).trans (congrArg SSet.const L.qt)
  · exact r.trans (congrArg still t.2.symm)
  · exact c.trans (congrArg still z.2.symm)

def spanChart (p : Named (leftBranch ≫ s) = L.p) (q : Named (zeroBranch ≫ s) = L.q) :
    Chart (SpanData L) s (fun j a => a.pre j) (fun a => a.x) where
  rel := SpanRel s
  out := spanOut L s p q
  into := spanInto L s p q
  left := by
    intro T d e a h k
    have l := swapInj (h.l.trans k.l.symm)
    have r := swapInj (h.r.trans k.r.symm)
    exact spanExt (h.tipEq.symm.trans k.tipEq)
      (by rw [← d.left.left,← e.left.left,l]) (by rw [← d.left.right,← e.left.right,l])
      (by rw [← d.right.right,← e.right.right,r]) l r
  right := by
    intro T d a b h k
    apply coneExt (h.tipEq.trans k.tipEq.symm)
    exact (spanPO T).hom_ext (h.l.symm.trans k.l) (h.r.symm.trans k.r)
  pre := by
    intro T U d a i h
    constructor
    · rw [Category.assoc,h.tipEq]; rfl
    · change Border.swap (i ≫ d.P) = _
      rw [swapLeft,h.l,armPre]; rfl
    · change Border.swap (i ≫ d.Q) = _
      rw [swapLeft,h.r,armPre]; rfl
  tip h := h.tipEq

end Decode

section Cylinder
abbrev turn (J T : SSet.{u+1}) := ((β_ I J).hom ▷ T) ≫ (α_ J I T).hom
abbrev SqJ (J C : SSet.{u+1}) := Arr (Arr (Mapping J C))
def sheet (w : T ⟶ SqJ J C) := turn J T ≫ Border.swap (Border.swap w)

lemma sheetPre (w : T ⟶ SqJ J C) (i : U ⟶ T) :
    sheet (i ≫ w) = ((I ⊗ J) ◁ i) ≫ sheet w := by
  rw [sheet,swapLeft,swapLeft,sheet]; rfl

lemma sheetSurj (d : (I ⊗ J) ⊗ T ⟶ Arr C) : ∃ w, sheet w = d := by
  obtain ⟨w,h⟩ := swapSurj (inv (turn J T) ≫ d)
  obtain ⟨v,rfl⟩ := swapSurj w
  exact ⟨v,by rw [sheet,h,IsIso.hom_inv_id_assoc]⟩

lemma sheetInj {w v : T ⟶ SqJ J C} (h : sheet w = sheet v) : w = v :=
  swapInj (swapInj ((cancel_epi (turn J T)).mp h))

lemma sheetSide (w : T ⟶ SqJ J C) (i : Fin 2) :
    (atEnd i J ▷ T) ≫ sheet w = Border.swap (w ≫ act (evalAt _ 1 i)) := by
  rw [← swapSide,swapLeft]; rfl

lemma sheetEnd (w : T ⟶ SqJ J C) (i : Fin 2) :
    sheet w ≫ evalAt C 1 i =
      (α_ I J T).hom ≫ uncurry (Border.swap (w ≫ evalAt _ 1 i)) := by
  rw [sheet,Category.assoc,swapEnd,swapEnd,Border.swap,uncurry_curry]; rfl

lemma swapStill (x : T ⟶ C) (J : SSet.{u+1}) :
    Border.swap (still (x ≫ Mot.diagonal J C)) = still (snd J T ≫ x) := by
  apply uncurry_injective
  rw [Border.swap,uncurry_curry,still,uncurry_curry,uncurry_natural_left,
    uncurry_natural_left,Mot.diagonal,uncurry_curry,still,uncurry_curry]; rfl

lemma sheetEnds (w : T ⟶ SqJ J C) (α : J ⟶ Arr C) (v : Vertex (Arr (Mapping J C)))
    (h : Border.swap (SSet.const (X := T) v) = fst _ _ ≫ α) (x : T ⟶ C) :
    (w ≫ src _ = SSet.const v ∧ w ≫ tgt _ = still (x ≫ Mot.diagonal J C)) ↔
    (sheet w ≫ src _ = fst _ _ ≫ uncurry α ∧ sheet w ≫ tgt _ = snd _ _ ≫ x) := by
  rw [src,src, tgt,tgt,sheetEnd,sheetEnd]
  have b : (α_ I J T).hom ≫ uncurry (Border.swap (SSet.const (X := T) v)) =
      fst _ _ ≫ uncurry α := by rw [h,uncurry_natural_left]; rfl
  have t : (α_ I J T).hom ≫ uncurry (Border.swap (still (x ≫ Mot.diagonal J C))) =
      snd _ _ ≫ x := by rw [swapStill,still,uncurry_curry]; rfl
  rw [← b,← t,cancel_epi,cancel_epi,uncurry_injective.eq_iff,uncurry_injective.eq_iff]
  exact and_congr ⟨fun e => by rw [e],swapInj⟩ ⟨fun e => by rw [e],swapInj⟩
end Cylinder

section Attached
variable {B W : SSet.{u+1}} {L : Setup C (Mapping K C) (Mapping J C)}
structure Attachment (L : Setup C (Mapping K C) (Mapping J C)) (B : SSet.{u+1}) (D : W ⟶ C) where
  i : J ⟶ K
  o : 𝟙_ SSet ⟶ B
  l : I ⊗ J ⟶ B
  k : K ⟶ W
  m : B ⟶ W
  P : IsPushout (toUnit J) (atEnd 1 J) o l
  Q : IsPushout i (atEnd 0 J ≫ l) k m
  F : L.F = Mot.diagonal K C
  G : L.G = Mot.diagonal J C
  R : L.R = (MonoidalClosed.pre i).app C
  f : L.f = Named (k ≫ D)
  zero : o ≫ m ≫ D = SSet.const L.z
  w : J ⟶ Arr C
  barrel : l ≫ m ≫ D = uncurry w
  α : ∀ {T : SSet.{u+1}}, Border.swap (SSet.const (X := T) L.α) = fst _ _ ≫ w

variable {D : W ⟶ C} (A : Attachment L B D)
structure AttachedRel (e : Expanded L T) (a : T ⟶ cocones D) : Prop where
  tipEq : a ≫ tip D = e.x
  k : Border.swap e.e = (A.k ▷ T) ≫ arm a
  o : snd (𝟙_ SSet) T ≫ e.z = (A.o ▷ T) ≫ (A.m ▷ T) ≫ arm a
  l : sheet e.H = (A.l ▷ T) ≫ (A.m ▷ T) ≫ arm a

lemma attachOut (e : Expanded L T) : ∃ a, AttachedRel A e a := by
  have P : IsPushout (toUnit J ▷ T) (atEnd 1 J ▷ T) (A.o ▷ T) (A.l ▷ T) :=
    A.P.map (tensorRight T)
  have Q : IsPushout (A.i ▷ T) ((atEnd 0 J ≫ A.l) ▷ T) (A.k ▷ T) (A.m ▷ T) :=
    A.Q.map (tensorRight T)
  have r : (atEnd 1 J ▷ T) ≫ sheet e.H = (toUnit J ▷ T) ≫ snd (𝟙_ SSet) T ≫ e.z := by
    rw [sheetSide,e.box.right,A.G,swapDiag]; rfl
  obtain ⟨g,go,gl⟩ := P.exists_desc _ _ r.symm
  have l : (A.i ▷ T) ≫ Border.swap e.e = ((atEnd 0 J ≫ A.l) ▷ T) ≫ g := by
    rw [comp_whiskerRight,Category.assoc,gl,sheetSide,e.box.left,A.R,swapPre]
  obtain ⟨v,vk,vm⟩ := Q.exists_desc _ _ l
  obtain ⟨hs,ht⟩ := (sheetEnds e.H A.w L.α A.α e.x).mp
    ⟨e.box.bottom,by rw [e.box.top,tgt,ev,e.z₁,A.G]⟩
  have s : v ≫ src C = fst W T ≫ D := by
    apply Q.hom_ext
    · rw [← Category.assoc,vk,src,swapEnd,e.e₀,A.f,uncName]; rfl
    rw [← Category.assoc,vm]
    apply P.hom_ext
    · rw [← Category.assoc,go,Category.assoc,e.z₀,comp_const]
      change _ = fst (𝟙_ SSet) T ≫ A.o ≫ A.m ≫ D
      rw [A.zero,comp_const]
    · rw [← Category.assoc,gl,hs]
      change _ = fst (I ⊗ J) T ≫ A.l ≫ A.m ≫ D
      rw [A.barrel]
  have t : v ≫ tgt C = snd W T ≫ e.x := by
    apply Q.hom_ext
    · rw [← Category.assoc,vk,tgt,swapEnd,e.e₁,A.F,Mot.diagonal,uncurry_natural_left,
        uncurry_curry]; rfl
    rw [← Category.assoc,vm]
    apply P.hom_ext
    · rw [← Category.assoc,go,Category.assoc,e.z₁]; rfl
    · rw [← Category.assoc,gl,ht]; rfl
  obtain ⟨a,x,y⟩ := realize D _ _ s t
  exact ⟨a,x,by rw [y,vk],by rw [y,vm,go],by rw [y,vm,gl]⟩

lemma attachInto (a : T ⟶ cocones D) : ∃ e, AttachedRel A e a := by
  obtain ⟨e,k⟩ := swapSurj ((A.k ▷ T) ≫ arm a)
  obtain ⟨w,l⟩ := sheetSurj ((A.l ▷ T) ≫ (A.m ▷ T) ≫ arm a)
  let z := (λ_ T).inv ≫ (A.o ▷ T) ≫ (A.m ▷ T) ≫ arm a
  let x := a ≫ tip D
  have o : snd (𝟙_ SSet) T ≫ z = (A.o ▷ T) ≫ (A.m ▷ T) ≫ arm a := by
    change (λ_ T).hom ≫ (λ_ T).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  have zs : z ≫ src C = SSet.const L.z := by
    unfold z
    rw [Category.assoc,Category.assoc,Category.assoc,(armEnds a).1]
    change toUnit T ≫ A.o ≫ A.m ≫ D = _
    rw [A.zero,comp_const]
  have zt : z ≫ tgt C = x := by
    unfold z
    rw [Category.assoc,Category.assoc,Category.assoc,(armEnds a).2]; rfl
  have es : e ≫ src _ = SSet.const L.f := by
    apply uncurry_injective
    rw [src,← swapEnd,k,Category.assoc,(armEnds a).1,A.f,uncName]; rfl
  have et : e ≫ tgt _ = x ≫ L.F := by
    apply uncurry_injective
    rw [tgt,← swapEnd,k,Category.assoc,(armEnds a).2,A.F,Mot.diagonal,uncurry_natural_left,
      uncurry_curry]; rfl
  have wl : w ≫ act (src _) = e ≫ act L.R := by
    apply swapInj
    rw [src,← sheetSide,l,A.R,swapPre,k,← Category.assoc,← comp_whiskerRight,
      ← Category.assoc,← comp_whiskerRight,← A.Q.w,comp_whiskerRight,Category.assoc]
  have wr : w ≫ act (tgt _) = z ≫ act L.G := by
    apply swapInj
    rw [tgt,← sheetSide,l,A.G,swapDiag,← Category.assoc,← comp_whiskerRight,← A.P.w,
      comp_whiskerRight,Category.assoc,← o]; rfl
  obtain ⟨ws,wt⟩ := (sheetEnds w A.w L.α A.α x).mpr (by
    constructor
    · rw [l,Category.assoc,Category.assoc,(armEnds a).1,← A.barrel]; rfl
    · rw [l,Category.assoc,Category.assoc,(armEnds a).2]; rfl)
  exact ⟨⟨x,z,e,w,zs,zt,es,et,ws,wr,wl,by rw [tgt,ev,zt,A.G,wt]⟩,rfl,k,o,l⟩

def attachedChart : Chart (Expanded L) D (fun j a => a.pre j) (fun a => a.x) where
  rel := AttachedRel A
  out := attachOut A
  into := attachInto A
  left := by
    intro T d e a h k
    apply expandedExt (h.tipEq.symm.trans k.tipEq) _ (swapInj (h.k.trans k.k.symm))
      (sheetInj (h.l.trans k.l.symm))
    exact (cancel_epi (λ_ T).hom).mp (h.o.trans k.o.symm)
  right := by
    intro T d a b h k
    apply coneExt (h.tipEq.trans k.tipEq.symm)
    apply (A.Q.map (tensorRight T)).hom_ext
    · exact h.k.symm.trans k.k
    apply (A.P.map (tensorRight T)).hom_ext
    · exact h.o.symm.trans k.o
    · exact h.l.symm.trans k.l
  pre := by
    intro T U d a j h
    constructor
    · rw [Category.assoc,h.tipEq]; rfl
    · change Border.swap (j ≫ d.e) = _
      rw [swapLeft,h.k,armPre]; rfl
    · change snd (𝟙_ SSet) U ≫ j ≫ d.z = _
      rw [armPre,← whiskerLeft_snd_assoc (𝟙_ SSet) j,h.o]; rfl
    · change sheet (j ≫ d.H) = _
      rw [sheetPre,h.l,armPre]; rfl
  tip h := h.tipEq
end Attached

section Finish
variable {B W : SSet.{u+1}}

lemma calculate [C.Quasicategory] (L : Setup C (Mapping K C) (Mapping J C))
    (c : Initial L.c) (d : Initial L.d)
    (s : Motivic.Span ⟶ C) (p : Named (leftBranch ≫ s) = L.p) (q : Named (zeroBranch ≫ s) = L.q)
    (D : W ⟶ C) (A : Attachment L B D)
    (h : Vertex (cocones s)) (hh : IsColimit s h) :
    ∃ a, IsColimit D a ∧ apex D a = apex _ h := by
  let U := spanChart L s p q
  let V := attachedChart A
  let P := project U (fun u => u.s) (fun _ _ => rfl) (fun S => forward S.ι)
  let Q := project V (fun u => u.e) (fun _ _ => rfl) (backward c d)
  obtain ⟨o⟩ := empty L
  obtain ⟨u,k⟩ := Bridge.surjective P o h
  have hi : Initial (Bridge.value P u) := by rw [k]; exact hh
  refine ⟨Bridge.value Q u,Bridge.transfer P Q (emptyUnique L) u hi,?_⟩
  rw [← k]
  let v : Joint L Bridge.point := u
  have a : P.map u ≫ tip s = v.s.x := U.tip (U.out v.s).choose_spec
  have b : Q.map u ≫ tip D = v.e.x := V.tip (V.out v.e).choose_spec
  have e := b.trans (v.x.symm.trans a.symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit

lemma replaceFixed {F G H : C ⟶ X} (e : F = G) (c : Vertex (paths F H)) (h : Initial c) :
    ∃ d : Vertex (paths G H), Initial d ∧ foot d = foot c ∧ bar d = bar c := by
  subst G
  exact ⟨c,h,rfl,rfl⟩

lemma rebase (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    ∃ d : Vertex (paths (SSet.const (Named f)) (Mot.diagonal J C)), Initial d ∧
      foot d = apex f c ∧ bar d = c.val.2 :=
  replaceFixed (F := fixedDiagram f) (H := Mot.diagonal J C) (constName C f).symm c hc

lemma unitEq (p : Bridge.point ⟶ C) : SSet.const (X := Bridge.point) (p.app _ PUnit.unit) = p := by
  rw [← const_comp,show SSet.const (X := 𝟙_ SSet) (Y := 𝟙_ SSet) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma rollArrow (e : J ⟶ Arr C) :
    ∃ v : Vertex (Arr (Mapping J C)), ∀ T : SSet.{u+1},
      Border.swap (SSet.const (X := T) v) = fst _ _ ≫ e := by
  obtain ⟨v,h⟩ := swapSurj (fst J Bridge.point ≫ e)
  refine ⟨v.app _ PUnit.unit,fun T => ?_⟩
  rw [← comp_const (toUnit T) _,unitEq,swapLeft,h]; rfl

lemma rollTri (e : J ⟶ Tri C) :
    ∃ v : Vertex (Tri (Mapping J C)), ∀ T : SSet.{u+1},
      MotCompact.Sections.swapTri (SSet.const (X := T) v) = fst _ _ ≫ e := by
  obtain ⟨v,h⟩ := MotCompact.Sections.swapTriSurj (fst J Bridge.point ≫ e)
  refine ⟨v.app _ PUnit.unit,fun T => ?_⟩
  rw [← comp_const (toUnit T) _,unitEq,triChange,h]; rfl

lemma restrictName (i : J ⟶ K) (f : K ⟶ C) :
    ((MonoidalClosed.pre i).app C).app _ (Named f) = Named (i ≫ f) := by
  have h : SSet.const (X := Bridge.point) (Named f) ≫ (MonoidalClosed.pre i).app C =
      SSet.const (Named (i ≫ f)) := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncName,uncName]; rfl
  rw [const_comp] at h
  simpa only [constVertex] using ConcreteCategory.congr_hom
    (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

lemma restrictDiag (i : J ⟶ K) (C : SSet.{u+1}) :
    Mot.diagonal K C ≫ (MonoidalClosed.pre i).app C = Mot.diagonal J C := by
  apply uncurry_injective
  rw [uncurry_pre_app,Mot.diagonal,Mot.diagonal,uncurry_curry,uncurry_curry]; rfl


open MotCompact.Sections

/-- Assemble the two relative extensions on the original cocones. -/
lemma transfer : Transfer.{u} := by
  intro C J K B W _ i o l uK m P Q f c d s h α hc hd hh sa sb p q D k z b
  obtain ⟨c',ic,ca,cb⟩ := rebase (i ≫ f) c hc
  obtain ⟨d',id',da,db⟩ := rebase f d hd
  obtain ⟨v,v₂,v₀,v₁⟩ := p
  obtain ⟨w,w₂,w₀,w₁⟩ := q
  obtain ⟨r,hr⟩ := rollArrow α
  obtain ⟨t,ht⟩ := rollTri v
  obtain ⟨u,hu⟩ := rollTri w
  let L : Setup C (Mapping K C) (Mapping J C) :=
    { F := Mot.diagonal K C
      G := Mot.diagonal J C
      R := (MonoidalClosed.pre i).app C
      eq := restrictDiag i C
      f := Named f
      y := Named (i ≫ f)
      fy := restrictName i f
      c := c'
      d := d'
      p := Named (leftBranch ≫ s)
      q := Named (zeroBranch ≫ s)
      z := (tgt C).app _ (Named (zeroBranch ≫ s))
      ps := sa.trans ca.symm
      pt := sb.trans da.symm
      qs := (common s).trans (sa.trans ca.symm)
      qt := rfl
      α := r
      t := t
      u := u
      tFace := by
        intro T
        constructor <;> apply swapInj
        · rw [swapFace,ht,Category.assoc,v₂,cb,swapBar]
        · rw [swapFace,ht,Category.assoc,v₀,swapDiag,comp_const,comp_const]
        · rw [swapFace,ht,Category.assoc,v₁,db,swapPre,swapBar]; rfl
      uFace := by
        intro T
        constructor <;> apply swapInj
        · rw [swapFace,hu,Category.assoc,w₂,cb,swapBar]
        · rw [swapFace,hu,Category.assoc,w₀,swapDiag,comp_const,comp_const]
        · rw [swapFace,hu,Category.assoc,w₁,hr] }
  let A : Attachment L B D :=
    ⟨i,o,l,uK,m,P,Q,rfl,rfl,rfl,congrArg Named k.symm,z,α,b,fun {T} => hr T⟩
  exact calculate L ic id' s rfl rfl D A h hh
end Finish
end Assembly
end GeoVolumeTwo.Mot.Based.Expansion

namespace GeoVolumeTwo.Mot.Based
theorem spanExpansion : Expected.spanExpansion.{u} :=
  Expansion.ofTransfer Expansion.Assembly.transfer
end GeoVolumeTwo.Mot.Based
