import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockProductDistribution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedSmash
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border MotKan SSet
open Mot.MappingUniversal.Square
open private compareLocal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A C D T J : SSet.{u+1}}

private lemma identitySource [A.Quasicategory] {R : C ⟶ A} (a b : Vertex (Frame 1 R))
    (ha : Frame.line.app _ a = frozen Δ[1] (R.app _ (Frame.tip.app _ a))) :
    Border.Local Frame.tip a b := by
  intro T U e d s t l r w
  let W := e ≫ act Frame.line
  have ws : W ≫ src (Arr A) = SSet.const (Frame.line.app _ a) := by
    unfold W; rw [src,ev,s,SSet.const_comp]
  have wt : W ≫ tgt (Arr A) = SSet.const (Frame.line.app _ b) := by
    unfold W; rw [tgt,ev,t,SSet.const_comp]
  have wl : W ≫ act (src A) = U.ι ≫ d ≫ act R := by
    rw [← Category.assoc,← w]; exact (Frame.arrowSides e).2
  let m := SSet.const (X := T) (Frame.line.app _ a)
  let n := SSet.const (X := T) (Frame.line.app _ b)
  have ends (z : Vertex (Frame 1 R)) :
      SSet.const (X := T) (Frame.line.app _ z) ≫ tgt A = SSet.const (Frame.proj.app _ z) ∧
      SSet.const (X := T) (Frame.line.app _ z) ≫ src A = SSet.const (Frame.tip.app _ z) ≫ R := by
    have h := Frame.sides (SSet.const (X := T) z)
    simp only [SSet.const_comp] at h ⊢
    exact h
  have good : Good ((Pointwise.flip T A 1).symm m) := by
    have eq : m = still (𝟙 T) ≫ act (SSet.const (R.app _ (Frame.tip.app _ a))) := by
      unfold m
      rw [ha]
      apply uncurry_injective
      rw [frozenEq,act,uncurry_natural_right,SSet.comp_const]
    rw [eq]
    exact fixedGood _ _
  obtain ⟨v,v₂,v₀,iv⟩ := liftSpine U.ι (d ≫ act R) n (tri W 1)
    (by rw [tgt,ev,r]; exact (ends b).2.symm)
    ((left W).trans wl) (by rw [top,wt,SSet.comp_const])
  obtain ⟨u,u₂,u₁,iu⟩ := liftLeft U.ι m (v ≫ edgeRestriction A 1) (tri W 0)
    (by rw [(faceEnds v).1,v₂,src,ev,l]; exact (ends a).2) good
    (by rw [bottom,ws,SSet.comp_const]) (by rw [← Category.assoc,iv,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v u₁
  have iz : U.ι ≫ z = W := by
    apply Square.ext <;> rw [triPre]
    · rw [j,iu]
    · rw [k,iv]
  obtain ⟨g,gp,gt,gl⟩ := Frame.arrowMake 1 R (z ≫ act (tgt A)) d z rfl
    (by change z ≫ act (src A) = _; rw [← left,k,v₂])
  have endG (i : Fin 2) (x : Vertex (Frame 1 R))
      (hd : d ≫ evalAt C 1 i = SSet.const (Frame.tip.app _ x))
      (hz : z ≫ evalAt (Arr A) 1 i = SSet.const (Frame.line.app _ x)) :
      g ≫ evalAt _ 1 i = SSet.const x := by
    apply Frame.ext
    · rw [← ev,gp,ev,hz,(ends x).1,SSet.const_comp]
    · rw [← ev,gt,hd,SSet.const_comp]
    · rw [← ev,gl,hz,SSet.const_comp]
  refine ⟨g,endG 0 a l (by rw [← bottom,j,u₂]),endG 1 b r (by rw [← top,k,v₀]),?_,gt⟩
  apply Frame.arrowExt
  · rw [Category.assoc,gp,← Category.assoc,iz]; exact (Frame.arrowSides e).1
  · rw [Category.assoc,gt,w]
  · rw [Category.assoc,gl,iz]

private lemma composeOver (p : A ⟶ C) [InnerFibration p] (a b : T ⟶ Arr A)
    (g : T ⟶ Arr C) (w : a ≫ tgt A = b ≫ src A)
    (l : a ≫ act p = still (g ≫ src C)) (r : b ≫ act p = g) :
    ∃ v : T ⟶ Tri A, v ≫ edgeRestriction A 2 = a ∧ v ≫ edgeRestriction A 0 = b ∧
      (v ≫ edgeRestriction A 1) ≫ act p = g := by
  have h₂ : deg 0 g ≫ edgeRestriction C 2 = still (g ≫ src C) := by
    rw [MotMappingExistence.degOther 0 g 2 (.inl ⟨rfl,rfl⟩)]
    rfl
  obtain ⟨t,u,v,s⟩ := lift21 ((ihom T).map p) ((Pointwise.flip T C 2).symm (deg 0 g))
    ((Pointwise.flip T A 1).symm b) ((Pointwise.flip T A 1).symm a)
    ((endpoint_iff a b 0 1).mpr w).symm
    (by rw [← flip_map,face_flip,r,degId 0 g 0 (.inl rfl)])
    (by rw [← flip_map,face_flip,l,h₂])
  refine ⟨Pointwise.flip T A 2 t,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,v]
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply,u]
  · apply (Pointwise.flip _ _ 1).symm.injective
    rw [flip_map,← face_flip,Equiv.symm_apply_apply,δ_naturality_apply,s,face_flip,
      degId 0 g 1 (.inr rfl)]


/-- Assemble terminal objects in the comma categories, then lift the identity
arrows to obtain a natural unit for the chosen right adjoint. -/
theorem rightAdjointOfTerminal [A.Quasicategory] [C.Quasicategory] (L : A ⟶ C)
    (h : ∀ y : Vertex C, ∃ c : Vertex (paths L (SSet.const y)), Terminal c) :
    ∃ R, Adj L R := by
  have := Frame.inner 1 L
  choose v hv hu using fun y => Frame.chooseVertex 1 L y (h y)
  obtain ⟨s,sp,sv⟩ := sectionOfLocal Frame.proj (𝟙 C) v hv
    (fun _ y => Frame.localOfUniversal _ _ (hu y))
  let R := s ≫ Frame.tip
  have loc (y : Vertex C) (a : Vertex (Frame 1 L)) : Border.Local Frame.proj a (s.app _ y) := by
    rw [sv]
    exact Frame.localOfUniversal _ _ (hu y)
  obtain ⟨i,ip,it,il⟩ := Frame.make 1 L L (𝟙 A) (still L) (stillEnd L 1)
    (by rw [Category.id_comp]; exact stillEnd L 0)
  have tip (x : Vertex A) (b : Vertex (Frame 1 L)) : Border.Local Frame.tip (i.app _ x) b := by
    apply identitySource
    have ix : Frame.tip.app _ (i.app _ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app it _) x
    rw [ix,← stillVertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app il _) x
  obtain ⟨d,ds,dt,dp,_⟩ := relArrowSub Frame.proj i (L ≫ s)
    (by rw [ip,Category.assoc,sp,Category.comp_id])
    (fun _ y => loc (L.app _ y) _) ⊥ (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _)
  rw [ip] at dp
  let η := d ≫ act Frame.tip
  have hs : η ≫ src A = 𝟙 A := by unfold η; rw [src,ev,ds,it]
  have ht : η ≫ tgt A = L ≫ R := by unfold η; rw [tgt,ev,dt,Category.assoc]
  obtain ⟨z,zp,zt,zl⟩ := Frame.make 0 R (𝟙 A) L η hs ht
  refine ⟨R,η,hs,ht,fun x => ?_⟩
  have aux (a : Vertex (Frame 0 R)) (b : Vertex A) (h : Frame.proj.app _ a = b) :
      ∃ c : Vertex (paths (SSet.const b) R), foot c = Frame.tip.app _ a ∧ bar c = Frame.line.app _ a := by
    subst b
    exact ⟨Frame.pin a,rfl,rfl⟩
  obtain ⟨c,hc,hd⟩ := aux (z.app _ x) x (ConcreteCategory.congr_hom (NatTrans.congr_app zp _) x)
  have e : foot c = L.app _ x := hc.trans (ConcreteCategory.congr_hom (NatTrans.congr_app zt _) x)
  have r : bar c = η.app _ x := hd.trans (ConcreteCategory.congr_hom (NatTrans.congr_app zl _) x)
  refine ⟨c,e,r,MotMappingExistence.initialOfComparison x R c ?_⟩
  intro y
  unfold MappingUniversal.inc fiberAt
  rw [MappingUniversal.constVertex,e,r]
  let g := forgetEndpoints (L.app _ x) y
  have gs : g ≫ src C = SSet.const (L.app _ x) := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (L.app _ x) y))).1
  have gt : g ≫ tgt C = SSet.const y := by
    simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace (L.app _ x) y))).2
  obtain ⟨w,l₁,l₂,l₃⟩ := composeOver Frame.proj (SSet.const (d.app _ x)) (g ≫ act s) g
    (by rw [src,ev,show g ≫ evalAt C 1 0 = _ from gs,← SSet.const_comp x d,
            Category.assoc _ d,dt,← Category.assoc,SSet.const_comp x L])
    (by rw [← SSet.const_comp,Category.assoc,dp,stillPre,gs,SSet.const_comp])
    (by rw [actComp,sp,act,CategoryTheory.Functor.map_id,Category.comp_id])
  obtain ⟨m,wm,hm⟩ := compareLocal (loc y (i.app _ x)) (tip x _)
    (L.app _ x) y (ConcreteCategory.congr_hom (NatTrans.congr_app ip _) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app sp _) y)
    x (R.app _ y) (ConcreteCategory.congr_hom (NatTrans.congr_app it _) x) rfl
    (w ≫ edgeRestriction _ 1)
    (by rw [(faceEnds w).1,l₁,← SSet.const_comp,Category.assoc,ds,SSet.const_comp])
    (by rw [(faceEnds w).2.1,l₂,tgt,ev,show g ≫ evalAt C 1 1 = _ from gt,SSet.const_comp]) l₃
  exact ⟨m,w ≫ (ihom Δ[2]).map Frame.tip,wm,by rw [MotYonedaFree.Transport.postFace,l₁,SSet.const_comp]; rfl,
    by rw [MotYonedaFree.Transport.postFace,l₂,actComp],by rw [MotYonedaFree.Transport.postFace]; exact hm⟩

open Products

theorem productOfLimits [C.Quasicategory] (h : ∀ f : bd ⟶ C, ∃ c, IsLimit f c) :
    ∃ p, Adj (dup C) p := by
  have : (C ⊗ C).Quasicategory := productQuasi
  apply rightAdjointOfTerminal
  intro z
  obtain ⟨f,hf⟩ := MotPointedSmash.namedOnto ((pairing C).app _ z)
  obtain ⟨c,hc⟩ := h f
  exact ⟨_,MotSmashLocalizedProducts.terminalIso
    (inv (MotSmashLocalizedProducts.coneOf hf.symm)) c hc⟩

open Mot.MappingCore
open Family
open MotPointedTests.Transport (valueGood pinIff)

private lemma detectTip [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (hj : Small.{u} J.N) (b : A ⟶ Total 0 J C)
    (h : ∀ x : Vertex A, MotMappingPointwise.Universal 0 (Frame.pin (b.app _ x)))
    (a : A _⦋1⦌) (ha : Good ((b ≫ Frame.proj).app _ a)) :
    Good ((b ≫ Frame.tip).app _ a) := by
  have : (Mapping J C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := Frame.inner 0 (diagonal J C)
  let P (x : Vertex (Total 0 J C)) := MotMappingPointwise.Universal 0 (Frame.pin x)
  have choices (x : Vertex (Mapping J C)) : ∃ d : Vertex (Total 0 J C),
      Frame.proj.app _ d = x ∧ P d := by
    apply Frame.chooseVertex
    obtain ⟨f,rfl⟩ := MotPointedSmash.namedOnto x
    rw [constName]
    exact hc J hj f
  choose v hv hu using choices
  have tr := MotYonedaFree.localTrivial Frame.proj P v hv hu
    (fun x y hx _ => Frame.localOfUniversal x y hx)
  obtain ⟨r,e,_⟩ := MotYonedaFree.categoricalOfTrivial _ tr
  let t := MotYonedaFree.intoPart (P := P) b h
  have w := (valueGood e (t.app _ a)).mp (good_map r ha)
  exact good_map ((MotYonedaFree.fullPart _ P).ι ≫ Frame.tip) w

private lemma firstVariable [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (p : A ⊗ A ⟶ C)
    (hp : ∀ x : Vertex A, Relations.Preserves.{u+1,u} (lift (𝟙 A) (SSet.const x) ≫ p))
    (a : A _⦋1⦌) (hj : Small.{u} J.N) (f : J ⟶ A) (c : Vertex (cocones f))
    (hc' : IsColimit f c)
    (h : ∀ j : Vertex J, Good ((lift (SSet.const (f.app _ j)) (𝟙 A) ≫ p).app _ a)) :
    Good ((lift (SSet.const (apex f c)) (𝟙 A) ≫ p).app _ a) := by
  let q := curry ((β_ A A).hom ≫ p)
  let d := (mapCocone f q).app _ c
  obtain ⟨b,hb⟩ := Family.rep (i := 0) (f := f ≫ q) d
  have tip : b ≫ Frame.tip = lift (SSet.const (apex f c)) (𝟙 A) ≫ p := by
    apply (cancel_epi (ρ_ A).hom).mp
    rw [← Category.assoc]
    have w := hb.witness.obj
    rw [SSet.const_comp] at w
    refine w.trans ?_
    change uncurry (SSet.const (X := pt) (q.app _ (apex f c))) = _
    rw [← SSet.const_comp,uncurry_natural_left]
    unfold q
    rw [uncurry_curry]
    rfl
  rw [← tip]
  apply detectTip hc hj b _ a
  · rw [hb.base]
    apply Pointwise.detect
    intro j
    have eq : Family.turn (f ≫ q) ≫ evaluate C j = lift (SSet.const (f.app _ j)) (𝟙 A) ≫ p := by
      rw [← atK,Family.turn,uncurry_curry,uncurry_natural_left]
      unfold q
      rw [uncurry_curry]
      rw [← SSet.const_comp j f]; rfl
    change Good ((Family.turn (f ≫ q) ≫ evaluate C j).app _ a)
    rw [eq]
    exact h j
  · intro x
    rw [pinIff hb]
    change IsColimit _ ((mapCocone (f ≫ q) (evaluate C x)).app _ ((mapCocone f q).app _ c))
    rw [MotPointedTests.mapTwice]
    change IsColimit (f ≫ q ≫ evaluate C x) ((mapCocone f (q ≫ evaluate C x)).app _ c)
    have eq : q ≫ evaluate C x = lift (𝟙 A) (SSet.const x) ≫ p := by
      rw [← atK]
      unfold q
      rw [uncurry_curry]; rfl
    rw [eq]
    exact (imageCocone_iff _ _ _).mp (hp x _ hj f c hc')

open Motivic Relations
variable {k : Type u} [Field k]

/-- Apply the two universal properties successively. Inversion of the
represented projections passes to the intermediate factor. -/
private lemma inverted (M : Model k) (F : P k ⟶ H M)
    (pres : Preserves.{u+1,u} F)
    (invF : Inverts ((maps M.empty ∪ maps M.squares) ∪ projections M.j) F)
    (a : Relations.Arrow (P k)) (ha : Good ((localization M).app _ a)) :
    Good (F.app _ a) := by
  have : (H M).Quasicategory := MotLocal.quasi M.line.generated.1
  obtain ⟨G,hG,e⟩ := (M.nis.universal (H M)).2.1 F pres
    (fun b hb => invF b (.inl hb))
  have g : Inverts (projections (M.j ≫ M.nis.L)) G := by
    rintro _ ⟨b,hb,rfl⟩
    exact (valueGood e (M.j.app _ b)).mpr (invF _ (.inr ⟨b,hb,rfl⟩))
  obtain ⟨Q,_,w⟩ := (M.line.universal (H M)).2.1 G hG g
  exact (valueGood e a).mp ((valueGood w (M.nis.L.app _ a)).mp (good_map Q ha))

open MotYonedaFree.Transport (canonicalDensity objects)

/-- Inversion for fixed representables extends over their canonical
presentations, since colimits are preserved in the other variable. -/
private lemma extendInversion (M : Model k) (p : P k ⊗ P k ⟶ P k)
    (hs : Separate p)
    (tests : ∀ b : Vertex (B k),
      Inverts ((maps M.empty ∪ maps M.squares) ∪ projections M.j)
        (lift (SSet.const (M.j.app _ b)) (𝟙 _) ≫ p ≫ localization M))
    (x : Vertex (P k)) (a : Relations.Arrow (P k)) (ha : Good ((localization M).app _ a)) :
    Good ((lift (SSet.const x) (𝟙 _) ≫ p ≫ localization M).app _ a) := by
  have : (P k).Quasicategory := MotLocal.quasi M.ambient.1
  have : (H M).Quasicategory := MotLocal.quasi M.line.generated.1
  have hl : Preserves.{u+1,u} (localization M) :=
    Generation.preservesComp M.nis.preserves M.line.preserves
  have hd : Yoneda.dense.{u,u+1} M.j :=
    MotYoneda.density (B k) (Generation.siteSmall k) M.j M.yoneda M.faithful
  obtain ⟨c,hx,_,hc⟩ := canonicalDensity hd x
  have u := firstVariable M.line.generated.1.2 (p ≫ localization M)
    (fun z => by rw [← Category.assoc]; exact Generation.preservesComp (hs z).2 hl) a
    (MotYoneda.smallComma (Generation.siteSmall k) M.j x) (objects M.j x ≫ M.j) c hc
    (fun j => inverted M _ (Generation.preservesComp (hs (M.j.app _ ((objects M.j x).app _ j))).1 hl)
      (tests ((objects M.j x).app _ j)) a ha)
  change apex _ c = x at hx
  rwa [hx] at u

theorem productStable (M : Model k) {p : P k ⊗ P k ⟶ P k}
    (hp : Adj (dup _) p) (hs : Separate p) : Stable (localization M) p := by
  have tests := MotPointedTests.productTests M p hp hs
  let q := lift (snd (P k) (P k)) (fst _ _) ≫ p
  have hq : Separate q := by
    intro x
    unfold q
    simpa only [comp_lift_assoc,lift_snd,lift_fst] using And.intro (hs x).2 (hs x).1
  intro x a ha
  have hg : Good ((localization M).app _ a) := ha a rfl
  constructor
  · rintro b (rfl : b = a)
    exact extendInversion M p hs (fun z => (tests z).1) _ _ hg
  · have g := extendInversion M q hq (by
      intro z
      unfold q
      rw [Category.assoc,comp_lift_assoc,lift_snd,lift_fst]
      exact (tests z).2) x a hg
    unfold q at g
    rw [Category.assoc,comp_lift_assoc,lift_snd,lift_fst] at g
    rintro b (rfl : b = a)
    exact g

private lemma compositeCounit (M : Model k) :
    NaturallyEquivalent (inclusion M ≫ localization M) (𝟙 (H M)) := by
  have : (P k).Quasicategory := MotLocal.quasi M.ambient.1
  have : M.nis.D.Quasicategory := MotLocal.quasi M.nis.generated.1
  have : M.line.D.Quasicategory := MotLocal.quasi M.line.generated.1
  have e := Transfer.counit (Generation.adjunction M.nis.full M.nis.unit)
    (Generation.fullFaithful M.nis.full)
  have w := MotYonedaFree.whisker e M.line.R M.line.L
  rw [Category.id_comp] at w
  have v := Transfer.counit (Generation.adjunction M.line.full M.line.unit)
    (Generation.fullFaithful M.line.full)
  exact ⟨w.some ≪≫ v.some⟩

private lemma productFamilyOfAdj [C.Quasicategory] {p : C ⊗ C ⟶ C}
    (hp : Adj (dup C) p) (a b : T ⟶ C) :
    ProductFamily a b (lift a b ≫ p) :=
  productWith p hp (𝟙 _) (Category.comp_id _) a b _ (Category.comp_id _)

/-- Compare the two product families after precomposition with localization.
Its fully faithful right adjoint lets us detect colimit preservation there. -/
theorem localizedDistribution [A.Quasicategory] [C.Quasicategory]
    (ha : HasSmallColimits.{u+1,u} A)
    {L : A ⟶ C} {R : C ⟶ A} (w : NaturallyEquivalent (R ≫ L) (𝟙 C))
    (hl : Preserves.{u+1,u} L)
    (carry : ∀ (g : bd ⟶ A) c, IsLimit g c →
      ∃ d, MappingPointwise.imageCone L g c d ∧ IsLimit _ d)
    {p : A ⊗ A ⟶ A} (hp : Adj (dup A) p) (hs : Separate p)
    {q : C ⊗ C ⟶ C} (hq : Adj (dup C) q) : Separate q := by
  intro x
  let a := R.app _ x
  have i := MotPointedTests.Transport.atObject w x
  constructor
  · apply Transfer.transport (Transfer.changeLeft q i)
    apply Transfer.cancel ha w hl
    rw [comp_lift_assoc,comp_const,Category.comp_id]
    have b := MotSmashRawCalculation.productImage
      (productFamilyOfAdj hp (SSet.const a) (𝟙 A)) L carry
    rw [SSet.const_comp,Category.id_comp] at b
    exact ProductFamily.transfer b (productFamilyOfAdj hq _ _)
      (Generation.preservesComp (hs a).1 hl)
  · apply Transfer.transport (Transfer.changeRight q i)
    apply Transfer.cancel ha w hl
    rw [comp_lift_assoc,comp_const,Category.comp_id]
    have b := MotSmashRawCalculation.productImage
      (productFamilyOfAdj hp (𝟙 A) (SSet.const a)) L carry
    rw [SSet.const_comp,Category.id_comp] at b
    exact ProductFamily.transfer b (productFamilyOfAdj hq _ _)
      (Generation.preservesComp (hs a).2 hl)

theorem unpointedDistribution (M : Model k) :
    ∃ p, Adj (dup (H M)) p ∧ Separate p := by
  have : (P k).Quasicategory := MotLocal.quasi M.ambient.1
  have : (H M).Quasicategory := MotLocal.quasi M.line.generated.1
  obtain ⟨p,hp⟩ := productOfLimits
    (MotPointedSmash.UnderLimits.rawLimits bd (by infer_instance) k)
  have hs := productSeparate M p hp
  obtain ⟨limits,carry⟩ := localizedProducts M p hp hs (productStable M hp hs)
  obtain ⟨q,hq⟩ := productOfLimits limits
  exact ⟨q,hq,localizedDistribution M.ambient.1.2 (compositeCounit M)
    (Generation.preservesComp M.nis.preserves M.line.preserves) carry hp hs hq⟩

theorem productDistribution : Expected.productDistribution.{u} := by
  intro k _ M t _ _ y _ L R _ _ _ _ F _ sm _ _
  exact unpointedDistribution M

end GeoVolumeTwo.Mot.Based.Blocks
