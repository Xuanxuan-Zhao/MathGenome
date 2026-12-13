import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedSmash
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashLocalizedProducts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashRawCalculation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashColimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashFree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashTransfer

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedGeneration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashLocalizedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashRawCalculation
/-!
# Smash products before and after motivic localization

The quotient span lives in the functor category on two variables. Its two
edges are chosen together so that the cross terms factor through the same
map to zero. The binary universal properties identify the legs up to
isomorphism in the homotopy category. Gluing squares along the common
vertex then compares the coherent spans and hence their colimits.

To carry products through the pointed localization, we show that forgetting
the pointing detects limits. The proof lifts arrows of cones with a fixed
source and extends compatible pointings over an underlying limit cone.
The final comparison evaluates the descended smash on the same pair of
representables as the unpointed product formula.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotPointedSmash
open Mot Mot.Based Mot.Motivic SSet.HomotopyCategory
variable {C : SSet.{u+1}}

lemma glue {w p z : Vertex C} (a : SSet.Edge w p) (b : SSet.Edge w z) :
    ∃ f : Span ⟶ C, SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge ∧
      SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge := by
  obtain ⟨f,h,k⟩ := SSet.horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm a.edge)
    (SSet.yonedaEquiv.symm b.edge) (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm,a.src_eq,b.src_eq])
  exact ⟨f,SSet.yonedaEquiv.eq_symm_apply.mp h,
    SSet.yonedaEquiv.eq_symm_apply.mp k⟩

open Limits in
lemma quotient [C.Quasicategory] (x y z : Vertex C)
    [HasBinaryCoproduct (mk x) (mk y)] [HasBinaryProduct (mk x) (mk y)]
    (xz : mk x ⟶ mk z) (yz : mk y ⟶ mk z) (zx : mk z ⟶ mk x) (zy : mk z ⟶ mk y)
    (col : ∀ f : Span ⟶ C, ∃ c, Mot.IsColimit f c) :
    ∃ s, QuotientDiagram x y z s := by
  obtain ⟨b,hb⟩ := MotMappingCore.Pointwise.representative (coprod.desc xz yz)
  obtain ⟨a,ha⟩ := MotMappingCore.Pointwise.representative
    (coprod.desc (prod.lift (𝟙 (mk x)) (xz ≫ zy)) (prod.lift (yz ≫ zx) (𝟙 (mk y))))
  obtain ⟨f,h,k⟩ := glue a b
  obtain ⟨c,hc⟩ := col f
  refine ⟨apex f c, objEquiv (mk x ⨿ mk y), objEquiv (mk x ⨯ mk y),
    coprod.inl,coprod.inr,prod.fst,prod.snd,?_,?_,a,b,f,c,?_,?_,⟨zx,zy,?_,?_⟩,h,k,hc,⟨Iso.refl _⟩⟩
  · intro q l r
    exact ⟨coprod.desc l r,⟨coprod.inl_desc _ _,coprod.inr_desc _ _⟩,
      fun g hg => coprod.hom_ext (hg.1.trans (coprod.inl_desc _ _).symm)
        (hg.2.trans (coprod.inr_desc _ _).symm)⟩
  · intro q l r
    exact ⟨prod.lift l r,⟨prod.lift_fst _ _,prod.lift_snd _ _⟩,
      fun g hg => prod.hom_ext (hg.1.trans (prod.lift_fst _ _).symm)
        (hg.2.trans (prod.lift_snd _ _).symm)⟩
  all_goals erw [ha, ← Category.assoc]
  · erw [coprod.inl_desc,prod.lift_fst]
  · erw [coprod.inr_desc,prod.lift_snd]
  · erw [coprod.inl_desc,prod.lift_snd,hb,← Category.assoc,coprod.inl_desc]
  · erw [coprod.inr_desc,prod.lift_fst,hb,← Category.assoc,coprod.inr_desc]

open MotMappingCore Pointwise Comparison Mot.MappingUniversal SSet
lemma arrowHom {K : SSet.{u+1}} {f g : K ⟶ C}
    (e : K ⟶ Arr C) (s : e ≫ src C = f) (t : e ≫ tgt C = g) :
    Nonempty (mk (Named f) ⟶ mk (Named g)) := by
  have z (a : K ⟶ C) : flip K C 0 (Named a) = a ≫ diagonal Δ[0] C := by
    rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  exact ⟨homMk (Edge.mk ((flip K C 1).symm e)
    (by apply (flip K C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) s)
    (by apply (flip K C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) t))⟩

open MotSite AlgebraicGeometry
lemma formula (rep : MotPointedTests.Expected.representedProduct.{u})
    {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k)
    (hp : Adj (lift (𝟙 _) (𝟙 _)) p) (G : P k ⟶ C) (sm : C ⊗ C ⟶ C)
    (h : ∀ a b : Vertex (P k), Nonempty
      (mk (sm.app _ (G.app _ a, G.app _ b)) ≅ mk (G.app _ (p.app _ (a,b))))) :
    ProductFormula (M.j ≫ G) sm := by
  intro X Y
  obtain ⟨Z,hZ,⟨i⟩⟩ := rep M p hp X Y
  obtain ⟨e⟩ := h (M.j.app _ (nerveEquiv.symm X)) (M.j.app _ (nerveEquiv.symm Y))
  exact ⟨Z,hZ,⟨e ≪≫ (SSet.mapHomotopyCategory G).mapIso i⟩⟩

lemma namedOnto {K : SSet.{u+1}} (s : Vertex (Mapping K C)) : ∃ f, Named f = s := by
  refine ⟨(ρ_ K).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) s),?_⟩
  unfold Named name
  rw [Iso.hom_inv_id_assoc,curry_uncurry]
  exact constVertex _ _

lemma spanColimits [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (K : SSet.{u+1}) (f : Span ⟶ Mapping K C) : ∃ c, IsColimit f c := by
  have hs : Small.{u} Span.{u}.N := by infer_instance
  obtain ⟨c,h,_⟩ := MotMappingPointwise.Family.jointOfFamily 0 f (hc _ hs)
  exact ⟨c,h⟩

section ConstantDiagrams
open MotMappingPointwise MotMappingPointwise.Border MotMappingPointwise.Family
variable {T K : SSet.{u+1}}

lemma crossEnd (e : T ⟶ Arr (Mapping K C)) (i : Fin 2) :
    cross e ≫ evalAt C 1 i = uncurry (e ≫ evalAt _ 1 i) := by
  rw [← end_uncurry,← end_uncurry,cross,uncurry_curry,uncurry_natural_left]; rfl

lemma endIff (e : T ⟶ Arr (Mapping K C)) (i : Fin 2) (f : K ⟶ C) :
    cross e ≫ evalAt C 1 i = fst _ _ ≫ f ↔ e ≫ evalAt _ 1 i = SSet.const (Named f) := by
  have h : uncurry (SSet.const (X := T) (Named f)) = fst _ _ ≫ f := by
    rw [constName,uncurry_natural_left,name,uncurry_curry]; rfl
  rw [crossEnd,← h,uncurry_injective.eq_iff]

lemma allContractible [C.Quasicategory] (f g : K ⟶ C)
    (h : ∀ x y : Vertex K, Contractible (mappingSpace (f.app _ x) (g.app _ y))) :
    Contractible (mappingSpace (Named f) (Named g)) := by
  have := unitKan.{u+1}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have loc (x y : Vertex K) : Local (toUnit C) (f.app _ x) (g.app _ y) := by
    intro T U a b s t _ _ _
    let M := mappingSpace (f.app _ x) (g.app _ y)
    have ht : Kan.Trivial (toUnit M) := by
      apply (MotKan.boundary _).mp
      intro n
      constructor
      intro i j _
      obtain ⟨d,hd⟩ := h x y n i
      exact ⟨⟨d,hd,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
    have : HasLiftingProperty U.ι (toUnit M) := ht _ (show Mono U.ι by infer_instance)
    have sq : CommSq (restrictTo a s t) U.ι (toUnit M) (toUnit T) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    exact ⟨_,(MappingUniversal.mem sq.lift).1,(MappingUniversal.mem sq.lift).2,
      by rw [← Category.assoc,sq.fac_left]; rfl,
      uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩
  intro n a
  let j := ∂Δ[n].ι
  have : Mono (K ◁ j) := (tensorLeft K).map_mono j
  let d := a ≫ forgetEndpoints _ _
  obtain ⟨s,t⟩ := MappingUniversal.mem a
  obtain ⟨q,l,r,_,hq⟩ := relArrow (toUnit C) (fst K Δ[n] ≫ f) (fst K Δ[n] ≫ g)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (fun x y => loc x.1 y.1)
    (K ◁ j) (cross d) ((endIff d 0 f).mpr s) ((endIff d 1 g).mpr t)
    (uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _))
  obtain ⟨e,rfl⟩ := crossSurj q
  refine ⟨restrictTo e ((endIff e 0 f).mp l) ((endIff e 1 g).mp r),mapExt ?_⟩
  change j ≫ e = d
  exact crossInj ((crossPre _ _).trans hq)

lemma constantInitial [C.Quasicategory] (K : SSet.{u+1}) {x : Vertex C} (h : Initial x) :
    Initial (Named (SSet.const (X := K) x)) := by
  intro b
  obtain ⟨f,rfl⟩ := namedOnto b
  exact allContractible _ _ (by intro i j; rw [constVertex]; exact h _)

lemma constantTerminal [C.Quasicategory] (K : SSet.{u+1}) {x : Vertex C} (h : Terminal x) :
    Terminal (Named (SSet.const (X := K) x)) := by
  intro b
  obtain ⟨f,rfl⟩ := namedOnto b
  exact allContractible _ _ (by intro i j; rw [constVertex]; exact h _)

end ConstantDiagrams

lemma homOfContractible [C.Quasicategory] {K : SSet.{u+1}} (f g : K ⟶ C)
    (h : ∀ x y : Vertex K, Contractible (mappingSpace (f.app _ x) (g.app _ y))) :
    Nonempty (mk (Named f) ⟶ mk (Named g)) := by
  obtain ⟨d,_⟩ := MotMappingPointwise.obtainArrow (allContractible f g h)
  exact ⟨homMk (MotMappingPointwise.edgeOf _ (MappingUniversal.mem d).1 (MappingUniversal.mem d).2)⟩

open Limits in
theorem existsSmash [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C)
    (z : Vertex C) (hi : Initial z) (ht : Terminal z)
    [HasBinaryCoproduct (mk (Named (fst C C))) (mk (Named (snd C C)))]
    [HasBinaryProduct (mk (Named (fst C C))) (mk (Named (snd C C)))] :
    ∃ sm : C ⊗ C ⟶ C, Smash sm := by
  have := MotMappingCore.exponentials.2 (C ⊗ C) C
  have into (f : C ⊗ C ⟶ C) := homOfContractible f (SSet.const z)
    (by intro x y; rw [constVertex]; exact ht _)
  have out (f : C ⊗ C ⟶ C) := homOfContractible (SSet.const z) f
    (by intro x y; rw [constVertex]; exact hi _)
  obtain ⟨s,h⟩ := quotient (Named (fst C C)) (Named (snd C C)) (Named (SSet.const z))
    (into _).some (into _).some (out _).some (out _).some (spanColimits hc _)
  obtain ⟨sm,rfl⟩ := namedOnto s
  exact ⟨sm,z,hi,ht,h⟩


lemma onIso {K : SSet.{u+1}} (p : K ⟶ C) {x y : Vertex K} (i : mk x ≅ mk y) :
    Nonempty (mk (p.app _ x) ≅ mk (p.app _ y)) := ⟨(SSet.mapHomotopyCategory p).mapIso i⟩

set_option maxHeartbeats 600000 in
lemma atVertex {K : SSet.{u+1}} {f g : K ⟶ C} (h : NaturallyEquivalent f g) (x : Vertex K) :
    Nonempty (mk (f.app _ x) ≅ mk (g.app _ x)) := by
  have ev (a : K ⟶ C) : (MappingCore.evaluate C x).app _ (Named a) = a.app _ x := by
    have w : name a ≫ MappingCore.evaluate C x = SSet.const x ≫ a := by
      change lift (SSet.const x) (𝟙 (𝟙_ SSet)) ≫ uncurry (name a) = _
      rw [name,uncurry_curry]
      rfl
    simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) PUnit.unit
  rw [← ev f,← ev g]
  exact onIso (MappingCore.evaluate C x) h.some

lemma pairIso (sm : C ⊗ C ⟶ C) {a b c d : Vertex C} (i : mk a ≅ mk b) (j : mk c ≅ mk d) :
    Nonempty (mk (sm.app _ (a,c)) ≅ mk (sm.app _ (b,d))) := by
  have l := (SSet.mapHomotopyCategory (lift (𝟙 C) (SSet.const c) ≫ sm)).mapIso i
  change mk (sm.app _ (a,(SSet.const c).app _ a)) ≅ mk (sm.app _ (b,(SSet.const c).app _ b)) at l
  rw [constVertex,constVertex] at l
  have r := (SSet.mapHomotopyCategory (lift (SSet.const b) (𝟙 C) ≫ sm)).mapIso j
  change mk (sm.app _ ((SSet.const b).app _ c,c)) ≅ mk (sm.app _ ((SSet.const b).app _ d,d)) at r
  rw [constVertex,constVertex] at r
  exact ⟨l ≪≫ r⟩

lemma descendedFormula (rep : MotPointedTests.Expected.representedProduct.{u})
    {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k)
    (hp : Adj (lift (𝟙 _) (𝟙 _)) p) {A : SSet.{u+1}} (G : P k ⟶ A) (L : A ⟶ C)
    (F : H M ⟶ C) (raw : A ⊗ A ⟶ A) (sm : C ⊗ C ⟶ C)
    (desc : NaturallyEquivalent (raw ≫ L) ((L ⊗ₘ L) ≫ sm))
    (compat : NaturallyEquivalent (G ≫ L) (localization M ≫ F))
    (free : NaturallyEquivalent ((G ⊗ₘ G) ≫ raw) (p ≫ G)) :
    ProductFormula (M.j ≫ localization M ≫ F) sm := by
  apply formula rep M p hp
  intro a b
  obtain ⟨i⟩ := atVertex compat a
  obtain ⟨j⟩ := atVertex compat b
  exact ⟨(pairIso sm i.symm j.symm).some ≪≫
    (atVertex desc (G.app _ a, G.app _ b)).some.symm ≪≫
    (SSet.mapHomotopyCategory L).mapIso (atVertex free (a,b)).some ≪≫
    (atVertex compat (p.app _ (a,b))).some⟩
open MotMappingPointwise.Border
open Mot.MappingUniversal.Square
variable {t : Vertex C}

def origin (t : Vertex C) : Vertex (Under t) := by
  let e := SSet.const (X := 𝟙_ SSet) (frozen Δ[1] t)
  have h (i : Fin 2) : (evalAt C 1 i).app _ (frozen Δ[1] t) = t := by
    have w : e ≫ evalAt C 1 i = SSet.const t := by
      rw [← end_uncurry,show uncurry e = _ from frozenEq _ _ _,comp_const]
    unfold e at w
    rw [const_comp] at w
    simpa only [constVertex] using ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) PUnit.unit
  exact ⟨(t,frozen Δ[1] t),Prod.ext ((constVertex _ _).trans (h 0).symm) (h 1).symm⟩

lemma extendSquare {x y : Vertex (Under t)} {n : ℕ}
    (a : (∂Δ[n] : SSet) ⟶ mappingSpace x y) (q : Δ[n] ⟶ Arr (Arr C))
    (l : q ≫ act (src C) = SSet.const (bar (origin t)))
    (s : q ≫ src (Arr C) = SSet.const (bar x))
    (r : q ≫ tgt (Arr C) = SSet.const (bar y))
    (h : ∂Δ[n].ι ≫ q = (a ≫ forgetEndpoints _ _) ≫ act (sectionMap t)) :
    ∃ b, ∂Δ[n].ι ≫ b = a := by
  let p := q ≫ act (tgt C)
  have u : q ≫ act (src C) = p ≫ act (SSet.const (X := C) t) := by
    rw [l]
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const]
    exact frozenEq Δ[1] _ t
  obtain ⟨v,hv,kv⟩ := bundle (g := 𝟙 C) p q u rfl
  have ps : p ≫ src C = SSet.const (foot x) := by
    unfold p
    rw [src,ev,s,(barEnds x _).2,Category.comp_id]
  have pr : p ≫ tgt C = SSet.const (foot y) := by
    unfold p
    rw [tgt,ev,r,(barEnds y _).2,Category.comp_id]
  have start : v ≫ src _ = SSet.const x := by
    apply over_ext
    · erw [src,← ev,hv,ps,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have stop : v ≫ tgt _ = SSet.const y := by
    apply over_ext
    · erw [tgt,← ev,hv,pr,const_comp]; rfl
    · erw [tgt,← ev,kv,r,const_comp]; rfl
  refine ⟨restrictTo v start stop,mapExt ?_⟩
  change ∂Δ[n].ι ≫ v = a ≫ forgetEndpoints _ _
  apply arrExt
  · rw [Category.assoc,hv,show p = q ≫ act (tgt C) from rfl,← Category.assoc,h]
    exact (arrSides (a ≫ forgetEndpoints _ _)).2
  · rw [Category.assoc,kv,h]

lemma originInitial [C.Quasicategory] (t : Vertex C) : Initial (origin t) := by
  intro y n a
  let d := a ≫ forgetEndpoints _ _
  let w := d ≫ act (sectionMap t)
  let i := ∂Δ[n].ι
  let e := SSet.const (X := Δ[n]) (bar (origin t))
  have fixed {T : SSet.{u+1}} (p : T ⟶ Arr C) :
      p ≫ act (SSet.const (X := C) t) = SSet.const (bar (origin t)) := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const]
    exact (frozenEq Δ[1] T t).symm
  have l : w ≫ src (Arr C) = i ≫ e := by
    unfold w
    rw [src,ev,show d ≫ evalAt _ _ 0 = _ from (MappingUniversal.mem a).1,
      const_comp,show i ≫ e = _ from comp_const _ _]; rfl
  have r : w ≫ tgt (Arr C) = SSet.const (bar y) := by
    unfold w d
    rw [tgt,ev,(MappingUniversal.mem a).2,const_comp]; rfl
  have leftW : w ≫ act (src C) = i ≫ e := by
    refine (arrSides d).1.trans ?_
    rw [fixed,show i ≫ e = _ from comp_const _ _]
  obtain ⟨b,hb,kb,ib⟩ := liftSpine i e (SSet.const (bar y)) (tri w 1)
    (by unfold e; rw [(barEnds _ _).2,(barEnds _ _).1,comp_const]; rfl)
    ((left w).trans leftW) (by rw [top,r,comp_const])
  have good : Good ((Pointwise.flip _ C 1).symm e) := by
    unfold e
    rw [← fixed (SSet.const (X := Δ[n]) (bar y))]
    exact fixedGood _ _
  obtain ⟨b',hb',kb',ib'⟩ := liftLeft i e (b ≫ edgeRestriction C 1) (tri w 0)
    (by rw [(faceEnds b).1,hb]) good ((bottom w).trans l)
    (by rw [← Category.assoc,ib,seam])
  obtain ⟨q,q₀,q₁⟩ := Square.glue b' b kb'
  have iq : i ≫ q = w := Square.ext (by rw [triPre,q₀,ib']) (by rw [triPre,q₁,ib])
  exact extendSquare a q (by rw [← left,q₁,hb]) (by rw [← bottom,q₀,hb']) (by rw [← top,q₁,kb]) iq

lemma contractPaths (h : Contractible C) (x y : Vertex C) : Contractible (mappingSpace x y) := by
  have ht : Kan.Trivial (toUnit C) := by
    apply (MotKan.boundary _).mp
    intro n
    constructor
    intro a b _
    obtain ⟨v,hv⟩ := h n a
    exact ⟨⟨v,hv,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  intro n a
  let f := SSet.const (X := Δ[n]) x
  let g := SSet.const (X := Δ[n]) y
  let e := a ≫ forgetEndpoints _ _
  let S := ∂Δ[n]
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have eq : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry e = bd ◁ S.ι ≫ uncurry (pairEnds f g) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ e).mpr]
    unfold f g
    rw [comp_const,comp_const]
    exact MappingUniversal.mem a
  let D := (∂Δ[1]).unionProd S
  have : HasLiftingProperty D.ι (toUnit C) := ht _ (show Mono D.ι by infer_instance)
  let sq : CommSq (q.desc _ _ eq) D.ι (toUnit C) (toUnit _) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  have b₁ : S.ι ≫ curry sq.lift = e := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,sq.fac_left]
    exact q.inl_desc _ _ _
  have b₂ : curry sq.lift ≫ (pre ∂Δ[1].ι).app C = pairEnds f g := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,sq.fac_left]
    exact q.inr_desc _ _ _
  obtain ⟨s,r⟩ := (pairIff _ _ _).mp b₂
  exact ⟨restrictTo _ s r,mapExt (by rw [Category.assoc]; exact b₁)⟩

def asSection (x : Vertex (Under t)) : Vertex (mappingSpace t (foot x)) :=
  ⟨(PUnit.unit, bar x), Prod.ext
    ((constVertex (A := MotMappingPointwise.pt) t PUnit.unit).trans
      ((constVertex t (foot x)).symm.trans (congrArg Prod.fst x.property)))
    ((constVertex (A := MotMappingPointwise.pt) (foot x) PUnit.unit).trans (congrArg Prod.snd x.property))⟩

lemma underTerminal [C.Quasicategory] (d₀ : Vertex (Based.Under t)) (ht : Terminal (foot d₀)) : Terminal d₀ := by
  have := unitKan.{u+1}
  intro x n a
  let d := a ≫ forgetEndpoints _ _
  let w := d ≫ act (sectionMap t)
  have l : w ≫ src (Arr C) = SSet.const (bar x) := by
    unfold w d
    rw [src,ev,(MappingUniversal.mem a).1,const_comp]; rfl
  have r : w ≫ tgt (Arr C) = SSet.const (bar d₀) := by
    unfold w d
    rw [tgt,ev,(MappingUniversal.mem a).2,const_comp]; rfl
  obtain ⟨e,s,k,he⟩ := extendFixed (ht (foot x)) (d ≫ act (Based.forget t))
    (by unfold d; rw [src,ev,(MappingUniversal.mem a).1,const_comp]; rfl)
    (by unfold d; rw [tgt,ev,(MappingUniversal.mem a).2,const_comp]; rfl)
  let b := asSection x
  let c := asSection d₀
  have hc : MotMappingPointwise.Universal 1 c := fun y => contractPaths (ht t) y c
  let p : (∂Δ[n] : SSet) ⟶ mappingSpace (foot b) (foot c) :=
    restrictTo (curry (toUnit _))
      (by rw [src,← end_uncurry,uncurry_curry]; exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
      (by rw [tgt,← end_uncurry,uncurry_curry]; exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have h₁ : w ≫ act (src C) = (p ≫ forgetEndpoints _ _) ≫ act (SSet.const t) := by
    refine (arrSides d).1.trans ?_
    apply uncurry_injective
    simp only [act,uncurry_natural_right,SSet.comp_const]
  have h₂ : w ≫ act (tgt C) = ∂Δ[n].ι ≫ e := (arrSides d).2.trans he.symm
  obtain ⟨p',q,_,hq,ql,_,qs,qr⟩ :=
    MotMappingPointwise.edgeLim ∂Δ[n].ι (SSet.const (X := MotMappingPointwise.pt) t) c hc b e s k p w h₁ h₂ l r
  refine extendSquare a q ?_ qs qr hq
  rw [ql]
  apply uncurry_injective
  rw [act,uncurry_natural_right,comp_const]
  exact (frozenEq Δ[1] _ t).symm

lemma originTerminal [C.Quasicategory] (ht : Terminal t) : Terminal (origin t) :=
  underTerminal (origin t) ht

open MotMappingPointwise in
lemma origin_map {A : SSet.{u+1}} (p : A ⟶ C) (t : Vertex A)
    (L : Based.Under t ⟶ Based.Under (p.app _ t))
    (s : L ≫ sectionMap _ = sectionMap t ≫ (ihom Δ[1]).map p)
    (o : L ≫ Based.forget _ = Based.forget t ≫ p) :
    L.app _ (origin t) = origin (p.app _ t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app o _) (origin t)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app s _) (origin t)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat Δ[1] p).symm _) t

open Limits in
theorem pointedSmash [C.Quasicategory] (ht : Terminal t)
    (hc : HasSmallColimits.{u+1,u} (Based.Under t))
    [HasBinaryCoproduct (mk (Named (fst (Based.Under t) (Based.Under t)))) (mk (Named (snd (Based.Under t) (Based.Under t))))]
    [HasBinaryProduct (mk (Named (fst (Based.Under t) (Based.Under t)))) (mk (Named (snd (Based.Under t) (Based.Under t))))] :
    ∃ sm : Based.Under t ⊗ Based.Under t ⟶ Based.Under t, Smash sm := by
  have : (Based.Under t).Quasicategory := Pointwise.pathsQuasi _ _
  exact existsSmash hc (origin t) (originInitial t) (originTerminal ht)

end GeoVolumeTwo.MotPointedSmash

/- Morphisms of path diagrams. Two triangles sharing a diagonal lift a commuting square of homotopy classes. Contractibility then supplies uniqueness after passage to the homotopy category. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise
variable {A B C : SSet.{u+1}}

lemma read_inj {n : ℕ} : Function.Injective (readSimplex (n := n) (C := C)) := by
  intro a b h
  exact uncurry_injective ((cancel_epi (ρ_ _).inv).mp (SSet.yonedaEquiv.injective h))

lemma read_name {n : ℕ} (x : C _⦋n⦌) :
    readSimplex (name (SSet.yonedaEquiv.symm x)) = x := by
  rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

def encode {x y : Vertex C} (e : Edge x y) : pt ⟶ Arr C := name (SSet.yonedaEquiv.symm e.edge)

lemma ptConst (f : pt ⟶ C) : SSet.const (X := pt) (f.app _ PUnit.unit) = f := by
  rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma encode_end {x y : Vertex C} (e : Edge x y) (i : Fin 2) :
    encode e ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
  have h := readEnd (encode e) _ i (ptConst _).symm
  rw [encode,read_name] at h
  rw [h,ptConst]; rfl

lemma encode_src {x y : Vertex C} (e : Edge x y) : encode e ≫ src C = SSet.const x :=
  (encode_end e 0).trans (congrArg SSet.const e.src_eq)

lemma encode_tgt {x y : Vertex C} (e : Edge x y) : encode e ≫ tgt C = SSet.const y :=
  (encode_end e 1).trans (congrArg SSet.const e.tgt_eq)

lemma encode_act {x y : Vertex A} (e : Edge x y) (p : A ⟶ C) :
    encode e ≫ act p = encode (e.map p) := by
  apply read_inj
  rw [readAct,encode,encode,read_name,read_name]
  rfl

lemma squared {x y z w : Vertex C} (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (q : pt ⟶ Arr (Arr C)) (h₀ : q ≫ src _ = encode a) (h₁ : q ≫ tgt _ = encode d)
    (hl : q ≫ act (src _) = encode c) (hr : q ≫ act (tgt _) = encode b) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let t := Square.tri q 0
  let e : Edge x w := edgeOf (t ≫ edgeRestriction C 1)
    (by unfold t; rw [(faceEnds (Square.tri q 0)).1,Square.bottom,h₀,encode_src])
    (by unfold t; rw [(faceEnds (Square.tri q 0)).2.1,Square.right,hr,encode_tgt])
  refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := e) (readSimplex t) ?_ ?_
    (readFace t 1))).trans (homMk_comp_homMk (Edge.CompStruct.mk
      (readSimplex (Square.tri q 1)) ?_ ?_ ?_)).symm
  · unfold t; rw [readFace,Square.bottom,h₀,encode,read_name]
  · unfold t; rw [readFace,Square.right,hr,encode,read_name]
  · rw [readFace,Square.left,hl,encode,read_name]
  · rw [readFace,Square.top,h₁,encode,read_name]
  · rw [readFace,← Square.seam]; rfl

lemma squareOfEq [C.Quasicategory] {x y z w : Vertex C}
    (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (h : homMk a ≫ homMk b = homMk c ≫ homMk d) :
    ∃ q : pt ⟶ Arr (Arr C), q ≫ src _ = encode a ∧ q ≫ tgt _ = encode d ∧
      q ≫ act (src _) = encode c ∧ q ≫ act (tgt _) = encode b := by
  obtain ⟨e,he⟩ := representative (homMk a ≫ homMk b)
  obtain ⟨u⟩ := triangle a b e he.symm
  obtain ⟨v⟩ := triangle c d e (h.symm.trans he.symm)
  let r := name (SSet.yonedaEquiv.symm u.simplex)
  let s := name (SSet.yonedaEquiv.symm v.simplex)
  obtain ⟨q,l,k⟩ := Square.glue r s (by
    apply read_inj
    unfold r s
    rw [← readFace,← readFace,read_name,read_name,u.d₁,v.d₁])
  refine ⟨q,?_,?_,?_,?_⟩ <;> apply read_inj
  · rw [← Square.bottom,l,← readFace,encode,read_name]; rw [read_name]; exact u.d₂
  · rw [← Square.top,k,← readFace,encode,read_name]; rw [read_name]; exact v.d₀
  · rw [← Square.left,k,← readFace,encode,read_name]; rw [read_name]; exact v.d₂
  · rw [← Square.right,l,← readFace,encode,read_name]; rw [read_name]; exact u.d₀

lemma encodeOf {x y : Vertex C} (a : pt ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    encode (edgeOf a s t) = a := by
  apply read_inj
  rw [encode,read_name]
  rfl

lemma contractUnique {x y : Vertex C} (h : Contractible (mappingSpace x y)) (a b : Edge x y) :
    homMk a = homMk b := by
  obtain ⟨w,l,r⟩ := connect h (restrictTo (encode a) (encode_src a) (encode_tgt a))
    (restrictTo (encode b) (encode_src b) (encode_tgt b))
  have k {z : Vertex C} (i : Fin 2) (e : forgetEndpoints x y ≫ evalAt C 1 i = SSet.const z) :
      (w ≫ act (forgetEndpoints x y)) ≫ act (evalAt C 1 i) = encode (Edge.id z) := by
    have j : encode (Edge.id z) = ident z := by
      apply read_inj
      rw [encode,read_name,readIdent]; rfl
    unfold act
    rw [j,Category.assoc,← CategoryTheory.Functor.map_comp,e]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,ident,uncurry_curry]
  have m := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at m
  have u := squared a (Edge.id y) (Edge.id x) b (w ≫ act (forgetEndpoints x y))
    (by rw [src,ev,l]; rfl) (by rw [tgt,ev,r]; rfl) (k 0 m.1) (k 1 m.2)
  simpa only [homMk_id,Category.comp_id,Category.id_comp] using u

variable {f g : A ⟶ C}

def component (a : Vertex (paths f g)) : Edge (f.app _ (foot a)) (g.app _ (foot a)) :=
  edgeOf (SSet.const (bar a)) (by rw [(barEnds a _).1,const_comp])
    (by rw [(barEnds a _).2,const_comp])

lemma component_encode (a : Vertex (paths f g)) :
    encode (component a) = SSet.const (bar a) := encodeOf _ _ _

lemma commute {a b : Vertex (paths f g)} (e : Edge a b) :
    homMk (component a) ≫ homMk ((e.map (base f g)).map g) =
      homMk ((e.map (base f g)).map f) ≫ homMk (component b) := by
  refine squared _ _ _ _ (encode e ≫ act (leg f g)) ?_ ?_ ?_ ?_
  · rw [src,ev,encode_src,const_comp,component_encode]; rfl
  · erw [tgt,ev,encode_tgt,const_comp,component_encode]; rfl
  · rw [(arrSides _).1,encode_act,encode_act]; rfl
  · rw [(arrSides _).2,encode_act,encode_act]; rfl

lemma realize [C.Quasicategory] {a b : Vertex (paths f g)} (e : Edge (foot a) (foot b))
    (h : homMk (component a) ≫ homMk (e.map g) = homMk (e.map f) ≫ homMk (component b)) :
    ∃ u : Edge a b, u.map (base f g) = e := by
  obtain ⟨q,s,t,l,r⟩ := squareOfEq _ _ _ _ h
  rw [component_encode] at s t
  rw [← encode_act] at l r
  obtain ⟨v,hv,kv⟩ := bundle (encode e) q l r
  have p : v ≫ src _ = SSet.const a := by
    apply over_ext
    · erw [src,← ev,hv,encode_src,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have z : v ≫ tgt _ = SSet.const b := by
    apply over_ext
    · erw [tgt,← ev,hv,encode_tgt,const_comp]; rfl
    · erw [tgt,← ev,kv,t,const_comp]; rfl
  refine ⟨edgeOf v p z,?_⟩
  apply Edge.ext
  change (base f g).app _ (readSimplex v) = _
  rw [← readAct,hv,encode,read_name]; rfl

lemma uniqueFactor [A.Quasicategory] [C.Quasicategory] (a b : Vertex (paths f g))
    (h : Contractible (mappingSpace a b)) :
    ∃! k : mk (foot a) ⟶ mk (foot b),
      homMk (component a) ≫ (mapHomotopyCategory g).map k =
        (mapHomotopyCategory f).map k ≫ homMk (component b) := by
  obtain ⟨d,_⟩ := obtainArrow h
  let e := edgeOf (d ≫ forgetEndpoints _ _) (MappingUniversal.mem d).1 (MappingUniversal.mem d).2
  refine ⟨homMk (e.map (base f g)),?_,?_⟩
  · exact commute e
  · intro k hk
    obtain ⟨i,hi⟩ := representative k
    rw [← hi] at hk
    obtain ⟨u,hu⟩ := realize (a := a) (b := b) i hk
    have eq := congrArg (mapHomotopyCategory (base f g)).map (contractUnique h u e)
    change homMk (u.map (base f g)) = homMk (e.map (base f g)) at eq
    erw [hu] at eq
    exact hi.symm.trans eq

end GeoVolumeTwo.MotPointedSmash.Binary

/- Evaluation at the two vertices of the boundary of the interval. Pair simplices to prove fullness and pair composition triangles to prove faithfulness. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

def send (p : A ⟶ C) {x y : Vertex A} (f : mk x ⟶ mk y) :
    mk (p.app _ x) ⟶ mk (p.app _ y) := (mapHomotopyCategory p).map f

lemma send_hom (p : A ⟶ C) {x y : Vertex A} (e : Edge x y) :
    send p (homMk e) = homMk (e.map p) := rfl

lemma send_comp (p : A ⟶ C) {x y z : Vertex A} (f : mk x ⟶ mk y) (g : mk y ⟶ mk z) :
    send p (f ≫ g) = send p f ≫ send p g := (mapHomotopyCategory p).map_comp _ _

def proj (C : SSet.{u+1}) (i : Fin 2) : Mapping bd C ⟶ C :=
  MotKan.ins _ i ≫ (β_ _ _).hom ≫ uncurry (𝟙 (Mapping bd C))

lemma proj_eq (p : A ⟶ Mapping bd C) (i : Fin 2) :
    p ≫ proj C i = MotKan.ins A i ≫ (β_ _ _).hom ≫ uncurry p := by
  conv_rhs => rw [← Category.comp_id p,uncurry_natural_left]
  rfl

lemma pair_left (p q : A ⟶ C) : pairEnds p q ≫ proj C 0 = p := by
  rw [proj_eq,pairEnds,uncurry_curry,SymmetricCategory.symmetry_assoc]
  rfl

lemma pair_right (p q : A ⟶ C) : pairEnds p q ≫ proj C 1 = q := by
  rw [proj_eq,pairEnds,uncurry_curry,SymmetricCategory.symmetry_assoc]
  rfl

lemma proj_ext {p q : A ⟶ Mapping bd C}
    (l : p ≫ proj C 0 = q ≫ proj C 0) (r : p ≫ proj C 1 = q ≫ proj C 1) : p = q := by
  apply uncurry_injective
  apply (cancel_epi (β_ _ _).hom).mp
  rw [proj_eq,proj_eq] at l r
  exact MotKan.both_ext l r

lemma diag_proj (i : Fin 2) : diagonal bd C ≫ proj C i = 𝟙 C := by
  rw [proj_eq,diagonal,uncurry_curry]; rfl

lemma at_diag (i : Fin 2) (x : Vertex C) :
    (proj C i).app _ ((diagonal bd C).app _ x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (diag_proj i) _) x

lemma pairSimplex {n : ℕ} (a b : C _⦋n⦌) :
    ∃ z : (Mapping bd C) _⦋n⦌, (proj C 0).app _ z = a ∧ (proj C 1).app _ z = b := by
  let p := SSet.yonedaEquiv.symm a
  let q := SSet.yonedaEquiv.symm b
  exact ⟨SSet.yonedaEquiv (pairEnds p q),by rw [← SSet.yonedaEquiv_comp,pair_left]; exact Equiv.apply_symm_apply _ _,
    by rw [← SSet.yonedaEquiv_comp,pair_right]; exact Equiv.apply_symm_apply _ _⟩

lemma extSimplex {n : ℕ} {a b : (Mapping bd C) _⦋n⦌}
    (h : (proj C 0).app _ a = (proj C 0).app _ b)
    (k : (proj C 1).app _ a = (proj C 1).app _ b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply proj_ext
  · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,h]
  · rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,k]

variable {x y z : Vertex (Mapping bd C)}

lemma pairHom [C.Quasicategory]
    (a : mk ((proj C 0).app _ x) ⟶ mk ((proj C 0).app _ y))
    (b : mk ((proj C 1).app _ x) ⟶ mk ((proj C 1).app _ y)) :
    ∃ h : mk x ⟶ mk y, send (proj C 0) h = a ∧ send (proj C 1) h = b := by
  obtain ⟨l,hl⟩ := representative a
  obtain ⟨r,hr⟩ := representative b
  obtain ⟨e,p,q⟩ := pairSimplex l.edge r.edge
  have s : (Mapping bd C).δ 1 e = x := by
    apply extSimplex
    · rw [δ_naturality_apply,p]; exact l.src_eq
    · rw [δ_naturality_apply,q]; exact r.src_eq
  have t : (Mapping bd C).δ 0 e = y := by
    apply extSimplex
    · rw [δ_naturality_apply,p]; exact l.tgt_eq
    · rw [δ_naturality_apply,q]; exact r.tgt_eq
  let d : Edge x y := ⟨e,s,t⟩
  exact ⟨homMk d,(congrArg homMk (show d.map (proj C 0) = l from Edge.ext p)).trans hl,
    (congrArg homMk (show d.map (proj C 1) = r from Edge.ext q)).trans hr⟩

lemma pairTriangle [C.Quasicategory] (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (h : ∀ i, homMk (a.map (proj C i)) ≫ homMk (b.map (proj C i)) = homMk (c.map (proj C i))) :
    homMk a ≫ homMk b = homMk c := by
  obtain ⟨l⟩ := triangle _ _ _ (h 0)
  obtain ⟨r⟩ := triangle _ _ _ (h 1)
  obtain ⟨e,p,q⟩ := pairSimplex l.simplex r.simplex
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk e ?_ ?_ ?_ <;> apply extSimplex
  · rw [δ_naturality_apply,p]; exact l.d₂
  · rw [δ_naturality_apply,q]; exact r.d₂
  · rw [δ_naturality_apply,p]; exact l.d₀
  · rw [δ_naturality_apply,q]; exact r.d₀
  · rw [δ_naturality_apply,p]; exact l.d₁
  · rw [δ_naturality_apply,q]; exact r.d₁

lemma pairExt [C.Quasicategory] {a b : mk x ⟶ mk y}
    (l : send (proj C 0) a = send (proj C 0) b)
    (r : send (proj C 1) a = send (proj C 1) b) : a = b := by
  have := MotMappingCore.exponentials.2 bd C
  obtain ⟨e,he⟩ := representative a
  obtain ⟨d,hd⟩ := representative b
  rw [← he,← hd] at l r ⊢
  have k := pairTriangle e (Edge.id _) d (by
    intro i
    erw [← mapHomotopyCategory_map_homMk,← mapHomotopyCategory_map_homMk,
      ← mapHomotopyCategory_map_homMk,homMk_id,CategoryTheory.Functor.map_id,Category.comp_id]
    fin_cases i
    · exact l
    · exact r)
  rw [homMk_id,Category.comp_id] at k
  exact k

lemma send_twice (p : A ⟶ B) (q : B ⟶ C) {a b : Vertex A} (h : mk a ⟶ mk b)
    [A.Quasicategory] : send q (send p h) = send (p ≫ q) h := by
  obtain ⟨e,he⟩ := representative h
  rw [← he]; rfl

lemma send_id [C.Quasicategory] {a b : Vertex C} (h : mk a ⟶ mk b) : send (𝟙 C) h = h := by
  obtain ⟨e,he⟩ := representative h
  rw [← he]; rfl

end GeoVolumeTwo.MotPointedSmash.Binary

/- The ordinary universal properties induced by initial or terminal objects in a comma category. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}
lemma diag_naturality [C.Quasicategory] (i : Fin 2) {a b : Vertex C} (h : mk a ⟶ mk b) :
    send (proj C i) (send (diagonal bd C) h) ≫ eqToHom (congrArg mk (at_diag i b)) =
    eqToHom (congrArg mk (at_diag i a)) ≫ h := by
  rw [send_twice]
  suffices ∀ (p : C ⟶ C) (hp : p = 𝟙 _),
      send p h ≫ eqToHom (congrArg mk (show p.app _ b = b from
        ConcreteCategory.congr_hom (NatTrans.congr_app hp _) b)) =
      eqToHom (congrArg mk (show p.app _ a = a from
        ConcreteCategory.congr_hom (NatTrans.congr_app hp _) a)) ≫ h from
    this _ (diag_proj i)
  rintro _ rfl
  rw [send_id]; simp

def pathVertex {f g : A ⟶ C} (a : Vertex A) (e : Edge (f.app _ a) (g.app _ a)) :
    Vertex (paths f g) :=
  ⟨(a,(encode e).app _ PUnit.unit),Prod.ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (encode_src e) _) PUnit.unit).trans
      (constVertex _ _)).symm
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (encode_tgt e) _) PUnit.unit).trans
      (constVertex _ _)).symm⟩

lemma componentPath {f g : A ⟶ C} (a : Vertex A) (e : Edge (f.app _ a) (g.app _ a)) :
    component (pathVertex (f := f) (g := g) a e) = e := by
  apply Edge.ext
  change readSimplex (SSet.const ((encode e).app _ PUnit.unit)) = _
  rw [ptConst,encode,read_name]; rfl

lemma uniqueOf {X : Type*} {P Q : X → Prop} (h : ∃! x, P x)
    (e : ∀ x, P x ↔ Q x) : ∃! x, Q x := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨x,(e x).mp hx,fun y hy => k y ((e y).mpr hy)⟩

variable [A.Quasicategory] [C.Quasicategory] {v : pt ⟶ C} {g : A ⟶ C}
abbrev fixed (A : SSet.{u+1}) (v : pt ⟶ C) := toUnit A ≫ v

omit [C.Quasicategory] in
lemma fixed_map {a b : Vertex A} (h : mk a ⟶ mk b) :
    send (fixed A v) h = 𝟙 (mk (v.app _ PUnit.unit)) := by
  obtain ⟨e,he⟩ := representative h
  erw [← he,send_hom]
  have hh : e.map (fixed A v) = Edge.id (v.app _ PUnit.unit) := by
    apply Edge.ext
    exact SSet.σ_naturality_apply v 0 PUnit.unit
  erw [hh,homMk_id]; rfl

lemma descAux (a d : Vertex (paths (fixed A v) g)) (ha : Initial a) :
    ∃! h : mk (foot a) ⟶ mk (foot d), homMk (component a) ≫ send g h = homMk (component d) := by
  apply uniqueOf (uniqueFactor a d (ha d))
  intro h
  have eq : send (fixed A v) h ≫ homMk (component d) = homMk (component d) :=
    (congrArg (fun j => j ≫ homMk (component d)) (fixed_map (v := v) h)).trans (Category.id_comp _)
  exact iff_of_eq (congrArg (fun j => homMk (component a) ≫ send g h = j) eq)

lemma desc (a : Vertex (paths (fixed A v) g)) (ha : Initial a) (b : Vertex A)
    (l : mk (v.app _ PUnit.unit) ⟶ mk (g.app _ b)) :
    ∃! h : mk (foot a) ⟶ mk b, homMk (component a) ≫ send g h = l := by
  obtain ⟨e,he⟩ := representative l
  let d := pathVertex (f := fixed A v) (g := g) b e
  have eq : homMk (component d) = l := by
    unfold d
    erw [componentPath]
    exact he
  exact uniqueOf (descAux a d ha) (fun h =>
    iff_of_eq (congrArg (fun j => homMk (component a) ≫ send g h = j) eq))

lemma liftTo (a : Vertex (paths g (fixed A v))) (ha : Terminal a) (b : Vertex A)
    (l : mk (g.app _ b) ⟶ mk (v.app _ PUnit.unit)) :
    ∃! h : mk b ⟶ mk (foot a), send g h ≫ homMk (component a) = l := by
  obtain ⟨e,he⟩ := representative l
  let d := pathVertex (f := g) (g := fixed A v) b e
  have eq : homMk (component d) = l := by
    unfold d
    erw [componentPath]
    exact he
  apply uniqueOf (uniqueFactor d a (ha d))
  intro h
  change (homMk (component d) ≫ send (fixed A v) h =
    send g h ≫ homMk (component a)) ↔ _
  erw [fixed_map,Category.comp_id,eq]
  exact eq_comm

end GeoVolumeTwo.MotPointedSmash.Binary

/- Binary cones and cocones in the homotopy category. Transport along the diagonal evaluation identities is explicit. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

variable [C.Quasicategory] {x : Vertex (Mapping bd C)} {a b : Vertex C}

def injectLeg (i : Fin 2) (l : mk x ⟶ mk ((diagonal bd C).app _ a)) :
    mk ((proj C i).app _ x) ⟶ mk a :=
  send (proj C i) l ≫ eqToHom (congrArg mk (at_diag i a))

lemma inject_comp (i : Fin 2) (l : mk x ⟶ mk ((diagonal bd C).app _ a)) (k : mk a ⟶ mk b) :
    injectLeg i (l ≫ send (diagonal bd C) k) = injectLeg i l ≫ k := by
  rw [injectLeg,send_comp,Category.assoc,diag_naturality,injectLeg,Category.assoc]

lemma inject_pair (l : mk ((proj C 0).app _ x) ⟶ mk a) (r : mk ((proj C 1).app _ x) ⟶ mk a) :
    ∃ k : mk x ⟶ mk ((diagonal bd C).app _ a), injectLeg 0 k = l ∧ injectLeg 1 k = r := by
  obtain ⟨k,h,j⟩ := pairHom (x := x) (y := (diagonal bd C).app _ a)
    (l ≫ eqToHom (congrArg mk (at_diag 0 a).symm))
    (r ≫ eqToHom (congrArg mk (at_diag 1 a).symm))
  exact ⟨k,by simp [injectLeg,h],by simp [injectLeg,j]⟩

lemma inject_ext {l r : mk x ⟶ mk ((diagonal bd C).app _ a)}
    (h : injectLeg 0 l = injectLeg 0 r) (k : injectLeg 1 l = injectLeg 1 r) : l = r :=
  pairExt ((cancel_mono (eqToHom (congrArg mk (at_diag 0 a)))).mp h)
    ((cancel_mono (eqToHom (congrArg mk (at_diag 1 a)))).mp k)

lemma hasCoproduct (p : bd ⟶ C) (c : Vertex (cocones p)) (hc : Mot.IsColimit p c) :
    Limits.HasBinaryCoproduct (mk ((proj C 0).app _ (Named p))) (mk ((proj C 1).app _ (Named p))) := by
  have := MotMappingCore.exponentials.2 bd C
  let m : mk (Named p) ⟶ mk ((diagonal bd C).app _ (foot c)) := homMk (component c)
  let X := mk ((proj C 0).app _ (Named p))
  let Y := mk ((proj C 1).app _ (Named p))
  have univ (s : Limits.BinaryCofan X Y) :
      ∃! h : mk (foot c) ⟶ s.pt, injectLeg 0 m ≫ h = s.inl ∧ injectLeg 1 m ≫ h = s.inr := by
    obtain ⟨k,l,r⟩ := inject_pair (x := Named p) (a := objEquiv s.pt) s.inl s.inr
    apply uniqueOf (desc (v := name p) (g := diagonal bd C) c hc (objEquiv s.pt) k)
    intro h
    change (m ≫ send (diagonal bd C) h = k) ↔ _
    constructor
    · intro e
      exact ⟨(inject_comp 0 m h).symm.trans ((congrArg (injectLeg 0) e).trans l),
        (inject_comp 1 m h).symm.trans ((congrArg (injectLeg 1) e).trans r)⟩
    · rintro ⟨u,v⟩
      exact inject_ext ((inject_comp 0 m h).trans (u.trans l.symm))
        ((inject_comp 1 m h).trans (v.trans r.symm))
  exact Limits.HasColimit.mk ⟨_,Limits.BinaryCofan.isColimitMk
    (fst := injectLeg 0 m) (snd := injectLeg 1 m)
    (fun s => (univ s).choose) (fun s => (univ s).choose_spec.1.1)
    (fun s => (univ s).choose_spec.1.2) (fun s f l r => (univ s).choose_spec.2 f ⟨l,r⟩)⟩
def projectLeg (i : Fin 2) (l : mk ((diagonal bd C).app _ a) ⟶ mk x) :
    mk a ⟶ mk ((proj C i).app _ x) :=
  eqToHom (congrArg mk (at_diag i a).symm) ≫ send (proj C i) l

lemma project_comp (i : Fin 2) (l : mk ((diagonal bd C).app _ a) ⟶ mk x) (k : mk b ⟶ mk a) :
    projectLeg i (send (diagonal bd C) k ≫ l) = k ≫ projectLeg i l := by
  have e : eqToHom (congrArg mk (at_diag i b).symm) ≫ send (proj C i) (send (diagonal bd C) k) =
      k ≫ eqToHom (congrArg mk (at_diag i a).symm) := by
    apply (cancel_mono (eqToHom (congrArg mk (at_diag i a)))).mp
    rw [Category.assoc,diag_naturality]
    simp
  rw [projectLeg,send_comp,← Category.assoc,e,projectLeg,Category.assoc]

lemma project_pair (l : mk a ⟶ mk ((proj C 0).app _ x)) (r : mk a ⟶ mk ((proj C 1).app _ x)) :
    ∃ k : mk ((diagonal bd C).app _ a) ⟶ mk x, projectLeg 0 k = l ∧ projectLeg 1 k = r := by
  obtain ⟨k,h,j⟩ := pairHom (y := x) (x := (diagonal bd C).app _ a)
    (eqToHom (congrArg mk (at_diag 0 a)) ≫ l)
    (eqToHom (congrArg mk (at_diag 1 a)) ≫ r)
  exact ⟨k,by simp [projectLeg,h],by simp [projectLeg,j]⟩

lemma project_ext {l r : mk ((diagonal bd C).app _ a) ⟶ mk x}
    (h : projectLeg 0 l = projectLeg 0 r) (k : projectLeg 1 l = projectLeg 1 r) : l = r :=
  pairExt ((cancel_epi (eqToHom (congrArg mk (at_diag 0 a).symm))).mp h)
    ((cancel_epi (eqToHom (congrArg mk (at_diag 1 a).symm))).mp k)

lemma hasProduct (p : bd ⟶ C) (c : Vertex (cones p)) (hc : Mot.IsLimit p c) :
    Limits.HasBinaryProduct (mk ((proj C 0).app _ (Named p))) (mk ((proj C 1).app _ (Named p))) := by
  have := MotMappingCore.exponentials.2 bd C
  let m : mk ((diagonal bd C).app _ (foot c)) ⟶ mk (Named p) := homMk (component c)
  let X := mk ((proj C 0).app _ (Named p))
  let Y := mk ((proj C 1).app _ (Named p))
  have univ (s : Limits.BinaryFan X Y) :
      ∃! h : s.pt ⟶ mk (foot c), h ≫ projectLeg 0 m = s.fst ∧ h ≫ projectLeg 1 m = s.snd := by
    obtain ⟨k,l,r⟩ := project_pair (x := Named p) (a := objEquiv s.pt) s.fst s.snd
    apply uniqueOf (liftTo (v := name p) (g := diagonal bd C) c hc (objEquiv s.pt) k)
    intro h
    change (send (diagonal bd C) h ≫ m = k) ↔ _
    constructor
    · intro e
      exact ⟨(project_comp 0 m h).symm.trans ((congrArg (projectLeg 0) e).trans l),
        (project_comp 1 m h).symm.trans ((congrArg (projectLeg 1) e).trans r)⟩
    · rintro ⟨u,v⟩
      exact project_ext ((project_comp 0 m h).trans (u.trans l.symm))
        ((project_comp 1 m h).trans (v.trans r.symm))
  exact Limits.HasLimit.mk ⟨_,Limits.BinaryFan.isLimitMk
    (fst := projectLeg 0 m) (snd := projectLeg 1 m)
    (fun s => (univ s).choose) (fun s => (univ s).choose_spec.1.1)
    (fun s => (univ s).choose_spec.1.2) (fun s f l r => (univ s).choose_spec.2 f ⟨l,r⟩)⟩

end GeoVolumeTwo.MotPointedSmash.Binary

/- Apply the binary construction in a functor category of arbitrary parameter size. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma pairDiagram (x y : Vertex C) :
    ∃ p : bd ⟶ C, (proj C 0).app _ (Named p) = x ∧ (proj C 1).app _ (Named p) = y := by
  obtain ⟨z,h,k⟩ := pairSimplex (n := 0) x y
  obtain ⟨p,rfl⟩ := namedOnto z
  exact ⟨p,h,k⟩

variable [C.Quasicategory] {K : SSet.{u+1}}
lemma diagramCoproduct (hc : ∀ f : bd ⟶ C, ∃ c, Mot.IsColimit f c)
    (x y : Vertex (Mapping K C)) : Limits.HasBinaryCoproduct (mk x) (mk y) := by
  have := MotMappingCore.exponentials.2 K C
  obtain ⟨p,h,k⟩ := pairDiagram x y
  obtain ⟨c,w,_⟩ := Family.jointOfFamily 0 p hc
  rw [← h,← k]
  exact hasCoproduct p c w

lemma diagramProduct (hc : ∀ f : bd ⟶ C, ∃ c, Mot.IsLimit f c)
    (x y : Vertex (Mapping K C)) : Limits.HasBinaryProduct (mk x) (mk y) := by
  have := MotMappingCore.exponentials.2 K C
  obtain ⟨p,h,k⟩ := pairDiagram x y
  obtain ⟨c,w,_⟩ := Family.jointOfFamily 1 p hc
  rw [← h,← k]
  exact hasProduct p c w

theorem smashOfBinary (hc : HasSmallColimits.{u+1,u} C)
    (hp : ∀ f : bd ⟶ C, ∃ c, Mot.IsLimit f c) (z : Vertex C) (hi : Initial z) (ht : Terminal z) :
    ∃ sm : C ⊗ C ⟶ C, Smash sm := by
  have hl := diagramProduct hp (Named (fst C C)) (Named (snd C C))
  have hr := diagramCoproduct (hc bd (by infer_instance)) (Named (fst C C)) (Named (snd C C))
  exact existsSmash hc z hi ht

theorem underSmash {t : Vertex C} (ht : Terminal t)
    (hc : HasSmallColimits.{u+1,u} (Based.Under t))
    (hp : ∀ f : bd ⟶ Based.Under t, ∃ c, Mot.IsLimit f c) :
    ∃ sm : Based.Under t ⊗ Based.Under t ⟶ Based.Under t, Smash sm := by
  have : (Based.Under t).Quasicategory := Pointwise.pathsQuasi _ _
  exact smashOfBinary hc hp (origin t) (originInitial t) (originTerminal ht)

end GeoVolumeTwo.MotPointedSmash.Binary

/- Detection of colimits by evaluation and preservation under changes of source and target. -/
namespace GeoVolumeTwo.MotPointedSmash.Diagrams
open Mot Mot.Based SSet MotMappingCore Pointwise Mot.MappingUniversal MotMappingPointwise
open Mot.MappingCore Mot.Relations
variable {A B C D J K : SSet.{u+1}}

def ColimitsOf (J C : SSet.{u+1}) := ∀ f : J ⟶ C, ∃ c, Mot.IsColimit f c

def Carries (f : J ⟶ C) (c : Vertex (cocones f)) (p : C ⟶ D) :=
  Mot.IsColimit _ ((mapCocone f p).app _ c)

lemma carries_comp (f : J ⟶ A) (c : Vertex (cocones f)) (p : A ⟶ B) (q : B ⟶ C) :
    Carries (f ≫ p) ((mapCocone f p).app _ c) q ↔ Carries f c (p ≫ q) := by
  have eq : mapCocone f p ≫ mapCocone (f ≫ p) q = mapCocone f (p ≫ q) := by
    apply over_ext
    · rfl
    · change (leg _ _ ≫ act ((ihom J).map p)) ≫ act ((ihom J).map q) =
        leg _ _ ≫ act ((ihom J).map (p ≫ q))
      rw [Category.assoc,act,act,act,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  unfold Carries
  rw [← eq]
  rfl

lemma pointwise_col [C.Quasicategory] (hc : ColimitsOf J C) (f : J ⟶ Mapping K C)
    (c : Vertex (cocones f)) :
    Mot.IsColimit f c ↔ ∀ k : Vertex K, Carries f c (evaluate C k) := by
  obtain ⟨d,t,w⟩ := Family.jointOfFamily 0 f hc
  have u (k : Vertex K) : Carries f d (evaluate C k) := by
    obtain ⟨b,l,r,h⟩ := w k
    exact (imageCocone_iff _ _ _).mp ⟨b,⟨l,r⟩,h⟩
  rw [colimitDetection f d t u c]
  exact forall_congr' fun k => imageCocone_iff _ _ _

lemma evaluate_post (p : A ⟶ B) (x : Vertex K) :
    (ihom K).map p ≫ evaluate B x = evaluate A x ≫ p := by
  have h := uncurry_natural_right (𝟙 (Mapping K A)) p
  rw [Category.id_comp] at h
  have w := uncurry_natural_left ((ihom K).map p) (𝟙 (Mapping K B))
  rw [Category.comp_id] at w
  rw [w] at h
  exact congrArg (((λ_ _).inv ≫ (SSet.const x ▷ Mapping K A)) ≫ ·) h

lemma post [A.Quasicategory] [B.Quasicategory] (ha : ColimitsOf J A) (hb : ColimitsOf J B)
    (p : A ⟶ B) (hp : ∀ (f : J ⟶ A) c, Mot.IsColimit f c → Carries f c p)
    (f : J ⟶ Mapping K A) (c : Vertex (cocones f)) (h : Mot.IsColimit f c) :
    Carries f c ((ihom K).map p) := by
  apply (pointwise_col hb _ _).mpr
  intro k
  rw [carries_comp,evaluate_post,← carries_comp]
  exact hp _ _ ((pointwise_col ha _ _).mp h k)

lemma precompose [C.Quasicategory] (hc : ColimitsOf J C) (p : A ⟶ K)
    (f : J ⟶ Mapping K C) (c : Vertex (cocones f)) (h : Mot.IsColimit f c) :
    Carries f c ((pre p).app C) := by
  apply (pointwise_col hc _ _).mpr
  intro k
  rw [carries_comp,eval_pre]
  exact (pointwise_col hc _ _).mp h _

lemma preservesPost [A.Quasicategory] [B.Quasicategory] (ha : HasSmallColimits.{u+1,u} A)
    (hb : HasSmallColimits.{u+1,u} B) {p : A ⟶ B} (hp : Preserves.{u+1,u} p) (K : SSet.{u+1}) :
    Preserves.{u+1,u} ((ihom K).map p) := by
  intro J hJ f c hc
  apply (imageCocone_iff _ _ _).mpr
  exact post (ha J hJ) (hb J hJ) p
    (fun g d hd => (imageCocone_iff _ _ _).mp (hp J hJ g d hd)) f c hc

lemma preservesPre [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C) (p : A ⟶ K) :
    Preserves.{u+1,u} ((pre p).app C) := by
  intro J hJ f c h
  exact (imageCocone_iff _ _ _).mpr (precompose (hc J hJ) p f c h)

lemma provedPreservation (adj : Based.Expected.adjointPreserves.{u}) [A.Quasicategory]
    [B.Quasicategory] (ha : HasSmallColimits.{u+1,u} A) (hb : HasSmallColimits.{u+1,u} B)
    (L : A ⟶ B) (R : B ⟶ A) (h : Adj L R) :
    Preserves.{u+1,u} ((ihom (A ⊗ A)).map L) ∧
      Preserves.{u+1,u} ((pre (L ⊗ₘ L)).app B) :=
  ⟨preservesPost ha hb (adj h) _,preservesPre hb _⟩

end GeoVolumeTwo.MotPointedSmash.Diagrams

/- Isomorphic diagrams have isomorphic colimit vertices. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

variable [C.Quasicategory] {J : SSet.{u+1}} {p q : J ⟶ C}

def legsHom (a : Vertex (cocones p)) :
    mk (Named p) ⟶ mk ((diagonal J C).app _ (apex p a)) := homMk (component a)

lemma universal (a : Vertex (cocones p)) (ha : Mot.IsColimit p a) (b : Vertex C)
    (l : mk (Named p) ⟶ mk ((diagonal J C).app _ b)) :
    ∃! h : mk (apex p a) ⟶ mk b, legsHom a ≫ send (diagonal J C) h = l := by
  have := MotMappingCore.exponentials.2 J C
  exact desc (v := name p) (g := diagonal J C) a ha b l

lemma roundTrip (a : Vertex (cocones p)) (ha : Mot.IsColimit p a)
    (b : Vertex (cocones q)) (e : mk (Named p) ≅ mk (Named q))
    (f : mk (apex p a) ⟶ mk (apex q b)) (g : mk (apex q b) ⟶ mk (apex p a))
    (hf : legsHom a ≫ send (diagonal J C) f = e.hom ≫ legsHom b)
    (hg : legsHom b ≫ send (diagonal J C) g = e.inv ≫ legsHom a) : f ≫ g = 𝟙 _ := by
  apply (universal a ha _ (legsHom a)).unique
  · rw [send_comp,← Category.assoc,hf,Category.assoc,hg,Iso.hom_inv_id_assoc]
  · have k : send (diagonal J C) (𝟙 (mk (apex p a))) = 𝟙 _ :=
      (mapHomotopyCategory _).map_id _
    rw [k,Category.comp_id]

lemma apexIso (a : Vertex (cocones p)) (ha : Mot.IsColimit p a)
    (b : Vertex (cocones q)) (hb : Mot.IsColimit q b) (h : NaturallyEquivalent p q) :
    Nonempty (mk (apex p a) ≅ mk (apex q b)) := by
  obtain ⟨e⟩ := h
  obtain ⟨f,hf,_⟩ := universal a ha _ (e.hom ≫ legsHom b)
  obtain ⟨g,hg,_⟩ := universal b hb _ (e.inv ≫ legsHom a)
  exact ⟨⟨f,g,roundTrip a ha b e f g hf hg,roundTrip b hb a e.symm g f hg hf⟩⟩

end GeoVolumeTwo.MotPointedSmash.Binary

/- Turn isomorphisms commuting with the two branches into a coherent natural equivalence on the horn. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise
open Mot.Motivic
variable {A C : SSet.{u+1}}

def arrowPoint {x y : Vertex C} (a : Edge x y) : Vertex (Arr C) :=
  (encode a).app _ PUnit.unit

lemma arrowGood {x y : Vertex C} (a : Edge x y) (h : IsIso (homMk a)) :
    Good (readSimplex (SSet.const (arrowPoint a))) := by
  rw [arrowPoint,ptConst,encode,read_name]
  exact (good_iff a).mpr h

lemma compareBranch [C.Quasicategory] {x y z w : Vertex C}
    (a : Edge x y) (b : Edge z w) (l : Edge x z) (r : Edge y w)
    (h : homMk a ≫ homMk r = homMk l ≫ homMk b) :
    ∃ e : Edge (arrowPoint l) (arrowPoint r), (src C).app _ e.edge = a.edge ∧
      (tgt C).app _ e.edge = b.edge := by
  obtain ⟨q,s,t,u,v⟩ := squareOfEq l b a r h.symm
  let e := edgeOf q (s.trans (ptConst _).symm) (t.trans (ptConst _).symm)
  refine ⟨e,?_,?_⟩
  · change (src C).app _ (readSimplex q) = _
    rw [← readAct,u,encode,read_name]
  · change (tgt C).app _ (readSimplex q) = _
    rw [← readAct,v,encode,read_name]

lemma vertices (x : Vertex (Motivic.Span.{u})) :
    x = (Motivic.Span.δ 1) (SSet.yonedaEquiv (branch 2 (by decide))) ∨
    x = (Motivic.Span.δ 0) (SSet.yonedaEquiv (branch 2 (by decide))) ∨
    x = (Motivic.Span.δ 0) (SSet.yonedaEquiv (branch 1 (by decide))) := by
  have h := stdSimplex.obj₀Equiv.symm_apply_apply x.val
  generalize stdSimplex.obj₀Equiv x.val = i at h
  fin_cases i
  · left; apply Subtype.ext; rw [← h]; apply stdSimplex.obj₀Equiv.injective; decide
  · right; left; apply Subtype.ext; rw [← h]; apply stdSimplex.obj₀Equiv.injective; decide
  · right; right; apply Subtype.ext; rw [← h]; apply stdSimplex.obj₀Equiv.injective; decide

lemma goodTransform [C.Quasicategory] {f g : A ⟶ C} (e : A ⟶ Arr C)
    (s : e ≫ src C = f) (t : e ≫ tgt C = g)
    (h : ∀ x : Vertex A, Good (readSimplex (SSet.const (e.app _ x)))) :
    NaturallyEquivalent f g := by
  have z (a : A ⟶ C) : flip A C 0 (Named a) = a ≫ diagonal Δ[0] C := by
    rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  let d : Edge (Named f) (Named g) := Edge.mk ((flip A C 1).symm e)
    (by apply (flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) s)
    (by apply (flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) t)
  have : IsIso (homMk d) := by
    apply (good_iff d).mp
    apply Pointwise.detect
    intro x
    change Good ((MappingCore.evaluate C x).app _ ((flip A C 1).symm e))
    rw [eval_flip]
    exact h x
  exact ⟨asIso (homMk d)⟩

structure Branches (p : Motivic.Span ⟶ C) {w x y : Vertex C} (a : Edge w x) (b : Edge w y) : Prop where
  first : SSet.yonedaEquiv (branch 2 (by decide) ≫ p) = a.edge
  second : SSet.yonedaEquiv (branch 1 (by decide) ≫ p) = b.edge

lemma Branches.map {p : Motivic.Span ⟶ C} {w x y : Vertex C} {a : Edge w x} {b : Edge w y}
    (h : Branches p a b) (L : C ⟶ A) : Branches (p ≫ L) (a.map L) (b.map L) :=
  ⟨by rw [← Category.assoc,SSet.yonedaEquiv_comp,h.first]; rfl,
   by rw [← Category.assoc,SSet.yonedaEquiv_comp,h.second]; rfl⟩

lemma branch_ext {p q : Motivic.Span ⟶ C} {w x y w' x' y' : Vertex C}
    {a : Edge w x} {b : Edge w y} {a' : Edge w' x'} {b' : Edge w' y'}
    (h : Branches p a b) (k : Branches q a' b') (u : a.edge = a'.edge)
    (v : b.edge = b'.edge) : p = q :=
  horn₂₀.isPushout.hom_ext (SSet.yonedaEquiv.injective (h.first.trans (u.trans k.first.symm)))
    (SSet.yonedaEquiv.injective (h.second.trans (v.trans k.second.symm)))

lemma vertex_test {p : Motivic.Span ⟶ C} {w x y : Vertex C}
    {a : Edge w x} {b : Edge w y} (h : Branches p a b) (P : Vertex C → Prop)
    (hw : P w) (hx : P x) (hy : P y) (i : Vertex Motivic.Span) : P (p.app _ i) := by
  rcases vertices i with rfl|rfl|rfl
  · rw [δ_naturality_apply,← SSet.yonedaEquiv_comp,h.first,a.src_eq]; exact hw
  · rw [δ_naturality_apply,← SSet.yonedaEquiv_comp,h.first,a.tgt_eq]; exact hx
  · rw [δ_naturality_apply,← SSet.yonedaEquiv_comp,h.second,b.tgt_eq]; exact hy

lemma spanEquivalent [C.Quasicategory] {p q : Motivic.Span ⟶ C} {w x y w' x' y' : Vertex C}
    {a : Edge w x} {b : Edge w y} {a' : Edge w' x'} {b' : Edge w' y'}
    (h : Branches p a b) (k : Branches q a' b') (i : mk w ≅ mk w') (j : mk x ≅ mk x')
    (l : mk y ≅ mk y') (u : homMk a ≫ j.hom = i.hom ≫ homMk a')
    (v : homMk b ≫ l.hom = i.hom ≫ homMk b') : NaturallyEquivalent p q := by
  obtain ⟨d,hd⟩ := representative i.hom
  obtain ⟨e,he⟩ := representative j.hom
  obtain ⟨f,hf⟩ := representative l.hom
  obtain ⟨r,r₀,r₁⟩ := compareBranch a a' d e (by erw [hd,he]; exact u)
  obtain ⟨s,s₀,s₁⟩ := compareBranch b b' d f (by erw [hd,hf]; exact v)
  obtain ⟨t,ht,kt⟩ := glue r s
  have tB : Branches t r s := ⟨ht,kt⟩
  apply goodTransform t (branch_ext (tB.map (src C)) h r₀ s₀) (branch_ext (tB.map (tgt C)) k r₁ s₁)
  exact vertex_test tB (fun z => Good (readSimplex (SSet.const z))) (arrowGood d (by rw [hd]; exact (inferInstance : IsIso i.hom)))
    (arrowGood e (by rw [he]; exact (inferInstance : IsIso j.hom))) (arrowGood f (by rw [hf]; exact (inferInstance : IsIso l.hom)))

end GeoVolumeTwo.MotPointedSmash.Binary

/- Compare images of quotient pushouts. This reduces descent to comparing the three objects and the two arrows before taking the pushout. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Mot.Relations Mot.Motivic
variable {A B C : SSet.{u+1}}

structure PushoutAt (s : Vertex C) where
  w : Vertex C
  x : Vertex C
  z : Vertex C
  a : Edge w x
  b : Edge w z
  f : Motivic.Span ⟶ C
  branches : Branches f a b
  c : Vertex (cocones f)
  colim : Mot.IsColimit f c
  iso : mk (apex f c) ≅ mk s

lemma pushoutOfSmash {sm : C ⊗ C ⟶ C} (h : Smash sm) :
    Nonempty (PushoutAt (Named sm)) := by
  obtain ⟨z,_,_,w,p,_,_,_,_,_,_,a,b,f,c,_,_,_,l,r,k,⟨i⟩⟩ := h
  exact ⟨⟨w,p,_,a,b,f,⟨l,r⟩,c,k,i⟩⟩

variable {s : Vertex A} {t : Vertex B}

def PushoutAt.image (d : PushoutAt s) (L : A ⟶ C) (h : Preserves.{u+1,u} L) :
    PushoutAt (L.app _ s) where
  w := L.app _ d.w
  x := L.app _ d.x
  z := L.app _ d.z
  a := d.a.map L
  b := d.b.map L
  f := d.f ≫ L
  branches := d.branches.map L
  c := (mapCocone d.f L).app _ d.c
  colim := (imageCocone_iff _ _ _).mp (h _ (by infer_instance) _ _ d.colim)
  iso := (mapHomotopyCategory L).mapIso d.iso

lemma compareImages [C.Quasicategory] (d : PushoutAt s) (e : PushoutAt t)
    (L : A ⟶ C) (R : B ⟶ C) (hl : Preserves.{u+1,u} L) (hr : Preserves.{u+1,u} R)
    (i : mk (L.app _ d.w) ≅ mk (R.app _ e.w))
    (j : mk (L.app _ d.x) ≅ mk (R.app _ e.x))
    (k : mk (L.app _ d.z) ≅ mk (R.app _ e.z))
    (u : send L (homMk d.a) ≫ j.hom = i.hom ≫ send R (homMk e.a))
    (v : send L (homMk d.b) ≫ k.hom = i.hom ≫ send R (homMk e.b)) :
    Nonempty (mk (L.app _ s) ≅ mk (R.app _ t)) := by
  let D := d.image L hl
  let E := e.image R hr
  have he := spanEquivalent D.branches E.branches i j k u v
  obtain ⟨o⟩ := apexIso _ D.colim _ E.colim he
  exact ⟨D.iso.symm ≪≫ o ≪≫ E.iso⟩

lemma descendFromSpan (adj : Based.Expected.adjointPreserves.{u}) [A.Quasicategory]
    [B.Quasicategory] (ha : HasSmallColimits.{u+1,u} A) (hb : HasSmallColimits.{u+1,u} B)
    (L : A ⟶ B) (R : B ⟶ A) (h : Adj L R)
    (raw : A ⊗ A ⟶ A) (sm : B ⊗ B ⟶ B)
    (d : PushoutAt (Named raw)) (e : PushoutAt (Named sm)) :
    let F := (ihom (A ⊗ A)).map L
    let G := (pre (L ⊗ₘ L)).app B
    ∀ (i : mk (F.app _ d.w) ≅ mk (G.app _ e.w))
      (j : mk (F.app _ d.x) ≅ mk (G.app _ e.x))
      (k : mk (F.app _ d.z) ≅ mk (G.app _ e.z)),
      send F (homMk d.a) ≫ j.hom = i.hom ≫ send G (homMk e.a) →
      send F (homMk d.b) ≫ k.hom = i.hom ≫ send G (homMk e.b) →
      NaturallyEquivalent (raw ≫ L) ((L ⊗ₘ L) ≫ sm) := by
  intro F G i j k u v
  have := MotMappingCore.exponentials.2 (A ⊗ A) B
  obtain ⟨hl,hr⟩ := Diagrams.provedPreservation adj ha hb L R h
  have w := compareImages d e F G hl hr i j k u v
  have a : name raw ≫ F = name (raw ≫ L) := by
    unfold F name
    rw [← curry_natural_right,Category.assoc]
  have b : name sm ≫ G = name ((L ⊗ₘ L) ≫ sm) := by
    apply uncurry_injective
    unfold G name
    rw [uncurry_pre_app,uncurry_curry,uncurry_curry]; rfl
  have a' : F.app _ (Named raw) = Named (raw ≫ L) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app a _) PUnit.unit
  have b' : G.app _ (Named sm) = Named ((L ⊗ₘ L) ≫ sm) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app b _) PUnit.unit
  rw [a',b'] at w
  exact w

end GeoVolumeTwo.MotPointedSmash.Binary

/- Uniqueness of the quotient using the same zero edge for both cross terms. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise
variable {C : SSet.{u+1}}

def SumLegs {x y w : Vertex C} (i : mk x ⟶ mk w) (j : mk y ⟶ mk w) :=
  ∀ (b : Vertex C) (a : mk x ⟶ mk b) (d : mk y ⟶ mk b),
    ∃! f : mk w ⟶ mk b, i ≫ f = a ∧ j ≫ f = d

def ProductLegs {x y p : Vertex C} (r : mk p ⟶ mk x) (t : mk p ⟶ mk y) :=
  ∀ (b : Vertex C) (a : mk b ⟶ mk x) (d : mk b ⟶ mk y),
    ∃! f : mk b ⟶ mk p, f ≫ r = a ∧ f ≫ t = d

variable {x y w w' p p' z z' s s' : Vertex C}

lemma SumLegs.ext {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} (h : SumLegs i j)
    {f g : mk w ⟶ mk p} (l : i ≫ f = i ≫ g) (r : j ≫ f = j ≫ g) : f = g :=
  (h _ _ _).unique ⟨l,r⟩ ⟨rfl,rfl⟩

lemma ProductLegs.ext {r : mk p ⟶ mk x} {t : mk p ⟶ mk y} (h : ProductLegs r t)
    {f g : mk w ⟶ mk p} (l : f ≫ r = g ≫ r) (k : f ≫ t = g ≫ t) : f = g :=
  (h _ _ _).unique ⟨l,k⟩ ⟨rfl,rfl⟩

lemma sumIso {i : mk x ⟶ mk w} {j : mk y ⟶ mk w} {i' : mk x ⟶ mk w'} {j' : mk y ⟶ mk w'}
    (h : SumLegs i j) (h' : SumLegs i' j') :
    ∃ e : mk w ≅ mk w', i ≫ e.hom = i' ∧ j ≫ e.hom = j' := by
  obtain ⟨f,⟨a,b⟩,_⟩ := h w' i' j'
  obtain ⟨g,⟨l,r⟩,_⟩ := h' w i j
  exact ⟨⟨f,g,h.ext (by rw [← Category.assoc,a,l,Category.comp_id])
    (by rw [← Category.assoc,b,r,Category.comp_id]),
    h'.ext (by rw [← Category.assoc,l,a,Category.comp_id])
    (by rw [← Category.assoc,r,b,Category.comp_id])⟩,a,b⟩

lemma productIso {r : mk p ⟶ mk x} {t : mk p ⟶ mk y} {r' : mk p' ⟶ mk x} {t' : mk p' ⟶ mk y}
    (h : ProductLegs r t) (h' : ProductLegs r' t') :
    ∃ e : mk p ≅ mk p', e.hom ≫ r' = r ∧ e.hom ≫ t' = t := by
  obtain ⟨f,⟨a,b⟩,_⟩ := h' p r t
  obtain ⟨g,⟨l,k⟩,_⟩ := h p' r' t'
  exact ⟨⟨f,g,h.ext (by rw [Category.assoc,l,a,Category.id_comp])
    (by rw [Category.assoc,k,b,Category.id_comp]),
    h'.ext (by rw [Category.assoc,a,l,Category.id_comp])
    (by rw [Category.assoc,b,k,Category.id_comp])⟩,a,b⟩

variable [C.Quasicategory]

lemma onlyHom {a b : Vertex C} (h : Contractible (mappingSpace a b)) (i j : mk a ⟶ mk b) :
    i = j := by
  obtain ⟨e,he⟩ := representative i
  obtain ⟨f,hf⟩ := representative j
  exact he.symm.trans ((contractUnique h e f).trans hf)

omit [C.Quasicategory] in
lemma oneHom {a b : Vertex C} (h : Contractible (mappingSpace a b)) : Nonempty (mk a ⟶ mk b) := by
  obtain ⟨d,_⟩ := obtainArrow h
  exact ⟨homMk (edgeOf _ (MappingUniversal.mem d).1 (MappingUniversal.mem d).2)⟩

lemma zeroIso (h : Initial z) (k : Initial z') : Nonempty (mk z ≅ mk z') := by
  obtain ⟨f⟩ := oneHom (h z')
  obtain ⟨g⟩ := oneHom (k z)
  exact ⟨⟨f,g,onlyHom (h _) _ _,onlyHom (k _) _ _⟩⟩

lemma throughZero (hi : Initial z) (ht : Terminal z') (e : mk z ≅ mk z')
    (a : mk x ⟶ mk z) (b : mk z ⟶ mk y) (c : mk x ⟶ mk z') (d : mk z' ⟶ mk y) :
    a ≫ b = c ≫ d := by
  rw [onlyHom (hi y) b (e.hom ≫ d),← Category.assoc,onlyHom (ht x) (a ≫ e.hom) c]

lemma quotientUnique (hi : Initial z) (hi' : Initial z') (ht' : Terminal z')
    (h : QuotientDiagram x y z s) (k : QuotientDiagram x y z' s') :
    Nonempty (mk s ≅ mk s') := by
  obtain ⟨w,p,i,j,r,t,hw,hp,a,b,f,c,ia,ja,⟨l,m,im,jl⟩,u,v,hc,⟨e⟩⟩ := h
  obtain ⟨w',p',i',j',r',t',hw',hp',a',b',f',c',ia',ja',⟨l',m',im',jl'⟩,u',v',hc',⟨e'⟩⟩ := k
  obtain ⟨W,wi,wj⟩ := sumIso hw hw'
  obtain ⟨P,pr,pt⟩ := productIso hp hp'
  obtain ⟨Z⟩ := zeroIso hi hi'
  have ha : homMk a ≫ P.hom = W.hom ≫ homMk a' := by
    apply SumLegs.ext hw <;> apply ProductLegs.ext hp'
    · simp only [Category.assoc,pr,ia,← Category.assoc i W.hom,wi,ia']
    · rw [Category.assoc,Category.assoc,pt,im,← Category.assoc i W.hom,wi,Category.assoc,im',
        ← Category.assoc,← Category.assoc]
      exact throughZero hi ht' Z _ _ _ _
    · rw [Category.assoc,Category.assoc,pr,jl,← Category.assoc j W.hom,wj,Category.assoc,jl',
        ← Category.assoc,← Category.assoc]
      exact throughZero hi ht' Z _ _ _ _
    · simp only [Category.assoc,pt,ja,← Category.assoc j W.hom,wj,ja']
  have hf := spanEquivalent (p := f) (q := f') (a := a) (b := b) (a' := a') (b' := b')
    ⟨u,v⟩ ⟨u',v'⟩ W P Z ha (onlyHom (ht' w) _ _)
  obtain ⟨Q⟩ := apexIso c hc c' hc' hf
  exact ⟨e.symm ≪≫ Q ≪≫ e'⟩

theorem smashUnique {sm sm' : C ⊗ C ⟶ C} (h : Smash sm) (h' : Smash sm') :
    NaturallyEquivalent sm sm' := by
  obtain ⟨z,hi,_,d⟩ := h
  obtain ⟨w,hj,ht,e⟩ := h'
  have := MotMappingCore.exponentials.2 (C ⊗ C) C
  exact quotientUnique (constantInitial _ hi) (constantInitial _ hj) (constantTerminal _ ht) d e

end GeoVolumeTwo.MotPointedSmash.Binary

/- Descent from preservation of binary sums and products of the projections. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Mot.Relations
variable {A B C : SSet.{u+1}}

structure PreservesPair (F : A ⟶ B) (x y : Vertex A) : Prop where
  sum : ∀ {w} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w}, SumLegs i j → SumLegs (send F i) (send F j)
  prod : ∀ {p} {r : mk p ⟶ mk x} {t : mk p ⟶ mk y}, ProductLegs r t →
    ProductLegs (send F r) (send F t)

lemma send_ident (F : A ⟶ B) (x : Vertex A) : send F (𝟙 (mk x)) = 𝟙 _ :=
  (mapHomotopyCategory F).map_id _

lemma mapQuotient {x y z s : Vertex A} (h : QuotientDiagram x y z s)
    (F : A ⟶ B) (hf : Preserves.{u+1,u} F) (pair : PreservesPair F x y) :
    QuotientDiagram (F.app _ x) (F.app _ y) (F.app _ z) (F.app _ s) := by
  obtain ⟨w,p,i,j,r,t,hw,hp,a,b,f,c,ia,ja,⟨l,m,im,jl⟩,u,v,hc,⟨e⟩⟩ := h
  let d : PushoutAt s := ⟨w,p,z,a,b,f,⟨u,v⟩,c,hc,e⟩
  let D := d.image F hf
  refine ⟨F.app _ w,F.app _ p,send F i,send F j,send F r,send F t,pair.sum hw,pair.prod hp,
    a.map F,b.map F,D.f,D.c,?_,?_,⟨send F l,send F m,?_,?_⟩,D.branches.first,D.branches.second,
    D.colim,⟨D.iso⟩⟩
  · rw [← send_hom,← send_comp,← send_comp,ia,send_ident]
  · rw [← send_hom,← send_comp,← send_comp,ja,send_ident]
  · rw [← send_hom,← send_hom,← send_comp,← send_comp,im,send_comp,send_comp]
  · rw [← send_hom,← send_hom,← send_comp,← send_comp,jl,send_comp,send_comp]

lemma initialImage [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B)
    {x y : Vertex A} (hx : Initial x) (hy : Initial y) (h : Initial (F.app _ x)) :
    Initial (F.app _ y) := by
  obtain ⟨i⟩ := zeroIso hx hy
  obtain ⟨e,he⟩ := representative i.hom
  have hi : IsIso (homMk (e.map F)) := by
    rw [← mapHomotopyCategory_map_homMk,he]
    exact (mapHomotopyCategory F).map_isIso i.hom
  exact moveInitial (encode (e.map F)) (encode_src _) (encode_tgt _)
    (by rw [encode,read_name]; exact (good_iff _).mpr hi) h

lemma named_post (f : A ⟶ B) (g : B ⟶ C) :
    ((ihom A).map g).app _ (Named f) = Named (f ≫ g) := by
  have h : name f ≫ (ihom A).map g = name (f ≫ g) := by
    rw [name,← curry_natural_right,Category.assoc]; rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit

lemma named_pre (f : A ⟶ B) (g : B ⟶ C) :
    ((pre f).app C).app _ (Named g) = Named (f ≫ g) := by
  have h : name g ≫ (pre f).app C = name (f ≫ g) := by
    apply uncurry_injective
    rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]; rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit

def PreservesProjections (F : Mapping (A ⊗ A) A ⟶ C) :=
  PreservesPair F (Named (fst A A)) (Named (snd A A))

theorem descent (adj : Based.Expected.adjointPreserves.{u}) [A.Quasicategory]
    [B.Quasicategory] (ha : HasSmallColimits.{u+1,u} A) (hb : HasSmallColimits.{u+1,u} B)
    (L : A ⟶ B) (R : B ⟶ A) (h : Adj L R)
    {o : Vertex A} (ho : Initial o) (hl : Initial (L.app _ o))
    {raw : A ⊗ A ⟶ A} {sm : B ⊗ B ⟶ B} (hd : Smash raw) (he : Smash sm)
    (post : PreservesProjections ((ihom (A ⊗ A)).map L))
    (preL : PreservesProjections ((pre (L ⊗ₘ L)).app B)) :
    NaturallyEquivalent (raw ≫ L) ((L ⊗ₘ L) ≫ sm) := by
  obtain ⟨z,hi,_,d⟩ := hd
  obtain ⟨w,hj,ht,e⟩ := he
  obtain ⟨hf,hg⟩ := Diagrams.provedPreservation adj ha hb L R h
  have D := mapQuotient d _ hf post
  have E := mapQuotient e _ hg preL
  rw [named_post,named_post,named_post,named_post,SSet.const_comp] at D
  rw [named_pre,named_pre,named_pre,named_pre,SSet.comp_const] at E
  have := MotMappingCore.exponentials.2 (A ⊗ A) B
  exact quotientUnique (constantInitial _ (initialImage L ho hi hl))
    (constantInitial _ hj) (constantTerminal _ ht) D E

end GeoVolumeTwo.MotPointedSmash.Binary

/- Evaluate binary cone legs as actual edges and track their images under a functor. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma eval_post (F : A ⟶ B) (i : Fin 2) :
    (ihom bd).map F ≫ proj B i = proj A i ≫ F := by
  rw [proj_eq,← Category.id_comp ((ihom bd).map F),uncurry_natural_right]
  rfl

def point (p : bd ⟶ A) (i : Fin 2) : Vertex A := (proj A i).app _ (Named p)
lemma point_map (F : A ⟶ B) (p : bd ⟶ A) (i : Fin 2) : point (p ≫ F) i = F.app _ (point p i) := by
  unfold point
  rw [← named_post]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eval_post F i) _) _

def inEdge {p : bd ⟶ A} (c : Vertex (cocones p)) (i : Fin 2) :
    Edge (point p i) (foot c) :=
  ⟨(proj A i).app _ (component c).edge, (δ_naturality_apply _ _ _).symm.trans
    (congrArg ((proj A i).app _) (component c).src_eq),
    (δ_naturality_apply _ _ _).symm.trans
      ((congrArg ((proj A i).app _) (component c).tgt_eq).trans (at_diag i (foot c)))⟩

def outEdge {p : bd ⟶ A} (c : Vertex (cones p)) (i : Fin 2) :
    Edge (foot c) (point p i) :=
  ⟨(proj A i).app _ (component c).edge, (δ_naturality_apply _ _ _).symm.trans
    ((congrArg ((proj A i).app _) (component c).src_eq).trans (at_diag i (foot c))),
    (δ_naturality_apply _ _ _).symm.trans
      (congrArg ((proj A i).app _) (component c).tgt_eq)⟩

lemma adjust_right {x y z : Vertex C} (e : Edge x y) (f : Edge x z) (h : e.edge = f.edge)
    (k : y = z) : homMk e ≫ eqToHom (congrArg mk k) = homMk f := by
  subst z
  rw [eqToHom_refl,Category.comp_id,show e = f from Edge.ext h]

lemma adjust_left {x y z : Vertex C} (e : Edge y x) (f : Edge z x) (h : e.edge = f.edge)
    (k : z = y) : eqToHom (congrArg mk k) ≫ homMk e = homMk f := by
  subst z
  rw [eqToHom_refl,Category.id_comp,show e = f from Edge.ext h]

lemma in_hom {p : bd ⟶ A} (c : Vertex (cocones p)) (i : Fin 2) :
    injectLeg (x := Named p) (a := foot c) i (homMk (component c)) = homMk (inEdge c i) :=
  adjust_right ((component c).map (proj A i)) (inEdge c i) rfl (at_diag i (foot c))

lemma out_hom {p : bd ⟶ A} (c : Vertex (cones p)) (i : Fin 2) :
    projectLeg (x := Named p) (a := foot c) i (homMk (component c)) = homMk (outEdge c i) :=
  adjust_left ((component c).map (proj A i)) (outEdge c i) rfl (at_diag i (foot c)).symm

lemma in_map (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cocones p)) (i : Fin 2) :
    (inEdge ((mapCocone p F).app _ c) i).edge = F.app _ (inEdge c i).edge := by
  have eq : (component ((mapCocone p F).app _ c)).edge =
      ((ihom bd).map F).app _ (component c).edge := by
    refine Eq.trans ?_ (readAct (SSet.const (bar c)) ((ihom bd).map F))
    rw [SSet.const_comp]; rfl
  unfold inEdge
  change (proj B i).app _ (component ((mapCocone p F).app _ c)).edge = _
  rw [eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eval_post F i) _) (component c).edge

lemma out_map (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cones p)) (i : Fin 2) :
    (outEdge ((mapCone p F).app _ c) i).edge = F.app _ (outEdge c i).edge := by
  have eq : (component ((mapCone p F).app _ c)).edge =
      ((ihom bd).map F).app _ (component c).edge := by
    refine Eq.trans ?_ (readAct (SSet.const (bar c)) ((ihom bd).map F))
    rw [SSet.const_comp]; rfl
  unfold outEdge
  change (proj B i).app _ (component ((mapCone p F).app _ c)).edge = _
  rw [eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (eval_post F i) _) (component c).edge

end GeoVolumeTwo.MotPointedSmash.Binary

/- Transport binary universal properties to the homotopy category. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma sumOfColimit [A.Quasicategory] {p : bd ⟶ A} (c : Vertex (cocones p)) (hc : Mot.IsColimit p c) :
    SumLegs (homMk (inEdge c 0)) (homMk (inEdge c 1)) := by
  have := MotMappingCore.exponentials.2 bd A
  let m : mk (Named p) ⟶ mk ((diagonal bd A).app _ (foot c)) := homMk (component c)
  intro b l r
  obtain ⟨k,h,j⟩ := inject_pair (x := Named p) (a := b) l r
  apply uniqueOf (universal c hc b k)
  intro f
  change (m ≫ send (diagonal bd A) f = k) ↔ _
  erw [← in_hom,← in_hom]
  constructor
  · intro e
    exact ⟨(inject_comp 0 m f).symm.trans ((congrArg (injectLeg 0) e).trans h),
      (inject_comp 1 m f).symm.trans ((congrArg (injectLeg 1) e).trans j)⟩
  · rintro ⟨u,v⟩
    exact inject_ext ((inject_comp 0 m f).trans (u.trans h.symm))
      ((inject_comp 1 m f).trans (v.trans j.symm))

lemma productOfLimit [A.Quasicategory] {p : bd ⟶ A} (c : Vertex (cones p)) (hc : Mot.IsLimit p c) :
    ProductLegs (homMk (outEdge c 0)) (homMk (outEdge c 1)) := by
  have := MotMappingCore.exponentials.2 bd A
  let m : mk ((diagonal bd A).app _ (foot c)) ⟶ mk (Named p) := homMk (component c)
  intro b l r
  obtain ⟨k,h,j⟩ := project_pair (x := Named p) (a := b) l r
  apply uniqueOf (liftTo (v := name p) (g := diagonal bd A) c hc b k)
  intro f
  change (send (diagonal bd A) f ≫ m = k) ↔ _
  erw [← out_hom,← out_hom]
  constructor
  · intro e
    exact ⟨(project_comp 0 m f).symm.trans ((congrArg (projectLeg 0) e).trans h),
      (project_comp 1 m f).symm.trans ((congrArg (projectLeg 1) e).trans j)⟩
  · rintro ⟨u,v⟩
    exact project_ext ((project_comp 0 m f).trans (u.trans h.symm))
      ((project_comp 1 m f).trans (v.trans j.symm))

lemma mapSum [B.Quasicategory] (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cocones p))
    (h : Mot.IsColimit _ ((mapCocone p F).app _ c)) :
    SumLegs (send F (homMk (inEdge c 0))) (send F (homMk (inEdge c 1))) := by
  have aux {x y x' y' w : Vertex B} (a : Edge x w) (b : Edge y w) (a' : Edge x' w) (b' : Edge y' w)
      (hx : x = x') (hy : y = y') (l : a.edge = a'.edge) (r : b.edge = b'.edge)
      (s : SumLegs (homMk a) (homMk b)) : SumLegs (homMk a') (homMk b') := by
    subst x' y'
    rwa [← show a = a' from Edge.ext l,← show b = b' from Edge.ext r]
  exact aux _ _ ((inEdge c 0).map F) ((inEdge c 1).map F) (point_map F p 0) (point_map F p 1)
    (in_map F c 0) (in_map F c 1) (sumOfColimit _ h)

lemma mapProduct [B.Quasicategory] (F : A ⟶ B) {p : bd ⟶ A} (c : Vertex (cones p))
    (h : Mot.IsLimit _ ((mapCone p F).app _ c)) :
    ProductLegs (send F (homMk (outEdge c 0))) (send F (homMk (outEdge c 1))) := by
  have aux {x y x' y' w : Vertex B} (a : Edge w x) (b : Edge w y) (a' : Edge w x') (b' : Edge w y')
      (hx : x = x') (hy : y = y') (l : a.edge = a'.edge) (r : b.edge = b'.edge)
      (s : ProductLegs (homMk a) (homMk b)) : ProductLegs (homMk a') (homMk b') := by
    subst x' y'
    rwa [← show a = a' from Edge.ext l,← show b = b' from Edge.ext r]
  exact aux _ _ ((outEdge c 0).map F) ((outEdge c 1).map F) (point_map F p 0) (point_map F p 1)
    (out_map F c 0) (out_map F c 1) (productOfLimit _ h)

end GeoVolumeTwo.MotPointedSmash.Binary

/- A single preserved universal cone and cocone suffice for every choice of legs. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border
variable {A B C : SSet.{u+1}}

lemma sum_change {x y w z : Vertex A} {i : mk x ⟶ mk w} {j : mk y ⟶ mk w}
    (h : SumLegs i j) (e : mk w ≅ mk z) : SumLegs (i ≫ e.hom) (j ≫ e.hom) := by
  intro b a d
  obtain ⟨f,⟨l,r⟩,k⟩ := h b a d
  refine ⟨e.inv ≫ f,⟨by simp [l],by simp [r]⟩,?_⟩
  rintro g ⟨u,v⟩
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact k _ ⟨(Category.assoc _ _ _).symm.trans u,(Category.assoc _ _ _).symm.trans v⟩

lemma product_change {x y w z : Vertex A} {i : mk w ⟶ mk x} {j : mk w ⟶ mk y}
    (h : ProductLegs i j) (e : mk z ≅ mk w) : ProductLegs (e.hom ≫ i) (e.hom ≫ j) := by
  intro b a d
  obtain ⟨f,⟨l,r⟩,k⟩ := h b a d
  refine ⟨f ≫ e.inv,⟨by simp [l],by simp [r]⟩,?_⟩
  rintro g ⟨u,v⟩
  apply (cancel_mono e.hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact k _ ⟨(Category.assoc _ _ _).trans u,(Category.assoc _ _ _).trans v⟩

def sendIso (F : A ⟶ B) {a b : Vertex A} (e : mk a ≅ mk b) :
    mk (F.app _ a) ≅ mk (F.app _ b) := (mapHomotopyCategory F).mapIso e

lemma preserved [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B)
    (col : ∀ p : bd ⟶ A, ∃ c, Mot.IsColimit p c ∧ Mot.IsColimit _ ((mapCocone p F).app _ c))
    (lim : ∀ p : bd ⟶ A, ∃ c, Mot.IsLimit p c ∧ Mot.IsLimit _ ((mapCone p F).app _ c))
    (x y : Vertex A) : PreservesPair F x y := by
  obtain ⟨p,h,k⟩ := pairDiagram x y
  subst x y
  constructor
  · intro w i j s
    obtain ⟨c,hc,mc⟩ := col p
    obtain ⟨e,l,r⟩ := sumIso (sumOfColimit c hc) s
    have v := sum_change (mapSum F c mc) (sendIso F e)
    change SumLegs (_ ≫ send F e.hom) (_ ≫ send F e.hom) at v
    erw [← send_comp,← send_comp,l,r] at v
    exact v
  · intro w i j s
    obtain ⟨c,hc,mc⟩ := lim p
    obtain ⟨e,l,r⟩ := productIso s (productOfLimit c hc)
    have v := product_change (mapProduct F c mc) (sendIso F e)
    change ProductLegs (send F e.hom ≫ _) (send F e.hom ≫ _) at v
    erw [← send_comp,← send_comp,l,r] at v
    exact v

end GeoVolumeTwo.MotPointedSmash.Binary

/- Binary limits are computed pointwise. Apply this and the colimit calculation to the two functors used in descent. -/
namespace GeoVolumeTwo.MotPointedSmash.Diagrams
open Mot Mot.Based SSet MotMappingCore Pointwise Mot.MappingUniversal MotMappingPointwise
open Mot.MappingCore Mot.Relations
variable {A B C D J K : SSet.{u+1}}

def LimitsOf (J C : SSet.{u+1}) := ∀ f : J ⟶ C, ∃ c, Mot.IsLimit f c

def CarriesLimit (f : J ⟶ C) (c : Vertex (cones f)) (p : C ⟶ D) :=
  Mot.IsLimit _ ((mapCone f p).app _ c)

lemma carries_limit_comp (f : J ⟶ A) (c : Vertex (cones f)) (p : A ⟶ B) (q : B ⟶ C) :
    CarriesLimit (f ≫ p) ((mapCone f p).app _ c) q ↔ CarriesLimit f c (p ≫ q) := by
  have eq : mapCone f p ≫ mapCone (f ≫ p) q = mapCone f (p ≫ q) := by
    apply over_ext
    · rfl
    · change (leg _ _ ≫ act ((ihom J).map p)) ≫ act ((ihom J).map q) =
        leg _ _ ≫ act ((ihom J).map (p ≫ q))
      rw [Category.assoc,act,act,act,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  unfold CarriesLimit
  rw [← eq]
  rfl

lemma pointwise_lim [C.Quasicategory] (hc : LimitsOf J C) (f : J ⟶ Mapping K C)
    (c : Vertex (cones f)) :
    Mot.IsLimit f c ↔ ∀ k : Vertex K, CarriesLimit f c (evaluate C k) := by
  obtain ⟨d,t,w⟩ := Family.jointOfFamily 1 f hc
  have u (k : Vertex K) : CarriesLimit f d (evaluate C k) := by
    obtain ⟨b,l,r,h⟩ := w k
    exact (imageCone_iff _ _ _).mp ⟨b,⟨l,r⟩,h⟩
  rw [limitDetection f d t u c]
  exact forall_congr' fun k => imageCone_iff _ _ _

lemma postLimit [A.Quasicategory] [B.Quasicategory] (ha : LimitsOf J A) (hb : LimitsOf J B)
    (p : A ⟶ B) (hp : ∀ (f : J ⟶ A) c, Mot.IsLimit f c → CarriesLimit f c p)
    (f : J ⟶ Mapping K A) (c : Vertex (cones f)) (h : Mot.IsLimit f c) :
    CarriesLimit f c ((ihom K).map p) := by
  apply (pointwise_lim hb _ _).mpr
  intro k
  rw [carries_limit_comp,evaluate_post,← carries_limit_comp]
  exact hp _ _ ((pointwise_lim ha _ _).mp h k)

lemma preLimit [C.Quasicategory] (hc : LimitsOf J C) (p : A ⟶ K)
    (f : J ⟶ Mapping K C) (c : Vertex (cones f)) (h : Mot.IsLimit f c) :
    CarriesLimit f c ((pre p).app C) := by
  apply (pointwise_lim hc _ _).mpr
  intro k
  rw [carries_limit_comp,eval_pre]
  exact (pointwise_lim hc _ _).mp h _

open MotMappingPointwise.Border Binary

lemma pairPostFunctor [A.Quasicategory] [B.Quasicategory] (K : SSet.{u+1})
    (ac : ColimitsOf bd A) (bc : ColimitsOf bd B) (al : LimitsOf bd A) (bl : LimitsOf bd B)
    (p : A ⟶ B) (hc : Preserves.{u+1,u} p)
    (hl : ∀ (f : bd ⟶ A) c, Mot.IsLimit f c → CarriesLimit f c p)
    (x y : Vertex (Mapping K A)) : PreservesPair ((ihom K).map p) x y := by
  have := MotMappingCore.exponentials.2 K A
  have := MotMappingCore.exponentials.2 K B
  apply preserved
  · intro f
    obtain ⟨d,h,_⟩ := Family.jointOfFamily 0 f ac
    exact ⟨d,h,post ac bc p (fun g e k => (imageCocone_iff _ _ _).mp
      (hc bd (by infer_instance) g e k)) f d h⟩
  · intro f
    obtain ⟨d,h,_⟩ := Family.jointOfFamily 1 f al
    exact ⟨d,h,postLimit al bl p hl f d h⟩

lemma pairPreFunctor [C.Quasicategory] (ac : ColimitsOf bd C) (al : LimitsOf bd C)
    (p : A ⟶ K) (x y : Vertex (Mapping K C)) : PreservesPair ((pre p).app C) x y := by
  have := MotMappingCore.exponentials.2 K C
  have := MotMappingCore.exponentials.2 A C
  apply preserved
  · intro f
    obtain ⟨d,h,_⟩ := Family.jointOfFamily 0 f ac
    exact ⟨d,h,precompose ac p f d h⟩
  · intro f
    obtain ⟨d,h,_⟩ := Family.jointOfFamily 1 f al
    exact ⟨d,h,preLimit al p f d h⟩

end GeoVolumeTwo.MotPointedSmash.Diagrams

/- Apply the comparison to a pointed reflection preserving binary limits. -/
namespace GeoVolumeTwo.MotPointedSmash.Binary
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Mot.Relations
variable {A B C : SSet.{u+1}}

open Motivic
theorem localizedFromProducts (gen : Based.Expected.generation.{u}) (adj : Based.Expected.adjointPreserves.{u})
    {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)) (ht : Terminal t)
    (loc : ∃ z : Vertex (H M), (inclusion M).app _ z = t) :
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Based.Under t ⟶ Based.Under y) (R : Based.Under y ⟶ Based.Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ Based.forget y = Based.forget t ≫ localization M →
      Adj L R → Mot.Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Based.Under y, Adj F (Based.forget y) →
      HasSmallColimits.{u+1,u} (Based.Under t) →
      (∀ f : Border.bd ⟶ Based.Under t, ∃ c, Mot.IsLimit f c) →
      (∀ f : Border.bd ⟶ Based.Under y, ∃ c, Mot.IsLimit f c) →
      (∀ (f : Border.bd ⟶ Based.Under t) c, Mot.IsLimit f c → Diagrams.CarriesLimit f c L) →
      ∃ (raw : Based.Under t ⊗ Based.Under t ⟶ Based.Under t)
        (sm : Based.Under y ⊗ Based.Under y ⟶ Based.Under y),
        Smash raw ∧ Smash sm ∧ NaturallyEquivalent (raw ≫ L) ((L ⊗ₘ L) ≫ sm) := by
  intro y hy L R s o a full F fr hc p q limit
  obtain ⟨_,hP,_⟩ := M.ambient.1.1
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  have h := (gen M t ht loc hy L R s o a full F fr).1.2
  obtain ⟨raw,d⟩ := underSmash ht hc p
  obtain ⟨sm,e⟩ := underSmash hy h q
  have : (Based.Under t).Quasicategory := Pointwise.pathsQuasi _ _
  have : (Based.Under y).Quasicategory := Pointwise.pathsQuasi _ _
  have i : Initial (L.app _ (origin t)) := by
    rw [origin_map (localization M) t L s o]
    exact originInitial _
  have l : PreservesProjections ((ihom (Based.Under t ⊗ Based.Under t)).map L) :=
    Diagrams.pairPostFunctor _ (hc _ (by infer_instance)) (h _ (by infer_instance)) p q L
      (adj a) limit _ _
  have r : PreservesProjections ((pre (L ⊗ₘ L)).app (Based.Under y)) :=
    Diagrams.pairPreFunctor (h _ (by infer_instance)) q _ _ _
  exact ⟨raw,sm,d,e,descent adj hc h L R a (originInitial t) i d e l r⟩

end GeoVolumeTwo.MotPointedSmash.Binary

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A C J K T : SSet.{u+1}} {t : Vertex C}

lemma underLiftTerminal [C.Quasicategory] (x : Vertex C) (h : Terminal x) (t : Vertex C) :
    ∃ d : Vertex (Based.Under t), Terminal d ∧ foot d = x := by
  obtain ⟨a,_⟩ := obtainArrow (h t)
  let e := edgeOf _ (MappingUniversal.mem a).1 (MappingUniversal.mem a).2
  have s : t = (SSet.const (X := C) t).app _ x := (constVertex t x).symm
  let i : Edge ((SSet.const (X := C) t).app _ x) x := s ▸ e
  let d := Binary.pathVertex (f := SSet.const t) (g := 𝟙 C) x i
  exact ⟨d,underTerminal d h,rfl⟩

def inDiagrams (J : SSet.{u+1}) (t : Vertex C) := (diagonal J C).app _ t

def pointing (J : SSet.{u+1}) (t : Vertex C) : Mapping J (Based.Under t) ⟶ Arr (Mapping J C) :=
  curry (curry (inter J Δ[1] _ ≫ uncurry (uncurry ((ihom J).map (sectionMap t)))))

lemma cross_point (p : T ⟶ Mapping J (Based.Under t)) :
    cross (p ≫ pointing J t) = uncurry p ≫ sectionMap t := by
  rw [crossPre,pointing,cross,uncurry_curry,uncurry_curry,← Category.assoc,twice,
    Category.id_comp,curry_uncurry,← uncurry_natural_left,uncurry_natural_right]

lemma pointing_ends (p : T ⟶ Mapping J (Based.Under t)) :
    (p ≫ pointing J t) ≫ src _ = SSet.const (inDiagrams J t) ∧
    (p ≫ pointing J t) ≫ tgt _ = p ≫ (ihom J).map (Based.forget t) := by
  constructor <;> apply uncurry_injective
  · rw [src,← crossEnd,cross_point,(endsOf (uncurry p)).1,comp_const,inDiagrams,
        ← SSet.const_comp,diagonal,uncurry_natural_left,uncurry_curry]
    rfl
  · rw [tgt,← crossEnd,cross_point,(endsOf (uncurry p)).2,Category.comp_id,uncurry_natural_right]

def forgetPoint (J : SSet.{u+1}) (t : Vertex C) :
    Mapping J (Based.Under t) ⟶ Based.Under (inDiagrams J t) :=
  pack ((ihom J).map (Based.forget t)) (pointing J t)
    (by rw [comp_const]; simpa only [Category.id_comp] using (pointing_ends (𝟙 _)).1)
    (by rw [Category.comp_id]; simpa only [Category.id_comp] using (pointing_ends (𝟙 _)).2)

lemma diagramExt {p q : T ⟶ Mapping J (Based.Under t)}
    (h : p ≫ forgetPoint J t = q ≫ forgetPoint J t) : p = q := by
  apply uncurry_injective
  apply over_ext
  · change uncurry p ≫ Based.forget t = uncurry q ≫ Based.forget t
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry (congrArg (· ≫ Based.forget _) h)
  · change uncurry p ≫ sectionMap t = uncurry q ≫ sectionMap t
    rw [← cross_point,← cross_point]
    exact congrArg cross (congrArg (· ≫ sectionMap _) h)

lemma diagramLift (p : T ⟶ Based.Under (inDiagrams J t)) :
    ∃ q, q ≫ forgetPoint J t = p := by
  let a := p ≫ Based.forget _
  let e := p ≫ sectionMap _
  have s : e ≫ src _ = SSet.const (inDiagrams J t) := (endsOf p).1.trans (comp_const _ _)
  have r : e ≫ tgt _ = a := (endsOf p).2
  let d : J ⊗ T ⟶ Based.Under t := pack (uncurry a) (cross e)
    (by rw [src,crossEnd,s,comp_const,inDiagrams,← SSet.const_comp,diagonal,uncurry_natural_left,
          uncurry_curry]; rfl)
    (by rw [tgt,crossEnd,r,Category.comp_id])
  refine ⟨curry d,?_⟩
  apply over_ext
  · change curry d ≫ (ihom J).map (Based.forget t) = a
    rw [← curry_natural_right]
    exact curry_uncurry a
  · change curry d ≫ pointing J t = e
    apply crossInj
    rw [cross_point,uncurry_curry]
    rfl

def diagramIso (J : SSet.{u+1}) (t : Vertex C) :
    Mapping J (Based.Under t) ≅ Based.Under (inDiagrams J t) :=
  let h := diagramLift (𝟙 (Based.Under (inDiagrams J t)))
  ⟨forgetPoint J t,h.choose,diagramExt (by rw [Category.assoc,h.choose_spec,Category.comp_id,Category.id_comp]),
    h.choose_spec⟩

lemma diagPoint (J : SSet.{u+1}) (t : Vertex C) :
    diagonal J (Based.Under t) ≫ pointing J t = sectionMap t ≫ act (diagonal J C) := by
  apply crossInj
  rw [cross_point,diagonal,uncurry_curry,cross,act,uncurry_natural_right,uncurry_natural_left,
    diagonal,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry]
  rfl

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A C J K T : SSet.{u+1}} {t : Vertex C}
open Binary

def pointEdge (a : Vertex (Based.Under t)) : Edge t (foot a) :=
  edgeOf (SSet.const (bar a)) (by rw [(barEnds a _).1,comp_const]) (barEnds a _).2

lemma pointEdge_encode (a : Vertex (Based.Under t)) :
    encode (pointEdge a) = SSet.const (bar a) := encodeOf _ _ _

lemma pointedEdge [C.Quasicategory] {a b : Vertex (Based.Under t)} (e : Edge (foot a) (foot b))
    (h : homMk (pointEdge a) ≫ homMk e = homMk (pointEdge b)) :
    ∃ u : Edge a b, u.map (Based.forget t) = e := by
  obtain ⟨q,s,r,l,k⟩ := squareOfEq (pointEdge a) e (.id t) (pointEdge b)
    (by rw [homMk_id,Category.id_comp,h])
  rw [pointEdge_encode] at s r
  have l' : q ≫ act (src C) = encode e ≫ act (SSet.const (X := C) t) := by
    rw [l,show encode (.id t) = ident t from read_inj (by rw [encode,read_name,readIdent]; rfl)]
    apply uncurry_injective
    rw [ident,uncurry_curry,act,uncurry_natural_right,comp_const]
  obtain ⟨v,hv,kv⟩ := bundle (g := 𝟙 C) (encode e) q l' (by rw [k]; rfl)
  have p : v ≫ src _ = SSet.const a := by
    apply over_ext
    · erw [src,← ev,hv,encode_src,const_comp]; rfl
    · erw [src,← ev,kv,s,const_comp]; rfl
  have z : v ≫ tgt _ = SSet.const b := by
    apply over_ext
    · erw [tgt,← ev,hv,encode_tgt,const_comp]; rfl
    · erw [tgt,← ev,kv,r,const_comp]; rfl
  refine ⟨edgeOf v p z,?_⟩
  apply Edge.ext
  change (Based.forget t).app _ (readSimplex v) = _
  erw [← readAct,hv,encode,read_name]; rfl

lemma mkPoint {x : Vertex C} (e : Edge t x) :
    ∃ u : Vertex (Based.Under t), foot u = x ∧ (pointEdge u).edge = e.edge := by
  let a : Edge ((SSet.const (X := C) t).app _ x) x :=
    ⟨e.edge,e.src_eq.trans (constVertex _ _).symm,e.tgt_eq⟩
  let u := pathVertex (f := SSet.const t) (g := 𝟙 C) x a
  refine ⟨u,rfl,?_⟩
  change readSimplex (SSet.const ((encode a).app _ PUnit.unit)) = _
  rw [ptConst,encode,read_name]; rfl

lemma fp_bar (p : Vertex (Mapping J (Based.Under t))) :
    bar ((forgetPoint J t).app _ p) = (pointing J t).app _ p := rfl

lemma fp_foot (p : Vertex (Mapping J (Based.Under t))) :
    foot ((forgetPoint J t).app _ p) = ((ihom J).map (Based.forget t)).app _ p := rfl

lemma diag_section (J : SSet.{u+1}) (a : Vertex (Based.Under t)) :
    (pointEdge ((forgetPoint J t).app _ ((diagonal J _).app _ a))).edge =
      (diagonal J C).app _ (pointEdge a).edge := by
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app (diagPoint J t) _) a
  change (pointing J t).app _ ((diagonal J _).app _ a) =
      (act (diagonal J C)).app _ (sectionMap t |>.app _ a) at k
  change readSimplex (SSet.const (bar _)) = (diagonal J C).app _ (readSimplex (SSet.const (bar a)))
  rw [fp_bar,k,← readAct,const_comp]
  rfl

lemma diag_foot (J : SSet.{u+1}) (a : Vertex (Based.Under t)) :
    foot ((forgetPoint J t).app _ ((diagonal J _).app _ a)) =
      (diagonal J C).app _ (foot a) := by
  rw [fp_foot]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat J (Based.forget t)).symm _) a

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A C J K T : SSet.{u+1}} {t : Vertex C}
open Binary
lemma overIso [C.Quasicategory] (i : A ≅ Based.Under t) (x y : Vertex A)
    {a b : Vertex C} (l : Edge t a) (r : Edge t b) (e : Edge a b)
    (p : foot (i.hom.app _ x) = a) (q : foot (i.hom.app _ y) = b)
    (u : (pointEdge (i.hom.app _ x)).edge = l.edge)
    (v : (pointEdge (i.hom.app _ y)).edge = r.edge)
    (w : homMk l ≫ homMk e = homMk r) :
    ∃ d : Edge x y, (i.hom ≫ Based.forget t).app _ d.edge = e.edge := by
  subst a b
  rw [← show pointEdge (i.hom.app _ x) = l from Edge.ext u,
      ← show pointEdge (i.hom.app _ y) = r from Edge.ext v] at w
  obtain ⟨d,h⟩ := pointedEdge e w
  have m (z : Vertex A) : i.inv.app _ (i.hom.app _ z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) z
  refine ⟨⟨(d.map i.inv).edge,(d.map i.inv).src_eq.trans (m x),(d.map i.inv).tgt_eq.trans (m y)⟩,?_⟩
  have k : i.hom.app _ (i.inv.app _ d.edge) = d.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id _) d.edge
  exact (congrArg ((Based.forget t).app _) k).trans (congrArg Edge.edge h)

lemma fromDiagonal [C.Quasicategory] (J : SSet.{u+1}) (x : Vertex (Based.Under t))
    (y : Vertex (Mapping J (Based.Under t))) {b : Vertex (Mapping J C)}
    (r : Edge (inDiagrams J t) b) (e : Edge ((diagonal J C).app _ (foot x)) b)
    (q : foot ((forgetPoint J t).app _ y) = b)
    (v : (pointEdge ((forgetPoint J t).app _ y)).edge = r.edge)
    (w : homMk ((pointEdge x).map (diagonal J C)) ≫ homMk e = homMk r) :
    ∃ d : Edge ((diagonal J _).app _ x) y,
      ((ihom J).map (Based.forget t)).app _ d.edge = e.edge := by
  have := MotMappingCore.exponentials.2 J C
  obtain ⟨d,h⟩ := overIso (diagramIso J t) ((diagonal J _).app _ x) y
    ((pointEdge x).map (diagonal J C)) r e (diag_foot J x) q (diag_section J x) v w
  exact ⟨d,h⟩

lemma liftEdge [C.Quasicategory] (J : SSet.{u+1}) (y : Vertex (Mapping J (Based.Under t)))
    {a : Vertex C} {b : Vertex (Mapping J C)} (r : Edge (inDiagrams J t) b)
    (e : Edge ((diagonal J C).app _ a) b) (l : Edge t a)
    (q : foot ((forgetPoint J t).app _ y) = b)
    (v : (pointEdge ((forgetPoint J t).app _ y)).edge = r.edge)
    (w : homMk (l.map (diagonal J C)) ≫ homMk e = homMk r) :
    ∃ (x : Vertex (Based.Under t)) (d : Edge ((diagonal J _).app _ x) y),
      foot x = a ∧ ((ihom J).map (Based.forget t)).app _ d.edge = e.edge := by
  obtain ⟨x,h,k⟩ := mkPoint l
  subst a
  rw [← show pointEdge x = l from Edge.ext k] at w
  obtain ⟨d,m⟩ := fromDiagonal J x y r e q v w
  exact ⟨x,d,rfl,m⟩

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A C J K T : SSet.{u+1}} {t : Vertex C}
open Binary
lemma liftOver [C.Quasicategory] (f : J ⟶ Based.Under t)
    (c : Vertex (cones (f ≫ Based.forget t))) (hc : Mot.IsLimit _ c) :
    ∃ (x : Vertex (Based.Under t)) (d : Edge ((diagonal J _).app _ x) (Named f)),
      foot x = foot c ∧ ((ihom J).map (Based.forget t)).app _ d.edge = (component c).edge := by
  have := MotMappingCore.exponentials.2 J C
  have q : foot ((forgetPoint J t).app _ (Named f)) = Named (f ≫ Based.forget t) :=
    (fp_foot _).trans (named_post _ _)
  let v := pointEdge ((forgetPoint J t).app _ (Named f))
  let r : Edge (inDiagrams J t) (Named (f ≫ Based.forget t)) :=
    ⟨v.edge,v.src_eq,v.tgt_eq.trans q⟩
  obtain ⟨h,eq,_⟩ := liftTo (v := name (f ≫ Based.forget t)) (g := diagonal J C) c hc t (homMk r)
  obtain ⟨l,hl⟩ := representative h
  rw [← hl] at eq
  exact liftEdge J (Named f) r (component c) l q rfl eq

lemma extCone {f : J ⟶ C} {c d : Vertex (cones f)} (h : foot c = foot d)
    (k : (component c).edge = (component d).edge) : c = d := by
  apply Subtype.ext
  apply Prod.ext h
  have eq : SSet.const (X := pt) (bar c) = SSet.const (bar d) := read_inj k
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app eq (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at e
  exact e

lemma mapComponent (p : A ⟶ C) {f : J ⟶ A} (c : Vertex (cones f)) :
    (component ((mapCone f p).app _ c)).edge =
      ((ihom J).map p).app _ (component c).edge := by
  refine Eq.trans ?_ (readAct (SSet.const (bar c)) ((ihom J).map p))
  rw [const_comp]; rfl

/-- A limit cone admits a pointing over the given diagram. The lemma
`reflects` below proves terminality of any such lift. -/
lemma liftCone [C.Quasicategory] (f : J ⟶ Based.Under t)
    (c : Vertex (cones (f ≫ Based.forget t))) (hc : Mot.IsLimit _ c) :
    ∃ d, (mapCone f (Based.forget t)).app _ d = c := by
  obtain ⟨x,e,h,k⟩ := liftOver f c hc
  let d := pathVertex (f := diagonal J _) (g := fixedDiagram f) x e
  refine ⟨d,extCone h ?_⟩
  erw [mapComponent (f := f) (Based.forget t) d]
  unfold d
  erw [componentPath]
  exact k

lemma rawLimits (J : SSet.{u+1}) (h : Small.{u} J.N) (k : Type u) [Field k] :
    Diagrams.LimitsOf J (Motivic.P k) := by
  have := MotMappingCore.spaces.{u}.1
  intro f
  obtain ⟨c,hc,_⟩ := Family.jointOfFamily 1 f (MotMappingExistence.completeSpaces.1 J h)
  exact ⟨c,hc⟩

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A C J K T : SSet.{u+1}} {t : Vertex C}
open Diagrams
lemma detection [C.Quasicategory] (f : J ⟶ Based.Under t)
    (d : Vertex (cones f)) (hd : Mot.IsLimit f d) (h : CarriesLimit f d (Based.forget t))
    (c : Vertex (cones f)) : Mot.IsLimit f c ↔ CarriesLimit f c (Based.forget t) := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have := MotMappingCore.exponentials.2 J (Based.Under t)
  have := MotMappingCore.exponentials.2 J C
  have : (cones f).Quasicategory := pathsQuasi _ _
  have : (cones (f ≫ Based.forget t)).Quasicategory := pathsQuasi _ _
  refine (detectUniversal 1 (fun _ : PUnit.{u+2} => mapCone f (Based.forget t)) ?_ d hd
    (fun _ => h) c).trans ⟨fun a => a PUnit.unit, fun a _ => a⟩
  intro e he
  apply pathsGood
  apply pathsGood
  exact good_map (base (diagonal J C) (fixedDiagram (f ≫ Based.forget t))) (he PUnit.unit)

lemma limits [C.Quasicategory] (hc : LimitsOf J C)
    (reflects : ∀ (f : J ⟶ Based.Under t) c, CarriesLimit f c (Based.forget t) → Mot.IsLimit f c) :
    LimitsOf J (Based.Under t) ∧
      ∀ (f : J ⟶ Based.Under t) c, Mot.IsLimit f c ↔ CarriesLimit f c (Based.forget t) := by
  have ex (f : J ⟶ Based.Under t) : ∃ c, CarriesLimit f c (Based.forget t) := by
    obtain ⟨c,h⟩ := hc (f ≫ Based.forget t)
    obtain ⟨d,e⟩ := liftCone f c h
    exact ⟨d,by unfold CarriesLimit; rwa [e]⟩
  constructor
  · intro f
    obtain ⟨d,h⟩ := ex f
    exact ⟨d,reflects f d h⟩
  · intro f
    obtain ⟨d,h⟩ := ex f
    exact detection f d (reflects f d h) h

lemma preservation {y : Vertex A} (p : C ⟶ A) (L : Based.Under t ⟶ Based.Under y)
    (eq : L ≫ Based.forget y = Based.forget t ≫ p)
    (source : ∀ (f : J ⟶ Based.Under t) c, Mot.IsLimit f c ↔ CarriesLimit f c (Based.forget t))
    (target : ∀ (f : J ⟶ Based.Under y) c, Mot.IsLimit f c ↔ CarriesLimit f c (Based.forget y))
    (hp : ∀ (f : J ⟶ C) c, Mot.IsLimit f c → CarriesLimit f c p)
    (f : J ⟶ Based.Under t) (c : Vertex (cones f)) (h : Mot.IsLimit f c) :
    CarriesLimit f c L := by
  apply (target _ _).mpr
  rw [carries_limit_comp,eq,← carries_limit_comp]
  exact hp _ _ ((source f c).mp h)

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family Mot.MappingUniversal.Square
variable {A B C D J K T U : SSet.{u+1}} {t : Vertex C}

def Forward (p : A ⟶ B) : Prop :=
  ∀ ⦃T : SSet.{u+1}⦄ (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr A)
    (b : T ⟶ Arr B) (x : T ⟶ A), a ≫ src A = S.ι ≫ x → a ≫ act p = S.ι ≫ b →
    b ≫ src B = x ≫ p → ∃ d : T ⟶ Arr A, S.ι ≫ d = a ∧ d ≫ src A = x ∧ d ≫ act p = b

lemma forwardUnder [C.Quasicategory] (t : Vertex C) : Forward (Based.forget t) := by
  intro T S a b x s k l
  obtain ⟨z,h,g,v,m⟩ := fillCol S.ι b t (𝟙 C) (x ≫ sectionMap t)
    (a ≫ act (sectionMap t))
    (by rw [(endsOf x).1,src,ev,comp_const,comp_const])
    (by rw [(endsOf x).2,src,ev,l])
    (by rw [src,ev,s,Category.assoc])
    (by rw [(arrSides a).1,← Category.assoc]; exact congrArg (· ≫ act (SSet.const t)) k)
    (by rw [(arrSides a).2,← Category.assoc]; exact congrArg (· ≫ act (𝟙 C)) k)
  obtain ⟨d,hd,kd⟩ := bundle b z h g
  refine ⟨d,arrExt ?_ ?_,over_ext ?_ ?_,hd⟩
  · rw [Category.assoc,hd]; exact k.symm
  · rw [Category.assoc,kd,m]
  · erw [src,← ev,hd,l]; rfl
  · erw [src,← ev,kd,v]; rfl

lemma patch (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr C) (x y : T ⟶ C)
    (s : a ≫ src C = S.ι ≫ x) (r : a ≫ tgt C = S.ι ≫ y) :
    ∃ d : ((∂Δ[1]).unionProd S : SSet) ⟶ C,
      Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a ∧
      Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds x y) := by
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry a = bd ◁ S.ι ≫ uncurry (pairEnds x y) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ a).mpr ⟨s,r⟩]
  exact ⟨q.desc _ _ e,q.inl_desc _ _ _,q.inr_desc _ _ _⟩

lemma unpatch (S : T.Subcomplex) {a : (S : SSet) ⟶ Arr C} {x y : T ⟶ C}
    {d : ((∂Δ[1]).unionProd S : SSet) ⟶ C}
    (l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a)
    (r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds x y))
    (w : T ⟶ Arr C) (e : ((∂Δ[1]).unionProd S).ι ≫ uncurry w = d) :
    S.ι ≫ w = a ∧ w ≫ src C = x ∧ w ≫ tgt C = y := by
  constructor
  · apply uncurry_injective
    rw [uncurry_natural_left,← Subcomplex.unionProd.ι₁_ι,Category.assoc,e,l]
  · apply (pairIff _ _ _).mp
    apply uncurry_injective
    rw [uncurry_pre_app,← Subcomplex.unionProd.ι₂_ι,Category.assoc,e,r]

lemma patchEq (S : T.Subcomplex) {a : (S : SSet) ⟶ Arr C} {x y : T ⟶ C}
    {d : ((∂Δ[1]).unionProd S : SSet) ⟶ C}
    (l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a)
    (r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds x y))
    (p : C ⟶ D) (w : T ⟶ Arr D)
    (h : a ≫ act p = S.ι ≫ w) (s : w ≫ src D = x ≫ p) (t : w ≫ tgt D = y ≫ p) :
    d ≫ p = ((∂Δ[1]).unionProd S).ι ≫ uncurry w := by
  apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext
  · rw [← Category.assoc,l,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
    change uncurry (a ≫ act p) = _
    rw [h,uncurry_natural_left]
  · rw [← Category.assoc,r,Subcomplex.unionProd.ι₂_ι_assoc,← uncurry_natural_right,
      pairPost,← uncurry_pre_app,(pairIff _ _ _).mpr ⟨s,t⟩]

def transpose (e : T ⟶ Arr (Arr C)) : T ⟶ Arr (Arr C) := curry (cross e)
lemma twiceTranspose (e : T ⟶ Arr (Arr C)) : transpose (transpose e) = e := by
  unfold transpose cross
  rw [uncurry_curry,uncurry_curry,← Category.assoc,twice,Category.id_comp,curry_uncurry,curry_uncurry]
lemma transposePre (e : T ⟶ Arr (Arr C)) (p : U ⟶ T) : transpose (p ≫ e) = p ≫ transpose e := by
  rw [transpose,transpose,crossPre,curry_natural_left]
lemma transposeEnd (e : T ⟶ Arr (Arr C)) (i : Fin 2) :
    transpose e ≫ act (evalAt C 1 i) = e ≫ evalAt _ 1 i := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,transpose,uncurry_curry,crossEnd]
lemma endTranspose (e : T ⟶ Arr (Arr C)) (i : Fin 2) :
    transpose e ≫ evalAt _ 1 i = e ≫ act (evalAt C 1 i) := by
  rw [← transposeEnd,twiceTranspose]
lemma transposePost (e : T ⟶ Arr (Arr C)) (p : C ⟶ D) :
    transpose (e ≫ act (act p)) = transpose e ≫ act (act p) := by
  apply uncurry_injective
  rw [transpose,transpose,uncurry_curry,uncurry_natural_right,uncurry_curry]
  exact swapRight e p

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A B C D J T : SSet.{u+1}} {t : Vertex C}

/-- The lifting property is preserved by an isomorphism of the domain. -/
lemma forwardIso (i : A ≅ B) (p : B ⟶ C) (hp : Forward p) : Forward (i.hom ≫ p) := by
  intro T S a b x s k l
  obtain ⟨d,h,r,w⟩ := hp S (a ≫ act i.hom) b (x ≫ i.hom)
    (by rw [src,ev,s,Category.assoc]) (by rw [actComp,k]) (by rw [Category.assoc,l])
  refine ⟨d ≫ act i.inv,?_,?_,?_⟩
  · rw [← Category.assoc,h,actComp,i.hom_inv_id,act,CategoryTheory.Functor.map_id,Category.comp_id]
  · rw [src,ev,r,Category.assoc,i.hom_inv_id,Category.comp_id]
  · rw [actComp,i.inv_hom_id_assoc,w]

lemma forwardDiagram [C.Quasicategory] (J : SSet.{u+1}) (t : Vertex C) :
    Forward ((ihom J).map (Based.forget t)) := by
  have := MotMappingCore.exponentials.2 J C
  exact forwardIso (diagramIso J t) _ (forwardUnder (inDiagrams J t))

/-- Lift a square with its two vertical sides prescribed. After transposition
these sides are part of the relative subcomplex in the lifting problem. -/
lemma forwardSquare {p : A ⟶ B} (hp : Forward p) (S : T.Subcomplex)
    (a : (S : SSet) ⟶ Arr (Arr A)) (b : T ⟶ Arr (Arr B)) (x y z : T ⟶ Arr A)
    (u : a ≫ src _ = S.ι ≫ x) (v : a ≫ act (act p) = S.ι ≫ b)
    (w : b ≫ src _ = x ≫ act p)
    (ay : a ≫ act (src A) = S.ι ≫ y) (az : a ≫ act (tgt A) = S.ι ≫ z)
    (by' : b ≫ act (src B) = y ≫ act p) (bz : b ≫ act (tgt B) = z ≫ act p)
    (xy : x ≫ src A = y ≫ src A) (xz : x ≫ tgt A = z ≫ src A) :
    ∃ d : T ⟶ Arr (Arr A), S.ι ≫ d = a ∧ d ≫ src _ = x ∧ d ≫ act (act p) = b ∧
      d ≫ act (src A) = y ∧ d ≫ act (tgt A) = z := by
  obtain ⟨q,ql,qr⟩ := patch S (transpose a) y z
    (by rw [src,endTranspose,ay]) (by rw [tgt,endTranspose,az])
  have qs := patchEq S ql qr (src A) x
    (by rw [src,transposeEnd,u]) xy xz
  have qp := patchEq S ql qr (act p) (transpose b)
    (by rw [← transposePost,v,transposePre])
    (by rw [src,endTranspose,by']) (by rw [tgt,endTranspose,bz])
  obtain ⟨d,h,s,r⟩ := hp ((∂Δ[1]).unionProd S) q (uncurry (transpose b)) (uncurry x)
    qs qp (by rw [← uncurry_natural_right,src,transposeEnd,w,act,uncurry_natural_right])
  obtain ⟨h₁,h₂,h₃⟩ := unpatch S ql qr (curry d) (by rw [uncurry_curry,h])
  refine ⟨transpose (curry d),?_,?_,?_,?_,?_⟩
  · rw [← transposePre,h₁,twiceTranspose]
  · rw [src,endTranspose,← curry_natural_right,s,curry_uncurry]
  · rw [← transposePost,← curry_natural_right,r,curry_uncurry,twiceTranspose]
  · rw [src,transposeEnd,h₂]
  · rw [tgt,transposeEnd,h₃]

/-- Lift the arrow on bases, then its compatible square on legs. -/
lemma forwardPaths {f g : A ⟶ C} {h k : B ⟶ D} (p : A ⟶ B) (r : C ⟶ D)
    (s : p ≫ h = f ≫ r) (t' : p ≫ k = g ≫ r) (hp : Forward p) (hr : Forward r) :
    Forward (mapPaths p r s t') := by
  intro T S a b x u v w
  have m : mapPaths p r s t' ≫ base h k = base f g ≫ p := rfl
  have n : mapPaths p r s t' ≫ leg h k = leg f g ≫ act r := rfl
  obtain ⟨d,hd,sd,rd⟩ := hp S (a ≫ act (base f g)) (b ≫ act (base h k)) (x ≫ base f g)
    (by rw [src,ev,u,Category.assoc])
    (by rw [actComp,← m,← actComp,v,Category.assoc])
    (by rw [src,ev,w,Category.assoc,m,Category.assoc])
  obtain ⟨q,hq,sq,rq,lq,tq⟩ := forwardSquare hr S (a ≫ act (leg f g)) (b ≫ act (leg h k))
    (x ≫ leg f g) (d ≫ act f) (d ≫ act g)
    (by rw [src,ev,u,Category.assoc])
    (by rw [actComp,← n,← actComp,v,Category.assoc])
    (by rw [src,ev,w,Category.assoc,n,Category.assoc])
    (by rw [(arrSides a).1,← Category.assoc,hd])
    (by rw [(arrSides a).2,← Category.assoc,hd])
    (by rw [(arrSides b).1,actComp d f,← s,← actComp,rd])
    (by rw [(arrSides b).2,actComp d g,← t',← actComp,rd])
    (by rw [(endsOf x).1,src,ev,sd])
    (by rw [(endsOf x).2,src,ev,sd])
  obtain ⟨e,he,ke⟩ := bundle d q lq tq
  refine ⟨e,arrExt ?_ ?_,over_ext ?_ ?_,arrExt ?_ ?_⟩
  · rw [Category.assoc,he,hd]
  · rw [Category.assoc,ke,hq]
  · erw [src,← ev,he,sd]; rfl
  · erw [src,← ev,ke,sq]; rfl
  · rw [actComp,m,← actComp,he,rd]
  · rw [actComp,n,← actComp,ke,rq]

lemma forwardCone [C.Quasicategory] (f : J ⟶ Based.Under t) :
    Forward (mapCone f (Based.forget t)) :=
  forwardPaths _ _ (diagNat J (Based.forget t)) (fixedNat f (Based.forget t))
    (forwardUnder t) (forwardDiagram J t)

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet SSet.HomotopyCategory MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family Mot.MappingUniversal.Square
variable {A C J T U : SSet.{u+1}} {t : Vertex C}

/-- Complete a square from the identity on the basepoint to a universal cone.
First extend the triangle containing the diagram pointing. Its diagonal then
determines the remaining triangle and the pointing of the apex, relatively. -/
lemma fillFiberSquare [A.Quasicategory] [C.Quasicategory] (i : U ⟶ T) [Mono i]
    (g h : A ⟶ C) (z : Vertex C) (hh : h = SSet.const z)
    (c : Vertex (paths g h)) (hc : MotMappingPointwise.Universal 1 c)
    (x : Vertex A) (e : T ⟶ Arr C)
    (s : e ≫ src C = SSet.const (g.app _ x)) (r : e ≫ tgt C = SSet.const z)
    (d : U ⟶ mappingSpace x (foot c)) (w : U ⟶ Arr (Arr C))
    (l : w ≫ act (src C) = SSet.const (frozen Δ[1] (g.app _ x)))
    (m : w ≫ act (tgt C) = SSet.const (bar c))
    (n : w ≫ src (Arr C) = (d ≫ forgetEndpoints _ _) ≫ act g)
    (k : w ≫ tgt (Arr C) = i ≫ e) :
    ∃ (d' : T ⟶ mappingSpace x (foot c)) (w' : T ⟶ Arr (Arr C)),
      i ≫ d' = d ∧ i ≫ w' = w ∧
      w' ≫ act (src C) = SSet.const (frozen Δ[1] (g.app _ x)) ∧
      w' ≫ act (tgt C) = SSet.const (bar c) ∧
      w' ≫ src (Arr C) = (d' ≫ forgetEndpoints _ _) ≫ act g ∧ w' ≫ tgt (Arr C) = e := by
  subst h
  let u := SSet.const (X := T) (frozen Δ[1] (g.app _ x))
  have ends (j : Fin 2) : u ≫ evalAt C 1 j = SSet.const (g.app _ x) := by
    rw [← end_uncurry,show uncurry u = _ from frozenEq _ _ _,comp_const]
  obtain ⟨v,v₂,v₀,vᵢ⟩ := liftSpine i u e (tri w 1) ((ends 1).trans s.symm)
    (by unfold u; rw [left,l,comp_const]) ((top w).trans k)
  let b := restrictTo (x := g.app _ x) (y := (SSet.const (X := A) z).app _ x)
    (v ≫ edgeRestriction C 1)
    (by rw [(faceEnds v).1,v₂,ends 0])
    (by rw [(faceEnds v).2.1,v₀,r,constVertex])
  obtain ⟨d',v',di,vi,v₀',v₂',v₁'⟩ := triangleLim i z g c hc x d (tri w 0)
    ((right w).trans m) ((bottom w).trans n) b
    (by change _ = i ≫ v ≫ edgeRestriction C 1; rw [← Category.assoc,vᵢ,seam])
  obtain ⟨q,qa,qb⟩ := Square.glue v' v v₁'
  refine ⟨d',q,di,?_,by rw [← left,qb,v₂],by rw [← right,qa,v₀'],
    by rw [← bottom,qa,v₂'],by rw [← top,qb,v₀]⟩
  apply Square.ext
  · rw [triPre,qa,vi]
  · rw [triPre,qb,vᵢ]

lemma fiberDiagramExt {p q : T ⟶ Mapping J (Based.Under t)}
    (k : p ≫ (ihom J).map (Based.forget t) = q ≫ (ihom J).map (Based.forget t))
    (m : p ≫ pointing J t = q ≫ pointing J t) : p = q :=
  diagramExt (over_ext k m)

lemma fiberArrExt {p q : T ⟶ Arr (Mapping J (Based.Under t))}
    (k : p ≫ act ((ihom J).map (Based.forget t)) = q ≫ act ((ihom J).map (Based.forget t)))
    (m : p ≫ act (pointing J t) = q ≫ act (pointing J t)) : p = q := by
  apply uncurry_injective
  apply fiberDiagramExt
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry k
  · rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry m

lemma fiberBundle (t : Vertex C) (v : T ⟶ Arr (Mapping J C)) (q : T ⟶ Arr (Arr (Mapping J C)))
    (l : q ≫ act (src _) = SSet.const (frozen Δ[1] (inDiagrams J t)))
    (r : q ≫ act (tgt _) = v) :
    ∃ p : T ⟶ Arr (Mapping J (Based.Under t)), p ≫ act ((ihom J).map (Based.forget t)) = v ∧
      p ≫ act (pointing J t) = q := by
  let a : Δ[1] ⊗ T ⟶ Based.Under (inDiagrams J t) := pack (uncurry v) (uncurry q)
    (by rw [← uncurry_natural_right,comp_const,← frozenEq Δ[1] T]; exact congrArg uncurry l)
    (by rw [← uncurry_natural_right,Category.comp_id]; exact congrArg uncurry r)
  obtain ⟨b,h⟩ := diagramLift a
  refine ⟨curry b,?_,?_⟩
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry]
    exact congrArg (· ≫ Based.forget _) h
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry]
    exact congrArg (· ≫ sectionMap _) h

lemma fiberSides (v : T ⟶ Arr (Mapping J (Based.Under t))) :
    (v ≫ act (pointing J t)) ≫ act (src _) = SSet.const (frozen Δ[1] (inDiagrams J t)) ∧
    (v ≫ act (pointing J t)) ≫ act (tgt _) = v ≫ act ((ihom J).map (Based.forget t)) := by
  constructor <;> apply uncurry_injective
  · rw [act,act,uncurry_natural_right,uncurry_natural_right,frozenEq]
    exact (pointing_ends (uncurry v)).1
  · rw [act,act,act,uncurry_natural_right,uncurry_natural_right,uncurry_natural_right]
    exact (pointing_ends (uncurry v)).2

lemma fiberProj {f : J ⟶ Based.Under t} {c : Vertex (cones (f ≫ Based.forget t))}
    {a : U ⟶ cones f} (h : a ≫ mapCone f (Based.forget t) = SSet.const c) :
    (a ≫ base _ _) ≫ Based.forget t = SSet.const (foot c) ∧
      (a ≫ leg _ _) ≫ act ((ihom J).map (Based.forget t)) = SSet.const (bar c) := by
  constructor
  · exact (congrArg (· ≫ base _ _) h).trans (const_comp _ _)
  · exact (congrArg (· ≫ leg _ _) h).trans (const_comp _ _)

lemma fiberFixed (p : T ⟶ C) (f : J ⟶ C) : p ≫ fixedDiagram f = SSet.const (Named f) := by
  rw [fixedDiagram,← constName,comp_const]

lemma fiberAssemble (f : J ⟶ Based.Under t) (c : Vertex (cones (f ≫ Based.forget t)))
    (d : T ⟶ mappingSpace t (foot c)) (q : T ⟶ Arr (Arr (Mapping J C)))
    (l : q ≫ act (src _) = SSet.const (frozen Δ[1] (inDiagrams J t)))
    (r : q ≫ act (tgt _) = SSet.const (bar c))
    (n : q ≫ src _ = (d ≫ forgetEndpoints _ _) ≫ act (diagonal J C))
    (k : q ≫ tgt _ = SSet.const (Named f) ≫ pointing J t) :
    ∃ b : T ⟶ cones f, b ≫ mapCone f (Based.forget t) = SSet.const c ∧
      (b ≫ base _ _) ≫ sectionMap t = d ≫ forgetEndpoints _ _ ∧
      (b ≫ leg _ _) ≫ act (pointing J t) = q := by
  let x : T ⟶ Based.Under t := pack (SSet.const (foot c)) (d ≫ forgetEndpoints _ _)
    (by rw [comp_const]; exact (MappingUniversal.mem d).1)
    (by rw [Category.comp_id]; exact (MappingUniversal.mem d).2)
  obtain ⟨p,hp,hq⟩ := fiberBundle t _ q l r
  have ps : p ≫ src _ = x ≫ diagonal J (Based.Under t) := by
    apply fiberDiagramExt
    · rw [src,← ev,hp,(barEnds c T).1,Category.assoc,← diagNat,← Category.assoc]
      rfl
    · rw [src,← ev,hq,n,Category.assoc x,diagPoint,← Category.assoc x]
      rfl
  have pt : p ≫ tgt _ = x ≫ fixedDiagram f := by
    rw [fiberFixed]
    apply fiberDiagramExt
    · rw [tgt,← ev,hp,(barEnds c T).2]
      change SSet.const (foot c) ≫ fixedDiagram (f ≫ Based.forget t) = _
      rw [fiberFixed,const_comp,Binary.named_post]
    · rw [tgt,← ev,hq,k]
  refine ⟨pack x p ps pt,over_ext ?_ ?_,rfl,hq⟩
  · erw [const_comp]; rfl
  · erw [const_comp]; exact hp

lemma fiberExt {f : J ⟶ Based.Under t} {c : Vertex (cones (f ≫ Based.forget t))}
    {a b : T ⟶ cones f}
    (ha : a ≫ mapCone f (Based.forget t) = SSet.const c)
    (hb : b ≫ mapCone f (Based.forget t) = SSet.const c)
    (k : (a ≫ base _ _) ≫ sectionMap t = (b ≫ base _ _) ≫ sectionMap t)
    (n : (a ≫ leg _ _) ≫ act (pointing J t) = (b ≫ leg _ _) ≫ act (pointing J t)) : a = b := by
  apply over_ext
  · exact over_ext ((fiberProj ha).1.trans (fiberProj hb).1.symm) k
  · exact fiberArrExt ((fiberProj ha).2.trans (fiberProj hb).2.symm) n

/-- Pointings of a given underlying limit cone extend over any subcomplex inclusion. -/
lemma pointingExtension [C.Quasicategory] (f : J ⟶ Based.Under t)
    (c : Vertex (cones (f ≫ Based.forget t))) (hc : Mot.IsLimit _ c)
    (S : T.Subcomplex) (a : (S : SSet) ⟶ cones f)
    (ha : a ≫ mapCone f (Based.forget t) = SSet.const c) :
    ∃ b : T ⟶ cones f, S.ι ≫ b = a ∧ b ≫ mapCone f (Based.forget t) = SSet.const c := by
  have := MotMappingCore.exponentials.2 J C
  let e := SSet.const (X := T) (Named f) ≫ pointing J t
  have es : e ≫ src _ = SSet.const ((diagonal J C).app _ t) := (pointing_ends _).1
  have et : e ≫ tgt _ = SSet.const (Named (f ≫ Based.forget t)) :=
    (pointing_ends _).2.trans (by rw [const_comp,Binary.named_post])
  let x := a ≫ base (diagonal J _) (fixedDiagram f)
  let v := a ≫ leg (diagonal J _) (fixedDiagram f)
  let d : (S : SSet) ⟶ mappingSpace t (foot c) := restrictTo (x ≫ sectionMap t)
    ((endsOf x).1.trans (comp_const _ _))
    ((endsOf x).2.trans (fiberProj ha).1)
  let w := v ≫ act (pointing J t)
  have n : w ≫ src _ = (d ≫ forgetEndpoints _ _) ≫ act (diagonal J C) := by
    unfold w v
    erw [src,ev,(endsOf a).1,Category.assoc (a ≫ base _ _),diagPoint]
    rfl
  have k : w ≫ tgt _ = S.ι ≫ e := by
    unfold w v e
    erw [tgt,ev,(endsOf a).2,fiberFixed,← Category.assoc S.ι,comp_const]
  obtain ⟨d',q,sd,sq,l,r,n',k'⟩ := fillFiberSquare S.ι (diagonal J C)
    (fixedDiagram (f ≫ Based.forget t)) (Named (f ≫ Based.forget t))
    (constName _ _).symm c hc t e es et d w (fiberSides v).1
    ((fiberSides v).2.trans (fiberProj ha).2) n k
  obtain ⟨b,hb,bd,bq⟩ := fiberAssemble f c d' q l r n' k'
  refine ⟨b, fiberExt (by rw [Category.assoc,hb,comp_const]) ha ?_ ?_,hb⟩
  · erw [Category.assoc S.ι,Category.assoc S.ι,bd,← Category.assoc,sd]
    rfl
  · erw [Category.assoc S.ι,Category.assoc S.ι,bq,sq]

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based SSet MotMappingCore Pointwise Comparison
open Mot.MappingUniversal MotMappingPointwise Border Family
variable {A B T : SSet.{u+1}}

/-- A family ending in the fiber over the given vertex can be corrected to end
at the chosen lift. The correction is constant on the prescribed boundary. -/
lemma correctTarget (p : A ⟶ B) (x : Vertex A)
    (ext : ∀ {U : SSet.{u+1}} (D : U.Subcomplex) (a : (D : SSet) ⟶ A),
      a ≫ p = SSet.const (p.app _ x) →
      ∃ b : U ⟶ A, D.ι ≫ b = a ∧ b ≫ p = SSet.const (p.app _ x))
    (S : T.Subcomplex) (a : T ⟶ Arr A)
    (k : (S.ι ≫ a) ≫ tgt A = SSet.const x)
    (h : (a ≫ tgt A) ≫ p = SSet.const (p.app _ x)) :
    ∃ e : T ⟶ Arr A, S.ι ≫ e = (S.ι ≫ a) ≫ act (SSet.const x) ∧
      e ≫ src A = a ≫ tgt A ∧ e ≫ tgt A = SSet.const x := by
  let d := a ≫ act (SSet.const (X := A) x)
  have ds : d ≫ src A = SSet.const x := by
    unfold d
    rw [src,ev,comp_const]
  have dr : d ≫ tgt A = SSet.const x := by
    unfold d
    rw [tgt,ev,comp_const]
  obtain ⟨v,l,r⟩ := patch S (S.ι ≫ d) (a ≫ tgt A) (SSet.const x)
    (by rw [Category.assoc,ds,← Category.assoc,k,comp_const])
    (by rw [Category.assoc,dr])
  have hv : v ≫ p = SSet.const (p.app _ x) := by
    refine (patchEq S l r p (d ≫ act p) (Category.assoc _ _ _)
      (by rw [src,ev,ds,const_comp,h]) (by rw [tgt,ev,dr])).trans ?_
    unfold d
    rw [act,act,uncurry_natural_right,uncurry_natural_right,comp_const,const_comp,comp_const]
  obtain ⟨b,hb,_⟩ := ext _ v hv
  obtain ⟨i,s,g⟩ := unpatch S l r (curry b) (by rw [uncurry_curry,hb])
  exact ⟨curry b,i.trans (Category.assoc _ _ _).symm,s,g⟩

/-- Lift a boundary extension downstairs with the source fixed. Correct its
target within the fiber and compose relative to the degenerate triangle. -/
lemma terminalOfForward [A.Quasicategory] (p : A ⟶ B) (h : Forward p) (x : Vertex A)
    (ht : Terminal (p.app _ x))
    (ext : ∀ {U : SSet.{u+1}} (D : U.Subcomplex) (a : (D : SSet) ⟶ A),
      a ≫ p = SSet.const (p.app _ x) →
      ∃ b : U ⟶ A, D.ι ≫ b = a ∧ b ≫ p = SSet.const (p.app _ x)) :
    Terminal x := by
  intro y n u
  let d := u ≫ forgetEndpoints y x
  obtain ⟨s,r⟩ := MappingUniversal.mem u
  obtain ⟨b,sb,rb,ib⟩ := extendFixed (ht (p.app _ y)) (d ≫ act p)
    (by unfold d; rw [src,ev,s,const_comp]) (by unfold d; rw [tgt,ev,r,const_comp])
  obtain ⟨a,ia,sa,pa⟩ := h ∂Δ[n] d b (SSet.const y)
    (by rw [comp_const]; exact s) ib.symm (by rw [const_comp,sb])
  obtain ⟨e,ie,se,re⟩ := correctTarget p x ext ∂Δ[n] a
    (by rw [ia]; exact r) (by rw [tgt,← ev,pa,rb])
  obtain ⟨z,z₂,z₀,iz⟩ := liftSpine ∂Δ[n].ι a e (deg 1 d) se.symm
    ((degId 1 d 2 (.inr rfl)).trans ia.symm)
    (by rw [ie,ia]; exact degConst 1 d d x 0 r (.inr ⟨rfl,rfl⟩))
  refine ⟨restrictTo (z ≫ edgeRestriction A 1)
    (by rw [(faceEnds z).1,z₂,sa]) (by rw [(faceEnds z).2.1,z₀,re]),mapExt ?_⟩
  change ∂Δ[n].ι ≫ z ≫ edgeRestriction A 1 = d
  rw [← Category.assoc,iz,degId 1 d 1 (.inl rfl)]

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash.UnderLimits
open Mot Mot.Based MotMappingCore Pointwise MotMappingPointwise
variable {C J : SSet.{u+1}} {t : Vertex C}

/-- A pointed cone is limiting whenever its underlying cone is limiting.
The pointing extension property supplies the fiber condition for terminality. -/
theorem reflects [C.Quasicategory] (f : J ⟶ Based.Under t) (c : Vertex (cones f))
    (h : Diagrams.CarriesLimit f c (Based.forget t)) : Mot.IsLimit f c := by
  have : (Based.Under t).Quasicategory := pathsQuasi _ _
  have := MotMappingCore.exponentials.2 J (Based.Under t)
  have : (cones f).Quasicategory := pathsQuasi _ _
  exact terminalOfForward _ (forwardCone f) c h (fun S a ha => pointingExtension f _ h S a ha)

end GeoVolumeTwo.MotPointedSmash.UnderLimits

namespace GeoVolumeTwo.MotPointedSmash
open Mot Mot.Based Mot.Motivic MotMappingPointwise MotMappingPointwise.Border

/-- Apply the raw calculation to the particular quotient span witnessing the smash. -/
lemma calculateRaw (calcRaw : Based.Expected.rawCalculation.{u})
    {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)) (ht : Terminal t)
    (limits : Diagrams.LimitsOf bd (Based.Under t))
    (detect : ∀ (f : bd ⟶ Based.Under t) c,
      Mot.IsLimit f c ↔ Diagrams.CarriesLimit f c (Based.forget t))
    (p : P k ⊗ P k ⟶ P k) (hp : Adj (lift (𝟙 _) (𝟙 _)) p) (sep : Separate p)
    (G : P k ⟶ Based.Under t) (hG : Adj G (Based.forget t))
    (raw : Based.Under t ⊗ Based.Under t ⟶ Based.Under t) (h : Smash raw) :
    Separate raw ∧ NaturallyEquivalent ((G ⊗ₘ G) ≫ raw) (p ≫ G) := by
  obtain ⟨z,hi,he,w,v,i,j,r,q,hw,hv,a,b,f,c,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  exact calcRaw M t ht (fun g => ⟨limits g, fun d =>
      (detect g d).trans (imageCone_iff g (Based.forget t) d).symm⟩)
    p hp sep G hG raw z hi he w v i j r q hw hv a b f c h₁ h₂ h₃ h₄ h₅ h₆ h₇

end GeoVolumeTwo.MotPointedSmash

namespace GeoVolumeTwo.Mot.Based
open Motivic MotPointedSmash MotMappingPointwise MotMappingCore.Pointwise

/-- Construct the two compatible quotient functors and descend the free product formula. -/
theorem smash_conditional (gen : Expected.generation.{u})
    (products : Expected.localizedProducts.{u}) (calcRaw : Expected.rawCalculation.{u}) :
    Expected.smash.{u} := by
  intro k _ M t ht loc y hy L R s o a full F fr p hp sep stable
  obtain ⟨_,hP,_⟩ := M.ambient.1.1
  obtain ⟨_,hH,_⟩ := M.line.generated.1.1
  have : (Under t).Quasicategory := pathsQuasi _ _
  have : (Under y).Quasicategory := pathsQuasi _ _
  obtain ⟨limitsH,carry⟩ := products M p hp sep stable
  obtain ⟨limitsT,detectT⟩ := UnderLimits.limits (t := t)
    (UnderLimits.rawLimits Border.bd (by infer_instance) k) UnderLimits.reflects
  obtain ⟨limitsY,detectY⟩ := UnderLimits.limits (t := y) limitsH UnderLimits.reflects
  have carryL := UnderLimits.preservation (localization M) L o detectT detectY
    (fun f c h => (imageCone_iff _ _ _).mp (carry f c h))
  have rawCol := (MotSmashColimits.colimits M t ht).1
  have locCol := (gen M t ht loc hy L R s o a full F fr).1.2
  obtain ⟨raw,sm,hr,hs,desc⟩ := Binary.localizedFromProducts gen adjointPreserves
    M t ht loc hy L R s o a full F fr rawCol limitsT limitsY carryL
  obtain ⟨G,hG,compat⟩ := freeComparison M t ht loc hy L R s o a full F fr
  obtain ⟨sepRaw,free⟩ := calculateRaw calcRaw M t ht limitsT detectT p hp sep G hG raw hr
  exact ⟨raw,sm,hr,hs,desc,
    smashTransfer rawCol locCol a full (adjointPreserves a) sepRaw desc,
    descendedFormula MotPointedTests.representedProduct M p hp G L F raw sm desc compat free⟩

end GeoVolumeTwo.Mot.Based

universe v8_closure_afde7f160c1e61ec_u0
theorem _root_.«GeoVolumeTwo».«Mot».«Based».«smash» : _root_.«GeoVolumeTwo».«Mot».«Based».«Expected».«smash».{v8_closure_afde7f160c1e61ec_u0} :=
  @_root_.«GeoVolumeTwo».«Mot».«Based».«smash_conditional».{v8_closure_afde7f160c1e61ec_u0} (@_root_.«GeoVolumeTwo».«Mot».«Based».«generation».{v8_closure_afde7f160c1e61ec_u0}) (@_root_.«GeoVolumeTwo».«Mot».«Based».«localizedProducts».{v8_closure_afde7f160c1e61ec_u0}) (@_root_.«GeoVolumeTwo».«MotSmashRawCalculation».«rawCalculation».{v8_closure_afde7f160c1e61ec_u0})
