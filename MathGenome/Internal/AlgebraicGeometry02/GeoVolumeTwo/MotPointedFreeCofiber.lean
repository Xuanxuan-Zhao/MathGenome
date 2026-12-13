import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedFreeCofiber
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaPointed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCellsContract
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.FreeCofiber
open GeoVolumeTwo Mot MappingCore MappingUniversal MotMappingCore MotMappingCore.Pointwise Comparison SSet
open MotMappingPointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B C D T U J K : SSet.{u+1}}
open private sectionsOfAdj from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
/-- A trivial fibration allows a specified family of arrows to be lifted
with both endpoints and its restriction to a subcomplex prescribed. -/
lemma liftArrows (p : A ⟶ B) (hp : Kan.Trivial p) (S : T.Subcomplex)
    (a : (S : SSet) ⟶ Arr A) (f g : T ⟶ A) (b : T ⟶ Arr B)
    (s : a ≫ src _ = S.ι ≫ f) (t : a ≫ tgt _ = S.ι ≫ g)
    (l : b ≫ src _ = f ≫ p) (r : b ≫ tgt _ = g ≫ p)
    (w : a ≫ act p = S.ι ≫ b) :
    ∃ d : T ⟶ Arr A, d ≫ src _ = f ∧ d ≫ tgt _ = g ∧ S.ι ≫ d = a ∧ d ≫ act p = b := by
  let P := (∂Δ[1]).unionProd S
  let E := (β_ _ _).hom ≫ MotKan.both f g
  have h : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry a = (∂Δ[1] : SSet) ◁ S.ι ≫ E := by
    apply (cancel_epi (β_ (S : SSet) (∂Δ[1] : SSet)).hom).mp
    apply MotKan.both_ext
    · exact (end_uncurry a 0).trans s
    · exact (end_uncurry a 1).trans t
  obtain ⟨z,hz,kz⟩ := (Subcomplex.unionProd.isPushout ∂Δ[1] S).exists_desc _ _ h
  have : HasLiftingProperty P.ι p := hp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq z P.ι p (uncurry b) := by
    constructor
    apply (Subcomplex.unionProd.isPushout ∂Δ[1] S).hom_ext
    · rw [← Category.assoc,hz,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
      exact (congrArg uncurry w).trans (uncurry_natural_left _ _)
    rw [← Category.assoc,kz,Subcomplex.unionProd.ι₂_ι_assoc]
    apply (cancel_epi (β_ T (∂Δ[1] : SSet)).hom).mp
    apply MotKan.both_ext
    · exact ((end_uncurry b 0).trans l).symm
    · exact ((end_uncurry b 1).trans r).symm
  have il := sq.fac_left
  change (∂Δ[1].unionProd S).ι ≫ sq.lift = z at il
  rw [← il,Subcomplex.unionProd.ι₁_ι_assoc] at hz
  rw [← il,Subcomplex.unionProd.ι₂_ι_assoc] at kz
  refine ⟨curry sq.lift,?_,?_,?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry]
    exact congrArg ((MotKan.ins T 0 ≫ (β_ _ _).hom) ≫ ·) kz
  · rw [tgt,← end_uncurry,uncurry_curry]
    exact congrArg ((MotKan.ins T 1 ≫ (β_ _ _).hom) ≫ ·) kz
  · exact uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,hz])
  · exact uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,sq.fac_right])

lemma initialLift (p : A ⟶ B) (hp : Kan.Trivial p) {x : Vertex A}
    (h : Initial (p.app _ x)) : Initial x := by
  intro y n a
  let e := (a ≫ forgetEndpoints _ _) ≫ act p
  have es : e ≫ src B = SSet.const (p.app _ x) := by
    unfold e; rw [src,ev,(mem a).1,const_comp]
  have et : e ≫ tgt B = SSet.const (p.app _ y) := by
    unfold e; rw [tgt,ev,(mem a).2,const_comp]
  obtain ⟨b,l,r,k⟩ := extendFixed (h (p.app _ y)) e es et
  obtain ⟨d,ds,dt,m,_⟩ := liftArrows p hp ∂Δ[n] (a ≫ forgetEndpoints _ _)
    (SSet.const x) (SSet.const y) b (by rw [comp_const,(mem a).1])
    (by rw [comp_const,(mem a).2]) (by rw [const_comp,l]) (by rw [const_comp,r]) k.symm
  exact ⟨restrictTo d ds dt,mapExt m⟩

lemma initialDown (p : A ⟶ B) (hp : Kan.Trivial p) {x : Vertex A}
    (h : Initial x) : Initial (p.app _ x) := by
  have : HasLiftingProperty (SSet.const (X := pt) (p.app _ x)) p :=
    hp _ (show Mono _ by constructor; intros; exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have sq : CommSq (SSet.const (X := pt) x) (SSet.const (p.app _ x)) p (𝟙 B) :=
    ⟨by rw [const_comp,Category.comp_id]⟩
  intro y n a
  let f := a ≫ forgetEndpoints _ _
  have s : f ≫ act sq.lift ≫ src A = SSet.const x := by
    rw [← Category.assoc,src,ev,show f ≫ evalAt B 1 0 = _ from (mem a).1]
    have w := sq.fac_left
    rw [const_comp] at w
    rw [const_comp,← comp_const (toUnit _) (sq.lift.app _ (p.app _ x)),w,comp_const]
  have t : (f ≫ act sq.lift) ≫ tgt A = SSet.const (sq.lift.app _ y) := by
    rw [tgt,ev,show f ≫ evalAt B 1 1 = _ from (mem a).2,const_comp]
  obtain ⟨b,l,r,k⟩ := extendFixed (h (sq.lift.app _ y)) (f ≫ act sq.lift)
    ((Category.assoc ..).trans s) t
  refine ⟨restrictTo (b ≫ act p) (by rw [src,ev,l,const_comp])
    (by rw [tgt,ev,r,← const_comp,Category.assoc,sq.fac_right,Category.comp_id]),mapExt ?_⟩
  change ∂Δ[n].ι ≫ b ≫ act p = f
  rw [← Category.assoc,k,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,
    sq.fac_right,CategoryTheory.Functor.map_id,Category.comp_id]
open MotMappingPointwise.Border
variable {t : Vertex C}
lemma sectionEnds (f : J ⟶ Under t) :
    (f ≫ sectionMap t) ≫ src C = SSet.const t ∧
    (f ≫ sectionMap t) ≫ tgt C = f ≫ forget t := by
  have e := endsOf f
  rw [comp_const,Category.comp_id] at e
  exact e
lemma sectionExt {a b : T ⟶ Under t} (h : a ≫ sectionMap t = b ≫ sectionMap t) : a = b := by
  refine over_ext ?_ h
  exact (sectionEnds a).2.symm.trans ((congrArg (· ≫ tgt C) h).trans (sectionEnds b).2)
open MotYoneda.Pointed.Classifier.Transport
lemma liftOther [C.Quasicategory] (j : U ⟶ T) [Mono j] (v : U ⟶ Tet C)
    (a c d : T ⟶ Tri C)
    (ac : a ≫ edgeRestriction C 1 = c ≫ edgeRestriction C 0)
    (ad : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (cd : c ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2)
    (u : v ≫ side C 0 = j ≫ a) (m : v ≫ side C 2 = j ≫ c)
    (n : v ≫ side C 3 = j ≫ d) :
    ∃ z : T ⟶ Tet C, z ≫ side C 0 = a ∧ z ≫ side C 2 = c ∧ z ≫ side C 3 = d ∧ j ≫ z = v := by
  obtain ⟨z,l,r,s,t⟩ := lift31 ((pre j).app C) ((Pointwise.flip U C 3).symm v)
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm c)
    ((Pointwise.flip T C 2).symm d) (by rw [face_flip,face_flip,ac])
    (by rw [face_flip,face_flip,ad]) (by rw [face_flip,face_flip,cd])
    (by rw [pre_flip,sideFlip,u]) (by rw [pre_flip,sideFlip,m]) (by rw [pre_flip,sideFlip,n])
  refine ⟨Pointwise.flip T C 3 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,r]
  · apply (Pointwise.flip T C 2).symm.injective; rw [← sideFlip,Equiv.symm_apply_apply,s]
  · rw [← flip_pre,t,Equiv.apply_symm_apply]
lemma degPre (i : U ⟶ T) (m : Fin 2) (v : T ⟶ Arr C) :
    deg m (i ≫ v) = i ≫ deg m v := by
  apply uncurry_injective
  rw [deg,uncurry_curry,uncurry_natural_left,uncurry_natural_left,deg,uncurry_curry]
  rfl

lemma degStart {v : T ⟶ Arr C} (h : v ≫ src C = SSet.const t) :
    deg 0 v ≫ edgeRestriction C 2 = still (SSet.const t) := by
  rw [MotMappingExistence.degOther _ _ _ (.inl ⟨rfl,rfl⟩),
    show v ≫ atI 0 C = _ from h]; rfl

lemma degEnd (v : T ⟶ Arr C) :
    deg 1 v ≫ edgeRestriction C 0 = still (v ≫ tgt C) :=
  MotMappingExistence.degOther _ _ _ (.inr ⟨rfl,rfl⟩)
lemma arrowInitial [C.Quasicategory] [D.Quasicategory] (R : D ⟶ C) (x : Vertex C)
    (c : Vertex (paths (SSet.const x) R))
    (w : ∀ z : Vertex D, ∃ (e : mappingSpace (foot c) z ⟶ mappingSpace x (R.app _ z))
      (t : mappingSpace (foot c) z ⟶ Tri C),
      WeakEquivalence e ∧ t ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act R ∧
      t ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _) :
    ∀ d, Contractible (mappingSpace c d) := by
  apply MotMappingExistence.initialOfComparison x R c
  intro z
  unfold MappingUniversal.inc fiberAt
  rw [constVertex]
  exact w z

lemma identityInitial [C.Quasicategory] [D.Quasicategory] {R : D ⟶ C} (full : Mot.Yoneda.fullyFaithful R) (y : Vertex D) :
    ∃ c : Vertex (paths (SSet.const (R.app _ y)) R), foot c = y ∧ Initial c := by
  let x := R.app _ y
  let a := ident x
  have ends (i : Fin 2) : (evalAt C 1 i).app _ (a.app _ PUnit.unit) = x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (identEnd x i) _) PUnit.unit).trans
      (constVertex (A := pt) x PUnit.unit)
  let c : Vertex (paths (SSet.const x) R) :=
    ⟨(y, a.app _ PUnit.unit), Prod.ext ((constVertex x _).trans (ends 0).symm) (ends 1).symm⟩
  refine ⟨c, rfl, arrowInitial R x c ?_⟩
  intro z
  obtain ⟨p,hp,hw⟩ := full y z
  let b := forgetEndpoints y z ≫ act R
  have bs : b ≫ src C = SSet.const x := by
    rw [show b = p ≫ forgetEndpoints _ _ from hp.symm]
    exact (mem p).1
  refine ⟨p, deg 0 b, hw, ?_, degId 0 b 0 (.inl rfl), ?_⟩
  · rw [MotMappingExistence.degOther 0 b 2 (.inl ⟨rfl,rfl⟩), show b ≫ atI 0 C = _ from bs,
      SSet.comp_const]
    have eq : SSet.const (X := mappingSpace y z) (bar c) = toUnit _ ≫ a := by
      rw [show toUnit (mappingSpace y z) = SSet.const PUnit.unit from
        SemiCartesianMonoidalCategory.toUnit_unique _ _, SSet.const_comp]
    rw [eq]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left]
    unfold a ident
    rw [uncurry_curry, SSet.comp_const]
  · rw [degId 0 b 1 (.inr rfl)]
    exact hp.symm

open MotYonedaFree Square

lemma splitInitial [A.Quasicategory] [B.Quasicategory] (p h : B ⟶ A) (r : A ⟶ B)
    (hp : Kan.Trivial p) (rp : r ≫ p = 𝟙 _) (rh : r ≫ h = 𝟙 _) (x : Vertex A) :
    ∃ c : Vertex (paths (SSet.const x) h), p.app _ (foot c) = x ∧ Initial c := by
  have e := equivalentOver p hp (𝟙 B) (p ≫ r) (by rw [Category.assoc,rp,Category.comp_id,Category.id_comp])
  have a := MotYonedaFree.whisker e (𝟙 B) h
  simp only [Category.id_comp,Category.assoc,rh,Category.comp_id] at a
  have b := MotYonedaFree.whisker a (𝟙 B) r
  simp only [Category.id_comp] at b
  have he : CategoricalEquivalence h :=
    ⟨r,⟨b.some ≪≫ e.some.symm⟩,by rw [rh]; exact ⟨Iso.refl _⟩⟩
  have heq : h.app _ (r.app _ x) = x := ConcreteCategory.congr_hom (NatTrans.congr_app rh _) x
  obtain ⟨c,hc,ic⟩ := identityInitial (MotYonedaFree.Transport.fullyFaithfulOfCategorical he) (r.app _ x)
  have pc : p.app _ (foot c) = x := by
    rw [hc]; exact ConcreteCategory.congr_hom (NatTrans.congr_app rp _) x
  generalize h.app _ (r.app _ x) = y at c pc ic heq
  subst y
  exact ⟨c,pc,ic⟩

lemma up [A.Quasicategory] (p : B ⟶ A) (hp : Kan.Trivial p) : B.Quasicategory := by
  constructor
  intro n i a hi hj
  obtain ⟨b,e⟩ := Quasicategory.hornFilling hi hj (a ≫ p)
  have : HasLiftingProperty (horn _ i).ι p := hp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq a (horn _ i).ι p b := ⟨e⟩
  exact ⟨_,sq.fac_left.symm⟩

lemma liftVertex (p : B ⟶ A) (hp : Kan.Trivial p) (x : Vertex A) :
    ∃ y : Vertex B, p.app _ y = x := by
  have : HasLiftingProperty (Limits.initial.to A) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Limits.initial.to B) (Limits.initial.to A) p (𝟙 A) := ⟨by simp⟩
  exact ⟨_,ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right _) x⟩

lemma stillAct (d : T ⟶ Arr A) (y : Vertex C) :
    d ≫ act (SSet.const y) = still (SSet.const y) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,still,uncurry_curry,comp_const,comp_const]

lemma stillGood [C.Quasicategory] (a : T ⟶ C) :
    Good ((Pointwise.flip T C 1).symm (still a)) := by
  have e : (Pointwise.flip T C 1).symm (still a) = (Mapping T C).σ 0 (Named a) := by
    apply (Pointwise.flip T C 1).injective
    rw [Equiv.apply_symm_apply]
    apply uncurry_injective
    rw [still,uncurry_curry,Pointwise.flip_def,uncurry_curry]
    rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm]
    have e : SSet.yonedaEquiv.symm (Named a) = SSet.const (Named a) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply,SSet.yonedaEquiv_const]
    rw [e,comp_const,constName,uncurry_natural_left,name,uncurry_curry]
    rfl
  rw [e]
  exact goodConstant _ _

abbrev Lens (b : Vertex (Arr C)) (g : A ⟶ C) := paths (SSet.const b) (still g)
abbrev point (b : Vertex (Arr C)) (g : A ⟶ C) : Lens b g ⟶ A := base _ _
abbrev panel (b : Vertex (Arr C)) (g : A ⟶ C) : Lens b g ⟶ Arr (Arr C) := leg _ _
lemma panelEnds {b : Vertex (Arr C)} {g : A ⟶ C} (a : T ⟶ Lens b g) :
    (a ≫ panel b g) ≫ src _ = SSet.const b ∧
    (a ≫ panel b g) ≫ tgt _ = still ((a ≫ point b g) ≫ g) := by
  have e := endsOf a
  rw [comp_const,stillPre] at e
  exact e

lemma sideEnds (w : T ⟶ Arr (Arr C)) {b : Vertex (Arr C)} {a : T ⟶ C}
    (s : w ≫ src _ = SSet.const b) (t : w ≫ tgt _ = still a) (i : Fin 2) :
    (w ≫ act (evalAt C 1 i)) ≫ src _ = SSet.const ((evalAt C 1 i).app _ b) ∧
    (w ≫ act (evalAt C 1 i)) ≫ tgt _ = a := by
  constructor
  · rw [src,ev,s,const_comp]
  · rw [tgt,ev,t,stillEnd]

lemma pointTrivial [C.Quasicategory] (b : Vertex (Arr C)) (g : A ⟶ C)
    (h : ∀ x : Vertex A, Contractible (mappingSpace ((tgt C).app _ b) (g.app _ x))) :
    Kan.Trivial (point b g) := by
  have := unitKan.{u+1}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  intro U T j hj
  have : Mono j := hj
  refine ⟨fun {a d} sq => ?_⟩
  let w := a ≫ panel b g
  have s : w ≫ src _ = SSet.const b := (panelEnds a).1
  have l : w ≫ tgt _ = still ((j ≫ d) ≫ g) := (panelEnds a).2.trans (by rw [sq.w])
  have e := sideEnds w s l 1
  have loc (x y : Vertex T) : Border.Local (toUnit C)
      ((SSet.const (X := T) ((tgt C).app _ b)).app _ x) ((d ≫ g).app _ y) := by
    rw [constVertex]
    change Border.Local (toUnit C) ((tgt C).app _ b) (g.app _ (d.app _ y))
    intro X S k _ ks kt _ _ _
    have : HasLiftingProperty S.ι (toUnit (mappingSpace ((tgt C).app _ b) (g.app _ (d.app _ y)))) :=
      MotYoneda.Pointed.trivialUnit (h _) _ (MorphismProperty.monomorphisms.infer_property _)
    have u : CommSq (restrictTo k ks kt) S.ι (toUnit _) (toUnit X) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨_,(mem u.lift).1,(mem u.lift).2,?_,?_⟩
    · rw [← Category.assoc,u.fac_left]; rfl
    · exact uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  obtain ⟨r,rs,rt,_,jr⟩ := relArrow (toUnit C) _ _
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) loc j (w ≫ act (tgt C))
    (by rw [comp_const]; exact e.1) e.2
    (uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _))
  obtain ⟨m,m₂,m₀,jm⟩ := liftSpine j (SSet.const b) r (tri w 0)
    (by rw [const_comp,rs]) (by rw [bottom,s,comp_const]) (by rw [right,jr])
  obtain ⟨n,n₀,n₁,jn⟩ := liftRight j (still (d ≫ g)) (m ≫ edgeRestriction C 1) (tri w 1)
    (by rw [(faceEnds m).2.1,m₀,rt,tgt,stillEnd]) (stillGood _)
    (by rw [Square.top,l,stillPre,Category.assoc]) (by rw [← Category.assoc,jm,seam])
  obtain ⟨v,v₀,v₁⟩ := Square.glue m n n₁.symm
  refine ⟨⟨pack d v (by rw [← bottom,v₀,m₂,comp_const])
    (by rw [← Square.top,v₁,n₀,stillPre]),over_ext sq.w.symm ?_,rfl⟩⟩
  change j ≫ v = w
  apply Square.ext <;> rw [triPre]
  · rw [v₀,jm]
  · rw [v₁,jn]

abbrev triple {X Y : SSet.{u+1}} (a b c : X ⟶ Y) := CartesianMonoidalCategory.lift a
  (CartesianMonoidalCategory.lift b c)

lemma tripleEq {a b c d e g : A ⟶ B} :
    triple a b c = triple d e g ↔ a = d ∧ b = e ∧ c = g := by
  constructor
  · intro h
    have u := congrArg (· ≫ fst _ _) h
    have v := congrArg (· ≫ snd _ _) h
    simp only [triple,lift_fst,lift_snd] at u v
    exact ⟨u,by simpa using congrArg (· ≫ fst _ _) v,by simpa using congrArg (· ≫ snd _ _) v⟩
  rintro ⟨rfl,rfl,rfl⟩; rfl

/-- The square with fixed bottom b, constant top at g and prescribed left edge l. -/
abbrev Box (b : Vertex (Arr C)) (g : B ⟶ C) (l : B ⟶ Arr C) :=
  fiberProduct (lift (lift (SSet.const b) (still g)) l)
    (lift (lift (src (Arr C)) (tgt (Arr C))) (act (src C)))
abbrev obj (b : Vertex (Arr C)) (g : B ⟶ C) (l : B ⟶ Arr C) : Box b g l ⟶ B := first _ _
abbrev win (b : Vertex (Arr C)) (g : B ⟶ C) (l : B ⟶ Arr C) : Box b g l ⟶ Arr (Arr C) := second _ _

section
variable {b : Vertex (Arr C)} {g : B ⟶ C} {l : B ⟶ Arr C}
lemma boxSides (a : T ⟶ Box b g l) :
    (a ≫ win b g l) ≫ src _ = SSet.const b ∧
    (a ≫ win b g l) ≫ tgt _ = still ((a ≫ obj b g l) ≫ g) ∧
    (a ≫ win b g l) ≫ act (src C) = (a ≫ obj b g l) ≫ l := by
  have e := congrArg (a ≫ ·) (fiberProductSquare
    (lift (lift (SSet.const b) (still g)) l)
    (lift (lift (src (Arr C)) (tgt (Arr C))) (act (src C)))).w.symm
  rw [← Category.assoc,← Category.assoc,comp_lift,comp_lift,comp_lift,comp_lift,
    comp_const,stillPre] at e
  have d := congrArg (· ≫ fst _ _) e
  simp only [lift_fst] at d
  exact ⟨by simpa only [lift_fst] using congrArg (· ≫ fst _ _) d,
    by simpa only [lift_snd] using congrArg (· ≫ snd _ _) d,
    by simpa only [lift_snd] using congrArg (· ≫ snd _ _) e⟩

lemma makeBox (a : T ⟶ B) (w : T ⟶ Arr (Arr C))
    (s : w ≫ src _ = SSet.const b) (t : w ≫ tgt _ = still (a ≫ g))
    (k : w ≫ act (src C) = a ≫ l) :
    ∃ d : T ⟶ Box b g l, d ≫ obj b g l = a ∧ d ≫ win b g l = w := by
  refine ⟨pairOver a w ?_,rfl,rfl⟩
  simp only [comp_lift,comp_const,stillPre,s,t,k]
end

section Convert
variable {x : Vertex (Under t)} {h : B ⟶ Under t}
abbrev Wide (x : Vertex (Under t)) (h : B ⟶ Under t) :=
  Box x.val.2 (h ≫ forget t) (h ≫ sectionMap t)
abbrev Narrow (x : Vertex (Under t)) (h : B ⟶ Under t) := paths (SSet.const x) h
abbrev fp (x : Vertex (Under t)) (h : B ⟶ Under t) : Wide x h ⟶ B := obj _ _ _
abbrev fw (x : Vertex (Under t)) (h : B ⟶ Under t) : Wide x h ⟶ Arr (Arr C) := win _ _ _
abbrev np (x : Vertex (Under t)) (h : B ⟶ Under t) : Narrow x h ⟶ B := base _ _
abbrev nw (x : Vertex (Under t)) (h : B ⟶ Under t) : Narrow x h ⟶ Arr (Arr C) :=
  leg _ _ ≫ act (sectionMap t)

lemma fsides (a : T ⟶ Wide x h) :
    (a ≫ fw x h) ≫ src _ = SSet.const x.val.2 ∧
    (a ≫ fw x h) ≫ tgt _ = still (((a ≫ fp x h) ≫ h) ≫ forget t) ∧
    (a ≫ fw x h) ≫ act (src C) = ((a ≫ fp x h) ≫ h) ≫ sectionMap t := boxSides a

lemma nsides (a : T ⟶ Narrow x h) :
    (a ≫ nw x h) ≫ src _ = SSet.const x.val.2 ∧
    (a ≫ nw x h) ≫ tgt _ = ((a ≫ np x h) ≫ h) ≫ sectionMap t ∧
    (a ≫ nw x h) ≫ act (src C) = still (SSet.const t) := by
  have e := endsOf a
  rw [comp_const] at e
  unfold nw
  rw [← Category.assoc]
  refine ⟨?_,?_,?_⟩
  · rw [src,ev,e.1,const_comp]; rfl
  · rw [tgt,ev,e.2]
  · exact (arrSides (a ≫ leg _ _)).1.trans (stillAct _ _)

lemma nExt {a b : T ⟶ Narrow x h} (p : a ≫ np x h = b ≫ np x h)
    (w : a ≫ nw x h = b ≫ nw x h) : a = b := by
  apply over_ext p
  apply uncurry_injective
  apply sectionExt
  rw [← uncurry_natural_right,← uncurry_natural_right]
  exact congrArg uncurry w

lemma makeNarrow (a : T ⟶ B) (w : T ⟶ Arr (Arr C)) (s : w ≫ src _ = SSet.const x.val.2)
    (r : w ≫ tgt _ = (a ≫ h) ≫ sectionMap t) (k : w ≫ act (src C) = still (SSet.const t)) :
    ∃ d : T ⟶ Narrow x h, d ≫ np x h = a ∧ d ≫ nw x h = w := by
  let v := w ≫ act (tgt C)
  obtain ⟨e,_,he⟩ := bundle (f := SSet.const t) (g := 𝟙 C) v w
    (k.trans (stillAct _ _).symm) (by unfold act; rw [CategoryTheory.Functor.map_id,Category.comp_id])
  have es : e ≫ src _ = a ≫ SSet.const x := by
    apply sectionExt
    rw [src,← ev,he,s,comp_const,const_comp]; rfl
  have et : e ≫ tgt _ = a ≫ h := by
    apply sectionExt
    rw [tgt,← ev,he,r]
  exact ⟨pack a e es et,rfl,he⟩

def Match (a : T ⟶ Wide x h) (d : T ⟶ Narrow x h) (v : T ⟶ Tet C) : Prop :=
  a ≫ fp x h = d ≫ np x h ∧ tri (a ≫ fw x h) 0 = tri (d ≫ nw x h) 0 ∧
  v ≫ side C 0 = deg 1 (((a ≫ fp x h) ≫ h) ≫ sectionMap t) ∧
  v ≫ side C 1 = tri (a ≫ fw x h) 1 ∧
  v ≫ side C 2 = tri (d ≫ nw x h) 1 ∧
  v ≫ side C 3 = deg 0 (((a ≫ fp x h) ≫ h) ≫ sectionMap t)

lemma Match.pre {a : T ⟶ Wide x h} {d : T ⟶ Narrow x h} {v : T ⟶ Tet C}
    (m : Match a d v) (i : U ⟶ T) : Match (i ≫ a) (i ≫ d) (i ≫ v) := by
  obtain ⟨p,q,r,s,w,k⟩ := m
  unfold Match
  simp only [Category.assoc i,triPre,degPre,p,q,r,s,w,k,and_self]

lemma Match.unique {a : T ⟶ Wide x h} {d e : T ⟶ Narrow x h} {v : T ⟶ Tet C}
    (m : Match a d v) (n : Match a e v) : d = e :=
  nExt (m.1.symm.trans n.1) (Square.ext (m.2.1.symm.trans n.2.1)
    (m.2.2.2.2.1.symm.trans n.2.2.2.2.1))

lemma Match.unique' {a b : T ⟶ Wide x h} {d : T ⟶ Narrow x h} {v : T ⟶ Tet C}
    (m : Match a d v) (n : Match b d v) : a = b :=
  over_ext (m.1.trans n.1.symm) (Square.ext (m.2.1.trans n.2.1.symm)
    (m.2.2.2.1.symm.trans n.2.2.2.1))

def Faces (a : T ⟶ Wide x h) (v : T ⟶ Tet C) : Prop :=
  v ≫ side C 0 = deg 1 (((a ≫ fp x h) ≫ h) ≫ sectionMap t) ∧
  v ≫ side C 1 = tri (a ≫ fw x h) 1 ∧
  v ≫ side C 3 = deg 0 (((a ≫ fp x h) ≫ h) ≫ sectionMap t)

lemma ofFaces {a : T ⟶ Wide x h} {v : T ⟶ Tet C} (m : Faces a v) :
    ∃ d, Match a d v := by
  let z := v ≫ side C 2
  have h1 : (v ≫ side C 1) ≫ edgeRestriction C 1 = z ≫ edgeRestriction C 1 :=
    overlapSide v 1 2 (by decide)
  rw [m.2.1] at h1
  obtain ⟨w,w₀,w₁⟩ := Square.glue _ z ((seam (a ≫ fw x h)).trans h1)
  have h0 : (v ≫ side C 0) ≫ edgeRestriction C 1 = z ≫ edgeRestriction C 0 :=
    overlapSide v 0 2 (by decide)
  have h2 : z ≫ edgeRestriction C 2 = (v ≫ side C 3) ≫ edgeRestriction C 2 :=
    overlapSide v 2 3 (by decide)
  obtain ⟨d,p,q⟩ := makeNarrow (x := x) (h := h) (a ≫ fp x h) w
    (by rw [← bottom,w₀,bottom,(fsides a).1])
    (by rw [← Square.top,w₁,← h0,m.1,degId 1 _ 1 (.inl rfl)])
    (by rw [← Square.left,w₁,h2,m.2.2,degStart (sectionEnds _).1])
  exact ⟨d,p.symm,by rw [q,w₀],m.1,m.2.1,by rw [q,w₁],m.2.2⟩


lemma swing {w : T ⟶ Arr (Arr C)} {v : T ⟶ Tet C} {u : T ⟶ Arr C}
    (k : v ≫ side C 0 = deg 1 u) (m : v ≫ side C 2 = tri w 1)
    (l : v ≫ side C 3 = deg 0 u) :
    ∃ w' : T ⟶ Arr (Arr C), tri w' 0 = tri w 0 ∧ tri w' 1 = v ≫ side C 1 ∧
      w' ≫ tgt _ = still (u ≫ tgt C) ∧ w' ≫ act (src C) = u := by
  let z := v ≫ side C 1
  have h1 : z ≫ edgeRestriction C 1 = (v ≫ side C 2) ≫ edgeRestriction C 1 :=
    overlapSide v 1 2 (by decide)
  rw [m] at h1
  obtain ⟨a,a₀,a₁⟩ := Square.glue _ z ((seam w).trans h1.symm)
  have h0 : (v ≫ side C 0) ≫ edgeRestriction C 0 = z ≫ edgeRestriction C 0 :=
    overlapSide v 0 1 (by decide)
  have h2 : z ≫ edgeRestriction C 2 = (v ≫ side C 3) ≫ edgeRestriction C 1 :=
    overlapSide v 1 3 (by decide)
  exact ⟨a,a₀,a₁,by rw [← Square.top,a₁,← h0,k,degEnd],
    by rw [← Square.left,a₁,h2,l,degId 0 _ 1 (.inr rfl)]⟩

lemma swingLift [C.Quasicategory] (i : U ⟶ T) [Mono i]
    (w : T ⟶ Arr (Arr C)) (u : T ⟶ Arr C)
    (s : u ≫ src _ = SSet.const t) (e : w ≫ tgt _ = u)
    (k : w ≫ act (src C) = still (SSet.const t)) (v : U ⟶ Tet C)
    (a : v ≫ side C 0 = i ≫ deg 1 u) (b : v ≫ side C 2 = i ≫ tri w 1)
    (c : v ≫ side C 3 = i ≫ deg 0 u) :
    ∃ z : T ⟶ Tet C, z ≫ side C 0 = deg 1 u ∧ z ≫ side C 2 = tri w 1 ∧
      z ≫ side C 3 = deg 0 u ∧ i ≫ z = v :=
  liftOther i v _ _ _
    (by rw [degId 1 _ 1 (.inl rfl),Square.top,e])
    (by rw [degId 1 _ 2 (.inr rfl),degId 0 _ 0 (.inl rfl)])
    (by rw [Square.left,k,degStart s]) a b c

def horns (x : Vertex (Under t)) (h : B ⟶ Under t) :=
  triple (deg 1 (((fp x h) ≫ h) ≫ sectionMap t)) (tri (fw x h) 1)
    (deg 0 (((fp x h) ≫ h) ≫ sectionMap t))
abbrev restriction (C : SSet.{u+1}) := triple (side C 0) (side C 1) (side C 3)
abbrev Joint (x : Vertex (Under t)) (h : B ⟶ Under t) :=
  fiberProduct (horns x h) (restriction C)
abbrev out (x : Vertex (Under t)) (h : B ⟶ Under t) : Joint x h ⟶ Wide x h := first _ _
abbrev tet (x : Vertex (Under t)) (h : B ⟶ Under t) : Joint x h ⟶ Tet C := second _ _

lemma facesIff (a : T ⟶ Wide x h) (v : T ⟶ Tet C) :
    a ≫ horns x h = v ≫ restriction C ↔ Faces a v := by
  rw [eq_comm]
  unfold horns restriction Faces
  simp only [triple,comp_lift,← triPre,← degPre,Category.assoc]
  exact tripleEq

lemma actual (x : Vertex (Under t)) (h : B ⟶ Under t) : Faces (out x h) (tet x h) :=
  (facesIff _ _).mp (fiberProductSquare _ _).w

def inward (x : Vertex (Under t)) (h : B ⟶ Under t) : Joint x h ⟶ Narrow x h :=
  (ofFaces (actual x h)).choose

lemma matching (a : T ⟶ Joint x h) :
    Match (a ≫ out x h) (a ≫ inward x h) (a ≫ tet x h) :=
  (ofFaces (actual x h)).choose_spec.pre a

lemma outTrivial [C.Quasicategory] (x : Vertex (Under t)) (h : B ⟶ Under t) :
    Kan.Trivial (out x h) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {p a} sq => ?_⟩
  obtain ⟨_,_,k,l,_,m⟩ := matching p
  rw [sq.w,Category.assoc i,Category.assoc i,Category.assoc i,degPre] at k m
  rw [sq.w,Category.assoc i,triPre] at l
  let u := ((a ≫ fp x h) ≫ h) ≫ sectionMap t
  obtain ⟨v,v₀,v₁,v₃,iv⟩ := liftMiddle i (p ≫ tet x h) (deg 1 u) (tri (a ≫ fw x h) 1)
    (deg 0 u)
    (by rw [degEnd,Square.top,(fsides a).2.1,(sectionEnds _).2])
    (by rw [degId 1 _ 2 (.inr rfl),degId 0 _ 0 (.inl rfl)])
    (by rw [Square.left,(fsides a).2.2,degId 0 _ 1 (.inr rfl)]) k l m
  exact ⟨⟨pairOver a v ((facesIff _ _).mpr ⟨v₀,v₁,v₃⟩),over_ext sq.w.symm iv,rfl⟩⟩

lemma inwardTrivial [C.Quasicategory] (x : Vertex (Under t)) (h : B ⟶ Under t) :
    Kan.Trivial (inward x h) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {p d} sq => ?_⟩
  obtain ⟨e,_,k,_,l,m⟩ := matching p
  rw [e,sq.w,Category.assoc i,Category.assoc i,Category.assoc i,degPre] at k m
  rw [sq.w,Category.assoc i,triPre] at l
  obtain ⟨v,v₀,v₂,v₃,iv⟩ := swingLift i (d ≫ nw x h) _ (sectionEnds _).1
    (nsides d).2.1 (nsides d).2.2 _ k l m
  obtain ⟨w,w₀,w₁,wt,wl⟩ := swing v₀ v₂ v₃
  obtain ⟨a,ap,aw⟩ := makeBox (b := x.val.2) (g := h ≫ forget t) (l := h ≫ sectionMap t)
    (d ≫ np x h) w (by rw [← bottom,w₀,bottom,(nsides d).1])
    (by rw [wt,(sectionEnds _).2]; rfl) wl
  have ma : Match a d v := by
    change a ≫ fp x h = _ at ap
    change a ≫ fw x h = _ at aw
    unfold Match
    rw [ap,aw]
    exact ⟨rfl,w₀,v₀,w₁.symm,v₂,v₃⟩
  let g := pairOver a v ((facesIff _ _).mpr ⟨ma.2.2.1,ma.2.2.2.1,ma.2.2.2.2.2⟩)
  have gd : g ≫ inward x h = d := (matching g).unique ma
  refine ⟨⟨g,over_ext ?_ (show (i ≫ g) ≫ tet x h = p ≫ tet x h from iv),gd⟩⟩
  have hi := matching (i ≫ g)
  rw [Category.assoc i g (inward x h),gd,← sq.w,
    show (i ≫ g) ≫ tet x h = p ≫ tet x h from iv] at hi
  exact hi.unique' (matching p)

lemma wideInitial [C.Quasicategory] (x : Vertex (Under t)) (h : B ⟶ Under t)
    (d : Vertex (Narrow x h)) (hd : Initial d) :
    ∃ a : Vertex (Wide x h), Initial a ∧ (fp x h).app _ a = foot d := by
  obtain ⟨w,e⟩ := liftVertex _ (inwardTrivial x h) d
  have hw : Initial w := initialLift _ (inwardTrivial x h) (by rw [e]; exact hd)
  refine ⟨_,initialDown _ (outTrivial x h) hw,?_⟩
  have q := (ofFaces (actual x h)).choose_spec.1
  change (out x h ≫ fp x h).app _ w = (np x h).app _ d
  rw [show out x h ≫ fp x h = inward x h ≫ np x h from q,← e]; rfl
end Convert


section Apex
variable {f : J ⟶ C} {g : A ⟶ C}
abbrev Over (f : J ⟶ C) (g : A ⟶ C) := paths (g ≫ fixedDiagram f) (g ≫ Mot.diagonal J C)
abbrev tip (f : J ⟶ C) (g : A ⟶ C) : Over f g ⟶ A := base _ _
def arm (a : T ⟶ Over f g) : J ⊗ T ⟶ Arr C := Border.swap (a ≫ leg _ _)

lemma armPre (a : T ⟶ Over f g) (i : U ⟶ T) :
    arm (i ≫ a) = (J ◁ i) ≫ arm a := by rw [arm,Category.assoc,swapLeft]; rfl

lemma armEnds (a : T ⟶ Over f g) :
    arm a ≫ src C = fst _ _ ≫ f ∧ arm a ≫ tgt C = snd _ _ ≫ a ≫ tip f g ≫ g := by
  unfold arm
  constructor
  · rw [src,swapEnd,(endsOf a).1]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl
  · rw [tgt,swapEnd,(endsOf a).2]
    change uncurry ((a ≫ tip f g) ≫ g ≫ Mot.diagonal J C) = _
    rw [Mot.diagonal,uncurry_natural_left,uncurry_natural_left,uncurry_curry]; rfl

lemma extOver {a b : T ⟶ Over f g} (ha : a ≫ tip f g = b ≫ tip f g)
    (hb : arm a = arm b) : a = b := over_ext ha (swapInj hb)

lemma realize (f : J ⟶ C) (g : A ⟶ C) (b : T ⟶ A) (e : J ⊗ T ⟶ Arr C)
    (s : e ≫ src C = fst _ _ ≫ f) (t : e ≫ tgt C = snd _ _ ≫ b ≫ g) :
    ∃ a : T ⟶ Over f g, a ≫ tip f g = b ∧ arm a = e := by
  obtain ⟨w,rfl⟩ := swapSurj e
  have l : w ≫ src _ = b ≫ g ≫ fixedDiagram f := by
    apply uncurry_injective
    rw [src,← swapEnd]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    exact s
  have r : w ≫ tgt _ = b ≫ g ≫ Mot.diagonal J C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,Mot.diagonal,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    exact t
  exact ⟨pack b w l r,rfl,rfl⟩

def rect (a : T ⟶ Over f g) (j : Δ[1] ⟶ J) :=
  (a ≫ leg (g ≫ fixedDiagram f) (g ≫ Mot.diagonal J C)) ≫ act ((pre j).app C)

lemma swapRect (a : T ⟶ Over f g) (j : Δ[1] ⟶ J) :
    Border.swap (rect a j) = (j ▷ T) ≫ arm a := swapPre _ _

lemma rectPre (a : T ⟶ Over f g) (j : Δ[1] ⟶ J) (i : U ⟶ T) :
    rect (i ≫ a) j = i ≫ rect a j := by simp only [rect,Category.assoc]

lemma namedUncurry (f : J ⟶ C) (T : SSet.{u+1}) :
    uncurry (SSet.const (X := T) (Named f)) = fst _ _ ≫ f := by
  rw [constName,uncurry_natural_left,Mot.name,uncurry_curry]; rfl

lemma rectEnds (a : T ⟶ Over f g) (j : Δ[1] ⟶ J) :
    rect a j ≫ src _ = SSet.const (Named (j ≫ f)) ∧
    rect a j ≫ tgt _ = still ((a ≫ tip f g) ≫ g) := by
  constructor <;> apply uncurry_injective
  · rw [src,← swapEnd,swapRect,Category.assoc,(armEnds a).1,namedUncurry]; rfl
  · rw [tgt,← swapEnd,swapRect,Category.assoc,(armEnds a).2,still,uncurry_curry]; rfl

open MotCellsContract
lemma monoLeft (J : SSet.{u+1}) (i : U ⟶ T) [Mono i] : Mono (J ◁ i) := by
  constructor
  intro Z a b e
  apply CartesianMonoidalCategory.hom_ext
  · exact congrArg (· ≫ fst J T) e
  · apply (cancel_mono i).mp
    exact congrArg (· ≫ snd J T) e

lemma project [C.Quasicategory] [A.Quasicategory] (f : J ⟶ C) (g : A ⟶ C)
    (p : C ⟶ A) [InnerFibration p] (e : g ≫ p = 𝟙 A)
    (l : ∀ x : Vertex C, ∀ y : Vertex A, Border.Local p x (g.app _ y)) :
    ∃ q : Over f g ⟶ cocones (f ≫ p), Kan.Trivial q ∧
      q ≫ base (fixedDiagram (f ≫ p)) (Mot.diagonal J A) = tip f g := by
  let d := arm (𝟙 (Over f g)) ≫ act p
  have s : d ≫ src A = fst _ _ ≫ f ≫ p := by
    unfold d; rw [src,ev,(armEnds _).1,Category.assoc]
  have t : d ≫ tgt A = snd _ _ ≫ tip f g ≫ 𝟙 A := by
    unfold d; rw [tgt,ev,(armEnds _).2]; simp only [Category.assoc,e,Category.id_comp]
  obtain ⟨q,qb,qa⟩ := realize (f ≫ p) (𝟙 A) (tip f g) d s t
  have tr : Kan.Trivial q := by
    intro U T i hi
    have : Mono i := hi
    have := monoLeft J i
    refine ⟨fun {a b} sq => ?_⟩
    let c := b ≫ tip (f ≫ p) (𝟙 A)
    have ac : a ≫ tip f g = i ≫ c := by
      unfold c; rw [← qb,← Category.assoc,← Category.assoc,sq.w,Category.assoc]
    obtain ⟨v,vs,vt,vp,iv⟩ := moving p (fst J T ≫ f) (snd _ _ ≫ c ≫ g) (arm b)
      (by rw [(armEnds _).1,Category.assoc])
      (by rw [(armEnds _).2]; simp only [Category.assoc,e,Category.comp_id]; rfl)
      (fun x y => l _ _) (J ◁ i) (arm a) (by rw [(armEnds _).1]; rfl)
      (by rw [(armEnds _).2,← Category.assoc a,ac]; rfl)
      (by have r := congrArg arm sq.w
          rw [armPre,armPre,qa] at r
          rw [← r]; unfold d; rw [← Category.assoc,← armPre,Category.comp_id])
    obtain ⟨u,ub,ua⟩ := realize f g c v vs vt
    refine ⟨⟨u,extOver (by rw [Category.assoc,ub,ac]) (by rw [armPre,ua,iv]),extOver ?_ ?_⟩⟩
    · rw [Category.assoc,qb,ub]
    · rw [armPre,qa]; unfold d; rw [← Category.assoc,← armPre,Category.comp_id,ua,vp]
  exact ⟨q,tr,qb⟩
end Apex


open MotCellsContract
abbrev S := Motivic.Span.{u}
abbrev j₁ := horn₂₀.ι₀₁.{u+1}
abbrev j₂ := horn₂₀.ι₀₂.{u+1}

lemma common (T : SSet.{u+1}) :
    atEnd 0 T ≫ (j₁ ▷ T) = atEnd 0 T ≫ (j₂ ▷ T) := by
  have h := horn₂₀.isPushout.{u+1}.w
  rw [stdSimplex.δ_one_eq_const] at h
  exact congrArg (fun d => (CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.const 0 0 _)) (𝟙 T)) ≫ (d ▷ T)) h

section
variable {f : S ⟶ C} {g : A ⟶ C}
lemma shared (a : T ⟶ Over f g) :
    rect a j₁ ≫ act (src C) = rect a j₂ ≫ act (src C) := by
  rw [src,← swapSide,← swapSide,swapRect,swapRect,← Category.assoc,← Category.assoc,common]

lemma doubleExt {a d : T ⟶ Over f g} (h : a ≫ tip f g = d ≫ tip f g)
    (r : rect a j₁ = rect d j₁) (s : rect a j₂ = rect d j₂) : a = d := by
  apply extOver h
  apply (horn₂₀.isPushout.map (tensorRight T)).hom_ext
  · exact (swapRect a j₁).symm.trans ((congrArg Border.swap r).trans (swapRect d j₁))
  · exact (swapRect a j₂).symm.trans ((congrArg Border.swap s).trans (swapRect d j₂))

lemma combine (f : S ⟶ C) (g : A ⟶ C) (a : T ⟶ A) (w v : T ⟶ Arr (Arr C))
    (ws : w ≫ src _ = SSet.const (Named (j₁ ≫ f))) (wt : w ≫ tgt _ = still (a ≫ g))
    (vs : v ≫ src _ = SSet.const (Named (j₂ ≫ f))) (vt : v ≫ tgt _ = still (a ≫ g))
    (eq : w ≫ act (src C) = v ≫ act (src C)) :
    ∃ u : T ⟶ Over f g, u ≫ tip f g = a ∧ rect u j₁ = w ∧ rect u j₂ = v := by
  let p := horn₂₀.isPushout.{u+1}.map (tensorRight T)
  have k : (stdSimplex.δ (1 : Fin 2) ▷ T) ≫ Border.swap w =
      (stdSimplex.δ (1 : Fin 2) ▷ T) ≫ Border.swap v := by
    rw [stdSimplex.δ_one_eq_const]
    change (snd _ _ ≫ atEnd 0 T) ≫ _ = (snd _ _ ≫ atEnd 0 T) ≫ _
    rw [Category.assoc,Category.assoc,swapSide,swapSide]; exact congrArg (_ ≫ ·) eq
  let z := p.desc _ _ k
  have z₁ : (j₁ ▷ T) ≫ z = Border.swap w := p.inl_desc _ _ _
  have z₂ : (j₂ ▷ T) ≫ z = Border.swap v := p.inr_desc _ _ _
  have s : z ≫ src C = fst _ _ ≫ f := by
    apply p.hom_ext
    · change (j₁ ▷ T) ≫ z ≫ _ = (j₁ ▷ T) ≫ _
      rw [← Category.assoc,z₁,src,swapEnd,ws,namedUncurry]; rfl
    · change (j₂ ▷ T) ≫ z ≫ _ = (j₂ ▷ T) ≫ _
      rw [← Category.assoc,z₂,src,swapEnd,vs,namedUncurry]; rfl
  have t : z ≫ tgt C = snd _ _ ≫ a ≫ g := by
    apply p.hom_ext
    · change (j₁ ▷ T) ≫ z ≫ _ = (j₁ ▷ T) ≫ _
      rw [← Category.assoc,z₁,tgt,swapEnd,wt,still,uncurry_curry]; rfl
    · change (j₂ ▷ T) ≫ z ≫ _ = (j₂ ▷ T) ≫ _
      rw [← Category.assoc,z₂,tgt,swapEnd,vt,still,uncurry_curry]; rfl
  obtain ⟨u,hu,eu⟩ := realize f g a z s t
  exact ⟨u,hu,swapInj (by rw [swapRect,eu,z₁]),swapInj (by rw [swapRect,eu,z₂])⟩

abbrev Back (f : S ⟶ C) (g : A ⟶ C) := Lens (Named (j₂ ≫ f)) g
abbrev bp (f : S ⟶ C) (g : A ⟶ C) : Back f g ⟶ A := point _ _
abbrev bw (f : S ⟶ C) (g : A ⟶ C) : Back f g ⟶ Arr (Arr C) := panel _ _
abbrev rootLeg (f : S ⟶ C) (g : A ⟶ C) := bw f g ≫ act (src C)

def back (f : S ⟶ C) (g : A ⟶ C) : Over f g ⟶ Back f g :=
  pack (tip f g) (rect (𝟙 _) j₂)
    (by rw [(rectEnds _ _).1,comp_const])
    (by rw [(rectEnds _ _).2,Category.id_comp,stillPre])
lemma backTip (a : T ⟶ Over f g) : (a ≫ back f g) ≫ bp f g = a ≫ tip f g := rfl
lemma backPanel (a : T ⟶ Over f g) : (a ≫ back f g) ≫ bw f g = rect a j₂ := by
  change a ≫ rect (𝟙 (Over f g)) j₂ = _
  rw [← rectPre,Category.comp_id]
end


lemma basedMove [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (i : U ⟶ T) [Mono i] (f : Δ[1] ⟶ C) (g : T ⟶ C)
    (h : ∀ x : Vertex Δ[1], ∀ y : Vertex T, Border.Local p (f.app _ x) (g.app _ y))
    (a : Δ[1] ⊗ U ⟶ Arr C) (b : T ⟶ Arr C) (d : Δ[1] ⊗ T ⟶ Arr D)
    (s : a ≫ src _ = fst _ _ ≫ f) (t : a ≫ tgt _ = snd _ _ ≫ i ≫ g)
    (e : a ≫ act p = (Δ[1] ◁ i) ≫ d)
    (bs : b ≫ src _ = atEnd 0 T ≫ fst _ _ ≫ f) (bt : b ≫ tgt _ = g)
    (be : b ≫ act p = atEnd 0 T ≫ d) (w : atEnd 0 U ≫ a = i ≫ b)
    (ds : d ≫ src _ = fst _ _ ≫ f ≫ p) (dt : d ≫ tgt _ = snd _ _ ≫ g ≫ p) :
    ∃ v : Δ[1] ⊗ T ⟶ Arr C, v ≫ src _ = fst _ _ ≫ f ∧ v ≫ tgt _ = snd _ _ ≫ g ∧
      v ≫ act p = d ∧ (Δ[1] ◁ i) ≫ v = a ∧ atEnd 0 T ≫ v = b := by
  obtain ⟨P,m,hm,r,l,k,lm,km,lr,kr,ext⟩ :=
    MotCellsContract.glue i (stdSimplex.const 1 0 _) ((β_ _ _).hom ≫ a) b
      (by rw [← Category.assoc]; exact w)
  let j := m ≫ (β_ _ _).hom
  have kj : k ≫ j = atEnd 0 T := by unfold j; rw [← Category.assoc,km]; rfl
  have aux {X : SSet.{u+1}} (q : Arr C ⟶ X) (v : Δ[1] ⊗ T ⟶ X)
      (u : a ≫ q = (Δ[1] ◁ i) ≫ v) (z : b ≫ q = atEnd 0 T ≫ v) :
      r ≫ q = j ≫ v := by
    apply ext
    · rw [← Category.assoc,lr,Category.assoc,u,← Category.assoc l]
      unfold j; rw [← Category.assoc l,lm]; rfl
    · rw [← Category.assoc,kr,← Category.assoc,kj,z]
  obtain ⟨v,vs,vt,vp,jv⟩ := moving p (fst _ _ ≫ f) (snd _ _ ≫ g) d ds dt
    (fun x y => h x.1 y.2) j r (aux _ _ s bs) (aux _ _ t bt) (aux _ _ e be)
  refine ⟨v,vs,vt,vp,?_,by rw [← kj,Category.assoc,jv,kr]⟩
  apply (cancel_epi (β_ U Δ[1]).hom).mp
  rw [← Category.assoc,show (β_ U Δ[1]).hom ≫ Δ[1] ◁ i = l ≫ j by
    unfold j; rw [← Category.assoc l,lm]; rfl,Category.assoc,jv,lr]


section Compare
variable {f : S ⟶ C} {g : A ⟶ C}
lemma projectedSides (p : C ⟶ D) (a : T ⟶ Over f g) :
    (rect a j₁ ≫ act (act p)) ≫ src _ = SSet.const ((act p).app _ (Named (j₁ ≫ f))) ∧
    (rect a j₁ ≫ act (act p)) ≫ tgt _ = still (((a ≫ back f g) ≫ bp f g ≫ g) ≫ p) ∧
    (rect a j₁ ≫ act (act p)) ≫ act (src D) = (a ≫ back f g) ≫ rootLeg f g ≫ act p := by
  refine ⟨by rw [src,ev,(rectEnds _ _).1,const_comp],?_,?_⟩
  · rw [tgt,ev,(rectEnds _ _).2,stillPost]; rfl
  · have ep : act p ≫ src D = src C ≫ p := by
      simpa only [Category.id_comp] using ev (𝟙 (Arr C)) p 0
    rw [actComp,ep,← actComp,shared,rootLeg,← Category.assoc (a ≫ back f g),
      ← Category.assoc (a ≫ back f g),backPanel]

lemma compare [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (f : S ⟶ C) (g : A ⟶ C) (b : Vertex (Arr D))
    (u : Back f g ⟶ D) (v : Back f g ⟶ Arr D)
    (hb : (act p).app _ (Named (j₁ ≫ f)) = b)
    (hu : (bp f g ≫ g) ≫ p = u) (hv : rootLeg f g ≫ act p = v)
    (loc : ∀ j : Vertex Δ[1], ∀ y : Vertex A, Border.Local p ((j₁ ≫ f).app _ j) (g.app _ y)) :
    ∃ q : Over f g ⟶ Box b u v, Kan.Trivial q ∧ q ≫ obj b u v = back f g := by
  subst b; subst u; subst v
  obtain ⟨s,t,e⟩ := projectedSides p (𝟙 (Over f g))
  rw [Category.id_comp] at t e
  obtain ⟨q,qp,qw⟩ := makeBox (g := (bp f g ≫ g) ≫ p) (l := rootLeg f g ≫ act p)
    (back f g) _ s t e
  refine ⟨q,?_,qp⟩
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a d} sq => ?_⟩
  let y := d ≫ obj _ _ _
  let w := d ≫ win _ _ _
  have ya : a ≫ back f g = i ≫ y := by unfold y; rw [← qp,← Category.assoc,← Category.assoc,sq.w,Category.assoc]
  have wa : rect a j₁ ≫ act (act p) = i ≫ w := by
    unfold w
    rw [← Category.assoc,← sq.w,Category.assoc,qw,← Category.assoc,← rectPre,Category.comp_id]
  have ws : w ≫ src _ = _ := (boxSides d).1
  have wt : w ≫ tgt _ = _ := (boxSides d).2.1
  have wl : w ≫ act (src D) = _ := (boxSides d).2.2
  let k := (y ≫ bp f g) ≫ g
  let m := y ≫ bw f g
  have ms : m ≫ src _ = _ := (panelEnds y).1
  have mt : m ≫ tgt _ = still k := (panelEnds y).2
  have be := sideEnds m ms mt 0
  have se : atEnd 0 T ≫ fst _ _ ≫ j₁ ≫ f = SSet.const ((src C).app _ (Named (j₂ ≫ f))) := by
    change ((atEnd 0 T ≫ (j₁ ▷ T)) ≫ fst _ _) ≫ f = _
    rw [common]
    change SSet.const (stdSimplex.const 1 0 _) ≫ (j₂ ≫ f) = _
    rw [const_comp]; rfl
  have st : a ≫ tip f g = i ≫ y ≫ bp f g := by rw [← backTip,ya,Category.assoc]
  obtain ⟨r,rs,rt,rp,ir,rr⟩ := basedMove p i (j₁ ≫ f) k (fun j z => loc j ((y ≫ bp f g).app _ z))
    (Border.swap (rect a j₁)) (m ≫ act (src C)) (Border.swap w)
    (by rw [src,swapEnd,(rectEnds _ _).1,namedUncurry])
    (by rw [tgt,swapEnd,(rectEnds _ _).2,st,still,uncurry_curry]; rfl)
    (by rw [← swapRight,wa,swapLeft])
    (be.1.trans se.symm) be.2
    (by rw [swapSide]; exact wl.symm)
    (by rw [swapSide,show evalAt C 1 0 = src C from rfl,shared,← backPanel,ya]; rfl)
    (by rw [src,swapEnd,ws,MotYonedaFree.namedPost,namedUncurry])
    (by rw [tgt,swapEnd,wt,still,uncurry_curry]; rfl)
  obtain ⟨z,rfl⟩ := swapSurj r
  obtain ⟨c,cb,c₁,c₂⟩ := combine f g (y ≫ bp f g) z m
    (uncurry_injective (by rw [src,← swapEnd,rs,namedUncurry]))
    (uncurry_injective (by rw [tgt,← swapEnd,rt,still,uncurry_curry]))
    ms mt ((swapSide z 0).symm.trans rr)
  have cy : c ≫ back f g = y := over_ext ((backTip c).trans cb) ((backPanel c).trans c₂)
  refine ⟨⟨c,doubleExt ?_ ?_ ?_,over_ext ?_ ?_⟩⟩
  · rw [Category.assoc,cb,st]
  · rw [rectPre,c₁]; exact swapInj (by rw [swapLeft,ir])
  · rw [rectPre,c₂,← backPanel,ya]; rfl
  · rw [Category.assoc,qp,cy]
  · rw [Category.assoc,qw,← Category.assoc,← rectPre,Category.comp_id,c₁]
    exact swapInj (by rw [swapRight]; exact rp)
end Compare


abbrev E (t : Vertex C) := Frame 0 (forget t)
abbrev P (t : Vertex C) : E t ⟶ C := Frame.proj
abbrev Q (t : Vertex C) : E t ⟶ Under t := Frame.tip
abbrev L (t : Vertex C) : E t ⟶ Arr C := Frame.line

lemma zeroFamily [C.Quasicategory] (z : Vertex (Under t)) (hz : Initial z)
    (a : Vertex (E t)) (ap : (P t).app _ a = t) (aq : (Q t).app _ a = z)
    (al : (L t).app _ a = z.val.2) (g : Under t ⟶ E t)
    (gp : g ≫ P t = forget t) (gq : g ≫ Q t = 𝟙 _) (gl : g ≫ L t = still (forget t)) :
    ∃ d : Under t ⟶ Arr (E t), d ≫ src _ = SSet.const a ∧ d ≫ tgt _ = g ∧
      d ≫ act (P t) = sectionMap t := by
  have : (Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,s,r,_⟩ := MotYoneda.Pointed.coneOfInitial z hz
  let w := e ≫ act (sectionMap t)
  have ws : w ≫ src _ = SSet.const z.val.2 := by unfold w; rw [src,ev,s,const_comp]; rfl
  have wt : w ≫ tgt _ = sectionMap t := by unfold w; rw [tgt,ev,r,Category.id_comp]
  have wl : w ≫ act (src C) = still (SSet.const t) := (arrSides e).1.trans (stillAct _ _)
  have wr : w ≫ act (tgt C) = e ≫ act (forget t) := by
    have h := (arrSides e).2
    rw [act,act,act,act,CategoryTheory.Functor.map_id,Category.comp_id] at h
    exact h
  have ss : sectionMap t ≫ src C = SSet.const t := by
    simpa only [Category.id_comp] using (sectionEnds (𝟙 (Under t))).1
  have st : sectionMap t ≫ tgt C = forget t := by
    simpa only [Category.id_comp] using (sectionEnds (𝟙 (Under t))).2
  obtain ⟨v,v₀,v₂,v₃,_⟩ := swingLift (⊥ : (Under t).Subcomplex).ι w _ ss wt wl
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨m,m₀,_,mt,ml⟩ := swing v₀ v₂ v₃
  have ms : m ≫ src _ = SSet.const z.val.2 := by rw [← bottom,m₀,bottom,ws]
  obtain ⟨d,dp,dq,dl⟩ := Frame.arrowMake 0 (forget t) (sectionMap t) e m ml
    (by change m ≫ act (tgt C) = _; rw [← right,m₀,right,wr])
  change d ≫ act (P t) = _ at dp
  change d ≫ act (Q t) = _ at dq
  change d ≫ act (L t) = _ at dl
  refine ⟨d,Frame.ext ?_ ?_ ?_,Frame.ext ?_ ?_ ?_,dp⟩
  · change (d ≫ src _) ≫ P t = SSet.const a ≫ P t
    rw [src,← ev,dp,ss,const_comp,ap]
  · change (d ≫ src _) ≫ Q t = SSet.const a ≫ Q t
    rw [src,← ev,dq,s,const_comp,aq]
  · change (d ≫ src _) ≫ L t = SSet.const a ≫ L t
    rw [src,← ev,dl,ms,const_comp,al]
  · change (d ≫ tgt _) ≫ P t = g ≫ P t
    rw [tgt,← ev,dp,st,gp]
  · change (d ≫ tgt _) ≫ Q t = g ≫ Q t
    rw [tgt,← ev,dq,r,gq]
  · change (d ≫ tgt _) ≫ L t = g ≫ L t
    rw [tgt,← ev,dl,mt,st,gl]

lemma extendBack {p : C ⟶ D} [InnerFibration p] (b : Vertex (Arr C))
    (g : A ⟶ C) (d : A ⟶ Arr C) (u : A ⟶ Arr D)
    (ds : d ≫ src _ = SSet.const ((tgt C).app _ b)) (dt : d ≫ tgt _ = g)
    (dp : d ≫ act p = u) (e : SSet.const (X := A) b ≫ act p = still (u ≫ src D)) :
    ∃ r : A ⟶ Lens b g, r ≫ point b g = 𝟙 A ∧ (r ≫ panel b g) ≫ act (src C) ≫ act p = u := by
  let a := SSet.const (X := A) b
  have l : a ≫ act p = deg 0 u ≫ edgeRestriction D 2 :=
    e.trans (MotMappingExistence.degOther _ _ _ (.inl ⟨rfl,rfl⟩)).symm
  obtain ⟨v,v₀,v₂,vp⟩ := lift21 ((ihom A).map p) ((Pointwise.flip A D 2).symm (deg 0 u))
    ((Pointwise.flip A C 1).symm d) ((Pointwise.flip A C 1).symm a)
    ((endpoint_iff a d 0 1).mpr (by unfold a; rw [const_comp]; exact ds.symm)).symm
    (by rw [← flip_map,face_flip,dp,degId 0 u 0 (.inl rfl)])
    (by rw [← flip_map,face_flip,l])
  let m := Pointwise.flip A C 2 v
  have m₂ : m ≫ edgeRestriction C 2 = a := by
    apply (Pointwise.flip _ _ 1).symm.injective
    unfold m; rw [← face_flip,Equiv.symm_apply_apply,v₂]
  have m₀ : m ≫ edgeRestriction C 0 = d := by
    apply (Pointwise.flip _ _ 1).symm.injective
    unfold m; rw [← face_flip,Equiv.symm_apply_apply,v₀]
  let k := m ≫ edgeRestriction C 1
  have kp : k ≫ act p = u := by
    apply (Pointwise.flip _ _ 1).symm.injective
    unfold k m
    rw [flip_map,← face_flip,Equiv.symm_apply_apply,δ_naturality_apply,vp,face_flip,
      degId 0 u 1 (.inr rfl)]
  obtain ⟨w,w₀,w₁⟩ := Square.glue m (deg 1 k) (degId 1 k 1 (.inl rfl)).symm
  have kt : k ≫ tgt C = g := (faceEnds m).2.1.trans (by rw [m₀,dt])
  have ws : w ≫ src _ = SSet.const b := by rw [← bottom,w₀,m₂]
  have wt : w ≫ tgt _ = still g := by rw [← Square.top,w₁,degEnd,kt]
  refine ⟨pack (𝟙 A) w (by rw [Category.id_comp,ws]) (by rw [Category.id_comp,wt]),rfl,?_⟩
  change w ≫ act (src C) ≫ act p = u
  rw [← Category.assoc,← Square.left,w₁,degId 1 k 2 (.inr rfl),kp]


lemma localContract {x y : Vertex C} {p : C ⟶ D} (l : Border.Local p x y)
    (h : Contractible (mappingSpace (p.app _ x) (p.app _ y))) :
    Contractible (mappingSpace x y) := by
  intro n a
  let e := (a ≫ forgetEndpoints _ _) ≫ act p
  have es : e ≫ src D = SSet.const (p.app _ x) := by
    unfold e; rw [src,ev,(mem a).1,const_comp]
  have et : e ≫ tgt D = SSet.const (p.app _ y) := by
    unfold e; rw [tgt,ev,(mem a).2,const_comp]
  obtain ⟨d,s,t,k⟩ := extendFixed h e es et
  obtain ⟨b,u,v,w,_⟩ := l ∂Δ[n] _ d (mem a).1 (mem a).2 s t k.symm
  exact ⟨restrictTo b u v,mapExt w⟩

lemma innerTip [C.Quasicategory] [A.Quasicategory] (r : A ⟶ C) :
    InnerFibration (Frame.tip (i := 0) (g := r)) := by
  have : InnerFibration (snd C A) := by
    constructor
    rintro _ _ _ ⟨j,l,r⟩
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨z,k⟩ := Quasicategory.hornFilling l r (a ≫ fst C A)
    exact ⟨⟨lift z b,CartesianMonoidalCategory.hom_ext _ _ k.symm w.w.symm,rfl⟩⟩
  have := endsInner C
  have : InnerFibration (MotMappingPointwise.Span.obj (i := 0) (b := fst C A) (g := snd C A ≫ r)) :=
    Dec.baseInner _ _
  rw [innerFibration_iff]
  exact innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)

lemma backData [C.Quasicategory] (f : S ⟶ E t) (g : Under t ⟶ E t)
    (_gp : g ≫ P t = forget t)
    (e : SSet.const (X := Under t) (Named (j₂ ≫ f)) ≫ act (P t) =
      still (sectionMap t ≫ src C))
    (d : Under t ⟶ Arr (E t))
    (ds : d ≫ src _ = SSet.const ((tgt _).app _ (Named (j₂ ≫ f))))
    (dt : d ≫ tgt _ = g) (dp : d ≫ act (P t) = sectionMap t)
    (a : (P t).app _ ((src _).app _ (Named (j₂ ≫ f))) = t) :
    ∃ (h : Back f g ⟶ Under t) (r : Under t ⟶ Back f g),
      (bp f g ≫ g) ≫ P t = h ≫ forget t ∧ rootLeg f g ≫ act (P t) = h ≫ sectionMap t ∧
      r ≫ bp f g = 𝟙 _ ∧ r ≫ h = 𝟙 _ := by
  have : (Under t).Quasicategory := pathsQuasi _ _
  have : InnerFibration (P t) := Frame.inner 0 _
  obtain ⟨r,rp,re⟩ := extendBack _ g d _ ds dt dp e
  let l := rootLeg f g ≫ act (P t)
  have pw := panelEnds (𝟙 (Back f g))
  simp only [Category.id_comp] at pw
  have b := sideEnds _ pw.1 pw.2 0
  have s : l ≫ src _ = SSet.const t := by
    unfold l; rw [src,ev]; rw [show rootLeg f g ≫ evalAt _ 1 0 = SSet.const ((src _).app _ (Named (j₂ ≫ f))) from b.1,const_comp,a]
  have u : l ≫ tgt _ = (bp f g ≫ g) ≫ P t := by
    unfold l; rw [tgt,ev]; exact congrArg (· ≫ P t) b.2
  let h : Back f g ⟶ Under t := pack ((bp f g ≫ g) ≫ P t) l
    (by rw [comp_const,s]) (by rw [Category.comp_id,u])
  refine ⟨h,r,rfl,rfl,rp,sectionExt ?_⟩
  rw [Category.id_comp]
  exact re

lemma assemble [C.Quasicategory] (x : Vertex (Under t)) (f : S ⟶ E t) (g : Under t ⟶ E t)
    (_gp : g ≫ P t = forget t) (gq : g ≫ Q t = 𝟙 _)
    (loc : ∀ j : Vertex Δ[1], ∀ y : Vertex (Under t),
      Border.Local (P t) ((j₁ ≫ f).app _ j) (g.app _ y))
    (tipLoc : ∀ a : Vertex (E t), ∀ y : Vertex (Under t), Border.Local (Q t) a (g.app _ y))
    (b : (act (P t)).app _ (Named (j₁ ≫ f)) = x.val.2)
    (e : SSet.const (X := Under t) (Named (j₂ ≫ f)) ≫ act (P t) =
      still (sectionMap t ≫ src C))
    (d : Under t ⟶ Arr (E t))
    (ds : d ≫ src _ = SSet.const ((tgt _).app _ (Named (j₂ ≫ f))))
    (dt : d ≫ tgt _ = g) (dp : d ≫ act (P t) = sectionMap t)
    (a : (P t).app _ ((src _).app _ (Named (j₂ ≫ f))) = t)
    (hi : Initial ((Q t).app _ ((tgt _).app _ (Named (j₂ ≫ f))))) :
    ∃ c : Vertex (cocones (f ≫ Q t)), IsColimit _ c ∧ apex _ c = x := by
  have : (Under t).Quasicategory := pathsQuasi _ _
  have : InnerFibration (P t) := Frame.inner 0 _
  have : InnerFibration (Q t) := innerTip _
  have tr : Kan.Trivial (bp f g) :=
    pointTrivial _ _ (fun y => localContract (tipLoc _ y) (hi _))
  have : (Back f g).Quasicategory := up _ tr
  obtain ⟨h,r,hu,hv,rp,rh⟩ := backData f g _gp e d ds dt dp a
  obtain ⟨n,nx,hn⟩ := splitInitial _ _ _ tr rp rh x
  obtain ⟨w,hw,we⟩ := wideInitial x h n hn
  obtain ⟨q,tq,eq⟩ := compare (P t) f g _ _ _ b hu hv loc
  obtain ⟨v,ev⟩ := liftVertex _ tq w
  have iv : Initial v := initialLift _ tq (by rw [ev]; exact hw)
  obtain ⟨p,tp,ep⟩ := project f g (Q t) gq tipLoc
  refine ⟨_,initialDown _ tp iv,?_⟩
  have e1 : (tip f g).app _ v = x := by
    have m : q ≫ fp x h = back f g := eq
    change (bp f g).app _ ((back f g).app _ v) = x
    rw [← m]
    change (bp f g).app _ ((fp x h).app _ (q.app _ v)) = x
    rw [ev,we,nx]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ep _) v).trans e1


lemma realizeName (b : Vertex (Arr C)) : ∃ j : Δ[1] ⟶ C, Named j = b := by
  let j := (ρ_ Δ[1]).inv ≫ uncurry (SSet.const (X := pt) b)
  refine ⟨j,?_⟩
  unfold j; rw [Named,Mot.name,← Category.assoc,Iso.hom_inv_id,Category.id_comp,
    curry_uncurry,constVertex]

lemma pairSpan (a b : Vertex (Arr C)) (e : (src C).app _ a = (src C).app _ b) :
    ∃ f : S ⟶ C, Named (j₁ ≫ f) = a ∧ Named (j₂ ≫ f) = b := by
  obtain ⟨i,rfl⟩ := realizeName a
  obtain ⟨j,rfl⟩ := realizeName b
  obtain ⟨f,l,r⟩ := horn₂₀.isPushout.exists_desc i j (by
    rw [stdSimplex.δ_one_eq_const,const_comp,const_comp]
    exact congrArg (fun v => SSet.const (X := Δ[0]) v) e)
  exact ⟨f,congrArg Named l,congrArg Named r⟩

lemma arrowTo [C.Quasicategory] {p : C ⟶ D} [D.Quasicategory] [InnerFibration p]
    (a b : Vertex C) (l : Border.Local p a b) (e : p.app _ a = p.app _ b) :
    ∃ w : Vertex (Arr C), (src C).app _ w = a ∧ (tgt C).app _ w = b ∧
      (act p).app _ w = frozen Δ[1] (p.app _ a) := by
  obtain ⟨w,s,t,k,_⟩ := relArrowSub p (SSet.const (X := pt) a) (SSet.const b)
    (by rw [const_comp,const_comp,e]) (by intros; rw [constVertex,constVertex]; exact l)
    ⊥ (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  rw [const_comp] at k
  refine ⟨w.app _ PUnit.unit,?_,?_,?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app s (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex] at h; exact h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app t (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex] at h; exact h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app k (Opposite.op ⦋0⦌)) PUnit.unit
    rw [stillVertex,constVertex] at h; exact h

lemma postTarget (q : A ⟶ B) (w : Vertex (Arr A)) (a : Vertex A) (z : Vertex B)
    (s : (tgt A).app _ w = a) (t : q.app _ a = z) :
    (tgt B).app _ ((act q).app _ w) = z := by
  have h : act q ≫ tgt B = tgt A ≫ q := by
    simpa only [Category.id_comp] using ev (𝟙 (Arr A)) q 1
  change (act q ≫ tgt B).app _ w = z
  rw [h]
  change q.app _ ((tgt A).app _ w) = z
  rw [s,t]

open private tipLocal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
set_option maxHeartbeats 1600000 in
lemma free [C.Quasicategory] (F : C ⟶ Under t) (adj : Adj F (forget t))
    (x z : Vertex (Under t)) (hz : Initial z) :
    ∃ (s : S ⟶ Under t) (c : Vertex (cocones s)),
      Named (j₁ ≫ s) = (act F).app _ x.val.2 ∧
      (tgt _).app _ (Named (j₂ ≫ s)) = z ∧ IsColimit s c ∧ apex s c = x := by
  have : (Under t).Quasicategory := pathsQuasi _ _
  have : InnerFibration (P t) := Frame.inner 0 _
  obtain ⟨s,_,sp,sq,_,_,loc,_⟩ := sectionsOfAdj adj
  change s ≫ P t = 𝟙 C at sp
  change s ≫ Q t = F at sq
  obtain ⟨g,gp,gq,gl⟩ := Frame.make 0 (forget t) (forget t) (𝟙 _) (still (forget t))
    (stillEnd _ 0) (by rw [Category.id_comp]; exact stillEnd _ 1)
  change g ≫ P t = forget t at gp
  change g ≫ Q t = 𝟙 _ at gq
  change g ≫ L t = _ at gl
  have tl (a : Vertex (E t)) (y : Vertex (Under t)) :
      Border.Local (Q t) a (g.app _ y) := by
    apply tipLocal
    have idy : (Q t).app _ (g.app _ y) = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app gq _) y
    change (L t).app _ (g.app _ y) = frozen Δ[1] ((forget t).app _ ((Q t).app _ (g.app _ y)))
    rw [idy,← stillVertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app gl _) y
  let a : Vertex (E t) := ⟨((t,z),z.val.2),by
    change (t,(forget t).app _ z) = _
    have h := z.property
    change ((SSet.const (X := C) t).app _ z.val.1,z.val.1) = _ at h
    rw [constVertex] at h
    exact h⟩
  have py : (P t).app _ (s.app _ t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sp _) t
  obtain ⟨w,ws,wt,wp⟩ := arrowTo (p := P t) (s.app _ t) a (loc _ _) py
  have xs : (src C).app _ x.val.2 = t :=
    (congrArg Prod.fst x.property.symm).trans (constVertex (A := C) t x.val.1)
  have u : (src _).app _ ((act s).app _ x.val.2) = s.app _ t := by
    have e : act s ≫ src _ = src _ ≫ s := by
      simpa only [Category.id_comp] using ev (𝟙 (Arr C)) s 0
    have u0 : (src _).app _ ((act s).app _ x.val.2) = s.app _ ((src C).app _ x.val.2) := by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) x.val.2
    rw [u0,xs]
  obtain ⟨f,fa,fb⟩ := pairSpan _ _ (u.trans ws.symm)
  have b : (act (P t)).app _ (Named (j₁ ≫ f)) = x.val.2 := by
    rw [fa]
    have h : act s ≫ act (P t) = 𝟙 _ := by
      rw [act,act,← CategoryTheory.Functor.map_comp,sp,CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) x.val.2
  have e : SSet.const (X := Under t) (Named (j₂ ≫ f)) ≫ act (P t) =
      still (sectionMap t ≫ src C) := by
    have ss : sectionMap t ≫ src C = SSet.const t := by
      simpa only [Category.id_comp] using (sectionEnds (𝟙 (Under t))).1
    rw [fb,const_comp,wp,py,ss]
    apply uncurry_injective
    rw [frozenEq,still,uncurry_curry,comp_const]
  obtain ⟨d,ds,dt,dp⟩ := zeroFamily z hz a rfl rfl rfl g gp gq gl
  have qa : (Q t).app _ a = z := rfl
  obtain ⟨c,hc,ax⟩ := assemble x f g gp gq (by
    intro j y
    obtain ⟨i,hi⟩ := realizeName x.val.2
    have h : j₁ ≫ f = i ≫ s := by
      have hn : Named (j₁ ≫ f) = Named (i ≫ s) := by
        rw [fa,← MotYonedaFree.namedPost,hi]
      have q := congrArg (fun v => SSet.const (X := pt) v) hn
      rw [constName,constName] at q
      have ei : toUnit pt = 𝟙 pt := SemiCartesianMonoidalCategory.toUnit_unique _ _
      rw [ei,Category.id_comp,Category.id_comp,Mot.name,Mot.name] at q
      exact (cancel_epi (ρ_ Δ[1]).hom).mp (curry_injective q)
    rw [h]; exact loc _ _) tl b e d (by rw [fb,wt,ds]) dt dp
    (by rw [fb,ws,py]) (by rw [fb,wt,qa]; exact hz)
  refine ⟨_,c,?_,?_,hc,ax⟩
  · rw [← Category.assoc,← MotYonedaFree.namedPost,fa]
    have h : act s ≫ act (Q t) = act F := by
      rw [act,act,← CategoryTheory.Functor.map_comp,sq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) x.val.2
  · rw [← Category.assoc,← MotYonedaFree.namedPost,fb]
    exact postTarget (Q t) w a z wt qa
end GeoVolumeTwo.Mot.Based.FreeCofiber

namespace GeoVolumeTwo.Mot.Based
theorem freeCofiber : Expected.freeCofiber.{u} := by
  intro H hH y _ F adj x z hi _
  exact FreeCofiber.free F adj x z hi
end GeoVolumeTwo.Mot.Based

