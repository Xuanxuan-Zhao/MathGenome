import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelationsTransfer
open Mot Mot.CellTests Mot.MappingUniversal Mot.MappingUniversal.Square
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotMappingExistence MotMappingCopowers SSet
variable {A B C D T U J : SSet.{u}}
abbrev EdgeName (a : C _⦋1⦌) := Named (SSet.yonedaEquiv.symm a)
lemma named_src (a : C _⦋1⦌) :
    (src C).app _ (Named (SSet.yonedaEquiv.symm a)) = C.δ 1 a := by
  change ((name (SSet.yonedaEquiv.symm a) ≫ evalAt C 1 0).app (Opposite.op ⦋0⦌) PUnit.unit) = _
  rw [← end_uncurry, name, uncurry_curry]
  change C.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 0 (Opposite.op ⦋0⦌))).op a = _
  have e : SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 0 (Opposite.op ⦋0⦌)) = SimplexCategory.δ (1 : Fin 2) := by
    ext x
    fin_cases x
    rfl
  rw [e]
  rfl

lemma named_tgt (a : C _⦋1⦌) :
    (tgt C).app _ (Named (SSet.yonedaEquiv.symm a)) = C.δ 0 a := by
  change ((name (SSet.yonedaEquiv.symm a) ≫ evalAt C 1 1).app (Opposite.op ⦋0⦌) PUnit.unit) = _
  rw [← end_uncurry, name, uncurry_curry]
  change C.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 1 (Opposite.op ⦋0⦌))).op a = _
  have e : SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 1 (Opposite.op ⦋0⦌)) = SimplexCategory.δ (0 : Fin 2) := by
    ext x
    fin_cases x
    rfl
  rw [e]
  rfl


lemma unitInner [C.Quasicategory] : InnerFibration (toUnit C) :=
  (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance

/-- Extend a family of arrows when all relevant endpoint fibers are contractible. -/
lemma vary [C.Quasicategory] (j : U ⟶ T) [Mono j] (f g : T ⟶ C)
    (h : ∀ x y : Vertex T, Contractible (mappingSpace (f.app _ x) (g.app _ y)))
    (a : U ⟶ Arr C) (s : a ≫ src C = j ≫ f) (t : a ≫ tgt C = j ≫ g) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ j ≫ z = a := by
  have := unitInner (C := C)
  have := unitKan.{u}
  have uniq {V : SSet.{u}} (a b : V ⟶ Arr (𝟙_ SSet)) : a = b :=
    uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have localMap (x y : Vertex T) : Border.Local (toUnit C) (f.app _ x) (g.app _ y) := by
    intro V S d b l r _ _ _
    let M := mappingSpace (f.app _ x) (g.app _ y)
    have tr : Kan.Trivial (toUnit M) := by
      apply (MotKan.boundary _).mp
      intro n
      constructor
      intro p q _
      obtain ⟨z,e⟩ := h x y n p
      exact ⟨⟨z,e,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
    have : HasLiftingProperty S.ι (toUnit M) := tr _ (MorphismProperty.monomorphisms.infer_property _)
    let sq : CommSq (restrictTo d l r) S.ι (toUnit M) (toUnit V) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨_,(MappingUniversal.mem sq.lift).1,(MappingUniversal.mem sq.lift).2,?_,uniq _ _⟩
    rw [← Category.assoc,sq.fac_left]
    rfl
  obtain ⟨z,l,r,_,e⟩ := Border.relArrow (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) localMap j a s t (uniq _ _)
  exact ⟨z,l,r,e⟩

abbrev Under (x : Vertex C) := paths (SSet.const x) (𝟙 C)

lemma underContract [C.Quasicategory] (a : C _⦋1⦌) (c d : Vertex (Under (C.δ 1 a)))
    (hc : foot c = C.δ 0 a) (hb : bar c = EdgeName a)
    (h : Orthogonal a (foot d)) : Contractible (mappingSpace c d) := by
  let y := C.δ 1 a
  let x := foot d
  have cmp : ∃ (e : mappingSpace (foot c) x ⟶ fiberAt (SSet.const y) (𝟙 C) x)
      (t : mappingSpace (foot c) x ⟶ Tri C),
      Mot.WeakEquivalence e ∧ t ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act (𝟙 C) ∧
      t ≫ edgeRestriction C 1 = e ≫ inc (SSet.const y) (𝟙 C) x := by
    unfold inc fiberAt act
    rw [hc,hb,constVertex,(ihom Δ[1]).map_id,Category.comp_id]
    obtain ⟨p,⟨t,l,r,k⟩,hp⟩ := h
    exact ⟨p,t,hp,l,r,k⟩
  apply contractOfTrivial 0 c d
  have : (Under y).Quasicategory := pathsQuasi _ _
  have : (fiberAt (SSet.const y) (𝟙 C) x).KanComplex := mappingKan _ _
  obtain ⟨e,t,he,l,r,k⟩ := cmp
  have hf : Fill 0 c x := by
    intro V W i _ v w s m n
    exact fillCol i (v ≫ incl 0 (foot c) x) y (𝟙 C) _ w
      (barPair 0 c x v).1 (barPair 0 c x v).2 s m n
  let b := t ≫ edgeRestriction C 1
  have bs : b ≫ atI 0 C = SSet.const y := by
    change (t ≫ edgeRestriction C 1) ≫ src C = _
    rw [(faceEnds t).1,l,(barEnds c _).1,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue t (deg 0 b) (degId 0 b 1 (.inr rfl)).symm
  obtain ⟨hr,hq⟩ := comparisonWeak 0 c x hf z
    (by erw [← left,v]; exact degConst 0 b _ y 2 bs (.inl ⟨rfl,rfl⟩))
    (by erw [← right,u,r]; rfl) (by erw [atI,← bottom,u,l]; rfl) e
    (by change z ≫ tgt _ = _; rw [← top,v,degId 0 b 0 (.inl rfl)]; exact k) he
  have : (paths (SSet.const c) (intoPaths (SSet.const y) (𝟙 C) x)).KanComplex := hr
  exact colTrivial (intoPaths (SSet.const y) (𝟙 C) x) c hq

set_option maxHeartbeats 600000 in
/-- Extend factorizations through a fixed edge over a varying local target. -/
lemma extendTriangle [C.Quasicategory] (a : C _⦋1⦌) (j : U ⟶ T) [Mono j]
    (b : T ⟶ Arr C) (bs : b ≫ src C = SSet.const (C.δ 1 a))
    (h : ∀ t : Vertex T, Orthogonal a ((b ≫ tgt C).app _ t))
    (v : U ⟶ Tri C) (l : v ≫ edgeRestriction C 2 = SSet.const (EdgeName a))
    (m : v ≫ edgeRestriction C 1 = j ≫ b) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = SSet.const (EdgeName a) ∧
      z ≫ edgeRestriction C 1 = b ∧ j ≫ z = v := by
  let x := C.δ 1 a
  let y := C.δ 0 a
  let P := Under x
  have : P.Quasicategory := pathsQuasi _ _
  let c : Vertex P := ⟨(y,EdgeName a),by
    apply Prod.ext
    · change (SSet.const (X := C) x).app _ y = _; rw [constVertex]; exact (named_src a).symm
    · exact (named_tgt a).symm⟩
  let g : T ⟶ P := pack (b ≫ tgt C) b (by rw [bs,comp_const]) (Category.comp_id _).symm
  let d := v ≫ edgeRestriction C 0
  let e := v ≫ edgeRestriction C 1
  obtain ⟨w,w₀,w₁⟩ := Square.glue v (deg 0 e) (degId 0 e 1 (.inr rfl)).symm
  obtain ⟨q,q₁,q₂⟩ := bundle (f := SSet.const x) (g := 𝟙 C) d w
    (by rw [← left,w₁]; exact degConst 0 e d x 2
          (by change (v ≫ edgeRestriction C 1) ≫ src C = _
              rw [m,Category.assoc,bs,comp_const]) (.inl ⟨rfl,rfl⟩))
    (by rw [← right,w₀,act,(ihom Δ[1]).map_id,Category.comp_id])
  have s : q ≫ src P = j ≫ SSet.const c := by
    rw [comp_const]
    apply over_ext
    · erw [src,← ev,q₁,const_comp]
      change (v ≫ edgeRestriction C 0) ≫ src C = SSet.const y
      rw [← (faceEnds v).2.2,l,const_comp,named_tgt]
    · erw [src,← ev,q₂,const_comp]
      exact (bottom w).symm.trans (by rw [w₀,l]; rfl)
  have t : q ≫ tgt P = j ≫ g := by
    apply over_ext
    · erw [tgt,← ev,q₁]
      change (v ≫ edgeRestriction C 0) ≫ tgt C = j ≫ b ≫ tgt C
      rw [← (faceEnds v).2.1,m,Category.assoc]
    · erw [tgt,← ev,q₂]
      exact (top w).symm.trans (by rw [w₁,degId 0 e 0 (.inl rfl)]; exact m)
  obtain ⟨Q,S,R,E⟩ := vary j (SSet.const c) g
    (by intro t u; rw [constVertex]; exact underContract a c (g.app _ u) rfl rfl (h u)) q s t
  let W := Q ≫ act (leg (SSet.const x) (𝟙 C))
  have jw : j ≫ W = w := by unfold W; rw [← Category.assoc,E,q₂]
  have B₀ : tri W 0 ≫ edgeRestriction C 2 = SSet.const (EdgeName a) := by
    rw [bottom]; unfold W; erw [src,ev,S,const_comp]; rfl
  have B₁ : tri W 1 ≫ edgeRestriction C 0 = b := by
    rw [top]; unfold W; erw [tgt,ev,R]; rfl
  have L : tri W 1 ≫ edgeRestriction C 2 =
      deg 0 (tri W 0 ≫ edgeRestriction C 2) ≫ edgeRestriction C 2 := by
    rw [left,B₀]
    exact (arrSides Q).1.trans (degConst 0 (SSet.const (EdgeName a)) (Q ≫ act (base (SSet.const x) (𝟙 C))) x 2
      (by change _ ≫ src C = _; rw [const_comp,named_src]) (.inl ⟨rfl,rfl⟩)).symm
  obtain ⟨z,z₂,_,z₁,jz⟩ := rectify j 0 (tri W 0) (tri W 1) v (seam W) L
    (by rw [← triPre,jw,w₀]) (by rw [← triPre,jw,w₁])
  exact ⟨z,z₂.trans B₀,z₁.trans B₁,jz⟩

/- Testing maps out of a total space avoids requiring that space to be Kan. -/
namespace Testing
open MotKan Limits

def Classes (A B : SSet.{u}) := Quot (@Step A B)
def pull (f : A ⟶ B) (Z : SSet.{u}) : Classes B Z → Classes A Z :=
  Quot.map (f ≫ ·) (by
    rintro _ _ ⟨H,rfl,rfl⟩
    exact ⟨(f ▷ _) ≫ H,by rw [ι₀_comp_assoc],by rw [ι₁_comp_assoc]⟩)

def Tests (f : A ⟶ B) := ∀ Z : SSet.{u}, Z.KanComplex → Function.Bijective (pull f Z)

lemma pullComp (f : A ⟶ B) (g : B ⟶ C) (Z : SSet.{u}) :
    pull (f ≫ g) Z = pull f Z ∘ pull g Z := by
  funext x
  induction x using Quot.inductionOn with
  | _ a => exact congrArg (Quot.mk _) (Category.assoc f g a)

lemma pullRel {f g : A ⟶ B} (h : Rel f g) (Z : SSet.{u}) : pull f Z = pull g Z := by
  funext x
  induction x using Quot.inductionOn with
  | _ a => exact Quot.eqvGen_sound (post h a)

lemma testsInv (f : A ⟶ B) (g : B ⟶ A) (l : Rel (f ≫ g) (𝟙 A))
    (r : Rel (g ≫ f) (𝟙 B)) : Tests f := by
  intro Z _
  have idp (X : SSet.{u}) : pull (𝟙 X) Z = id := by
    funext x
    induction x using Quot.inductionOn with
    | _ a => exact congrArg (Quot.mk _) (Category.id_comp a)
  have a := pullRel l Z
  have b := pullRel r Z
  rw [pullComp,idp] at a b
  exact ⟨Function.LeftInverse.injective (g := pull g Z) (congrFun b),
    Function.RightInverse.surjective (g := pull g Z) (congrFun a)⟩

lemma anodyne (f : A ⟶ B) (h : anodyneExtensions f) : Tests f := by
  intro Z hZ
  have aux {x y : A ⟶ Z} (l : Rel x y) : ∀ (a b : B ⟶ Z), f ≫ a = x → f ≫ b = y → Rel a b := by
    induction l with
    | rel x y l =>
      rintro a b rfl rfl
      obtain ⟨H,h₀,h₁⟩ := l
      let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) f ∂Δ[1].ι
      have w : (f ▷ (∂Δ[1] : SSet)) ≫ both a b = A ◁ ∂Δ[1].ι ≫ H :=
        both_ext h₀.symm h₁.symm
      obtain ⟨K,k⟩ := extendKan t.ι (anodyneExtensions_pushoutObjObjι' t h)
        (t.isPushout.desc _ _ w)
      have e : (B ◁ ∂Δ[1].ι) ≫ K = both a b := by
        change (curriedTensor SSet |>.obj B).map _ ≫ _ = _
        rw [← t.inl_ι,Category.assoc,k]
        exact t.isPushout.inl_desc _ _ _
      exact .rel _ _ ⟨K,congrArg (ins B 0 ≫ ·) e,congrArg (ins B 1 ≫ ·) e⟩
    | refl x =>
      intro a b e k
      let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) f ∂Δ[1].ι
      have : HasLiftingProperty t.ι (terminal.from Z) :=
        anodyneExtensions_pushoutObjObjι' t h _ ((HomotopicalAlgebra.fibration_iff _).mp hZ)
      obtain ⟨K,p,q,_⟩ := relativePath f (terminal.from Z) t a b x (terminal.from _)
        e k (by simp) (by simp) (by simp)
      exact .rel _ _ ⟨K,p,q⟩
    | symm _ _ _ i => exact fun a b e k => .symm _ _ (i b a k e)
    | trans _ y _ _ _ i j =>
      obtain ⟨c,p⟩ := extendKan f h y
      exact fun a b e k => .trans _ _ _ (i a c e p) (j c b p k)
  constructor
  · rintro ⟨a⟩ ⟨b⟩ l
    exact Quot.eqvGen_sound (aux (Quot.eqvGen_exact l) a b rfl rfl)
  · rintro ⟨x⟩
    obtain ⟨a,k⟩ := extendKan f h x
    exact ⟨Quot.mk _ a,congrArg (Quot.mk _) k⟩

lemma comp {f : A ⟶ B} {g : B ⟶ C} (a : Tests f) (b : Tests g) : Tests (f ≫ g) := by
  intro Z h
  rw [pullComp]
  exact (a Z h).comp (b Z h)

lemma cancel {f : A ⟶ B} {g : B ⟶ C} (a : Tests f) : Tests (f ≫ g) ↔ Tests g := by
  unfold Tests
  refine forall_congr' fun Z => forall_congr' fun h => ?_
  rw [pullComp]
  exact Function.Bijective.of_comp_iff' (a Z h) _

lemma cancelRight {f : A ⟶ B} {g : B ⟶ C} (b : Tests g) : Tests (f ≫ g) ↔ Tests f := by
  unfold Tests
  refine forall_congr' fun Z => forall_congr' fun h => ?_
  rw [pullComp]
  exact Function.Bijective.of_comp_iff _ (b Z h)

lemma criterion [B.KanComplex] (f : A ⟶ B) : Mot.WeakEquivalence f ↔ Tests f := by
  constructor
  · rintro ⟨⟨X,hX⟩,⟨Y,hY⟩,i,j,g,l,r,e,u,v⟩
    change X.KanComplex at hX
    change Y.KanComplex at hY
    change X ⟶ Y at g
    obtain ⟨q,m,n⟩ := inverse g ((weakIso _).mpr ⟨u,v⟩)
    apply (cancelRight (anodyne j r)).mp
    rw [← e]
    exact comp (anodyne i l) (testsInv g q (.symm _ _ (.rel _ _ n)) (.symm _ _ (.rel _ _ m)))
  intro h
  obtain ⟨R,i,w⟩ := replacement.{u}
  have hi := (w A).1
  have hk := (w A).2.1
  obtain ⟨g,e⟩ := extendKan (i.app A) hi f
  have t : Tests g := (cancel (anodyne _ hi)).mp (e.symm ▸ h)
  obtain ⟨⟨q⟩,k⟩ := (t _ hk).2 (Quot.mk _ (𝟙 (R.obj A)))
  have l : Rel (g ≫ q) (𝟙 _) := Quot.eqvGen_exact k
  have r : Rel (q ≫ g) (𝟙 _) := by
    apply Quot.eqvGen_exact
    apply (t _ (inferInstanceAs B.KanComplex)).1
    have u := post l g
    rw [Category.assoc,Category.id_comp] at u
    change Quot.mk Step (g ≫ q ≫ g) = Quot.mk Step (g ≫ 𝟙 B)
    rw [Category.comp_id]
    exact Quot.eqvGen_sound u
  have s := (weakIso _).mp (isoOfInverse g q l r)
  exact ⟨⟨_,hk⟩,⟨B,inferInstance⟩,i.app A,𝟙 _,g,hi,anodyneExtensions.of_isIso _,
    e.trans (Category.comp_id _).symm,s.1,s.2⟩
end Testing
section LegFacts
def rawEdge (a : Vertex (Arr C)) : C _⦋1⦌ :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) a))
lemma raw_src (a : Vertex (Arr C)) : C.δ 1 (rawEdge a) = (src C).app _ a := by
  have e : Named (SSet.yonedaEquiv.symm (rawEdge a)) = a := by
    rw [rawEdge,Equiv.symm_apply_apply,Named,name,← Category.assoc,
      Iso.hom_inv_id,Category.id_comp,curry_uncurry]
    simp
  rw [← named_src,e]

lemma raw_tgt (a : Vertex (Arr C)) : C.δ 0 (rawEdge a) = (tgt C).app _ a := by
  have e : Named (SSet.yonedaEquiv.symm (rawEdge a)) = a := by
    rw [rawEdge,Equiv.symm_apply_apply,Named,name,← Category.assoc,
      Iso.hom_inv_id,Category.id_comp,curry_uncurry]
    simp
  rw [← named_tgt,e]
abbrev obj (T : SSet.{u}) (x : Vertex C) := (diagonal T C).app _ x
lemma flip_zero (a : T ⟶ C) :
    Pointwise.flip T C 0 (Named a) = a ≫ diagonal Δ[0] C := by
  rw [flip_def,yonedaEquiv_symm_zero,constName,name,uncurry_natural_left,
    uncurry_curry,diagonal,← curry_natural_left]
  rfl

lemma atEnd_iff (a : T ⟶ Arr C) (i : Fin 2) (x : Vertex C) :
    (Mapping T C).δ i ((Pointwise.flip T C 1).symm a) = obj T x ↔
      a ≫ evalAt C 1 i.rev = SSet.const x := by
  have := diagZeroMono C
  rw [← (Pointwise.flip T C 0).injective.eq_iff,flip_ends,obj,diagonalNamed,flip_zero,
    ← Category.assoc,cancel_mono]

variable (T) (f : J ⟶ C) (c : Vertex (cocones f))

lemma leg_src : SSet.const (X := T) c.val.2 ≫ src _ = SSet.const (Named f) := by
  have k := (barEnds c T).1
  change _ = SSet.const (X := T) (apex f c) ≫ fixedDiagram f at k
  exact k.trans (congrArg (SSet.const (X := T) (apex f c) ≫ ·) (constName C f).symm)

lemma leg_tgt : SSet.const (X := T) c.val.2 ≫ tgt _ =
    SSet.const ((diagonal J C).app _ (apex f c)) := by
  have k := (barEnds c T).2
  rw [const_comp (g := diagonal J C)] at k
  exact k
lemma legs_ends :
    legs f c ≫ src C = f ∧ legs f c ≫ tgt C = SSet.const (apex f c) := by
  have eq : (Pointwise.flip J C 1).symm (legs f c) = rawEdge c.val.2 := by
    rw [Equiv.symm_apply_eq,flip_def,rawEdge,Equiv.symm_apply_apply]
    rfl
  have s := flip_ends (legs f c) 1
  have h : (src _).app _ c.val.2 = Named f := by
    simpa using ConcreteCategory.congr_hom (NatTrans.congr_app (leg_src pt f c) (Opposite.op ⦋0⦌)) PUnit.unit
  rw [eq,raw_src,h,flip_zero,← Category.assoc] at s
  have := diagZeroMono C
  refine ⟨(cancel_mono (diagonal Δ[0] C)).mp s.symm, ?_⟩
  apply (atEnd_iff (legs f c) 0 _).mp
  rw [eq,raw_tgt]
  simpa using ConcreteCategory.congr_hom
    (NatTrans.congr_app (leg_tgt pt f c) (Opposite.op ⦋0⦌)) PUnit.unit
end LegFacts

open Testing
abbrev Incoming (x : Vertex C) (f : J ⟶ C) := paths (SSet.const x) f
abbrev stage (x : Vertex C) (f : J ⟶ C) := base (SSet.const x) f
abbrev incoming (x : Vertex C) (f : J ⟶ C) := leg (SSet.const x) f

lemma incomingEnds (x : Vertex C) (f : J ⟶ C) :
    incoming x f ≫ src C = SSet.const x ∧ incoming x f ≫ tgt C = stage x f ≫ f := by
  have h := endsOf (𝟙 (Incoming x f))
  rw [Category.id_comp,Category.id_comp,comp_const] at h
  exact h

lemma ofIncoming (x : Vertex C) (f : J ⟶ C) (p : T ⟶ J) (b : T ⟶ Arr C)
    (s : b ≫ src C = SSet.const x) (t : b ≫ tgt C = p ≫ f) :
    ∃ q : T ⟶ Incoming x f, q ≫ stage x f = p ∧ q ≫ incoming x f = b :=
  ⟨pack p b (by rw [comp_const]; exact s) t,rfl,rfl⟩

lemma incomingHomotopy {x : Vertex C} {f : J ⟶ C} {q r : T ⟶ Incoming x f}
    (h : q ≫ stage x f = r ≫ stage x f)
    (b : T ⊗ Δ[1] ⟶ Arr C) (s : b ≫ src C = SSet.const x)
    (t : b ≫ tgt C = fst _ _ ≫ q ≫ stage x f ≫ f)
    (l : ι₀ ≫ b = q ≫ incoming x f) (k : ι₁ ≫ b = r ≫ incoming x f) : Rel q r := by
  obtain ⟨z,u,v⟩ := ofIncoming x f (fst _ _ ≫ q ≫ stage x f) b s (by rw [t,Category.assoc,Category.assoc])
  refine .rel _ _ ⟨z,over_ext ?_ ?_,over_ext ?_ ?_⟩
  · erw [Category.assoc,u]; rfl
  · erw [Category.assoc,v,l]; rfl
  · erw [Category.assoc,u,← h]; rfl
  · erw [Category.assoc,v,k]; rfl

/-- Precomposition is a homotopy equivalence on the space of incoming arrows over J. -/
lemma precompose [C.Quasicategory] (a : C _⦋1⦌) (f : J ⟶ C)
    (h : ∀ j : Vertex J, Orthogonal a (f.app _ j)) :
    ∃ (q : Incoming (C.δ 0 a) f ⟶ Incoming (C.δ 1 a) f)
      (u : Incoming (C.δ 0 a) f ⟶ Tri C), Tests q ∧
      q ≫ stage _ f = stage _ f ∧ u ≫ edgeRestriction C 2 = SSet.const (EdgeName a) ∧
      u ≫ edgeRestriction C 0 = incoming _ f ∧ u ≫ edgeRestriction C 1 = q ≫ incoming _ f := by
  let x := C.δ 1 a
  let y := C.δ 0 a
  let X := Incoming x f
  let Y := Incoming y f
  obtain ⟨u,l,r⟩ := Comparison.compose (SSet.const (EdgeName a)) (incoming y f)
    (by rw [const_comp,named_tgt,(incomingEnds y f).1])
  obtain ⟨q,q₁,q₂⟩ := ofIncoming x f (stage y f) (u ≫ edgeRestriction C 1)
    (by rw [(faceEnds u).1,l,const_comp,named_src])
    (by rw [(faceEnds u).2.1,r,(incomingEnds y f).2])
  let i := Limits.initial.to X
  have H (t : Vertex X) : Orthogonal a ((incoming x f ≫ tgt C).app _ t) := by
    rw [(incomingEnds x f).2]; exact h _
  obtain ⟨v,m,n,_⟩ := extendTriangle a i (incoming x f) (incomingEnds x f).1 H
    (Limits.initial.to _) (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  obtain ⟨p,p₁,p₂⟩ := ofIncoming y f (stage x f) (v ≫ edgeRestriction C 0)
    (by rw [← (faceEnds v).2.2,m,const_comp,named_tgt])
    (by rw [← (faceEnds v).2.1,n,(incomingEnds x f).2])
  refine ⟨q,u,testsInv q p ?_ ?_,q₁,l,r,q₂.symm⟩
  · have := rimMono Y
    obtain ⟨w,w₂,w₁,jw⟩ := extendTriangle a (Y ◁ ∂Δ[1].ι)
      (fst _ _ ≫ q ≫ incoming x f)
      (by rw [Category.assoc,Category.assoc,(incomingEnds x f).1,comp_const,comp_const])
      (by intro t; rw [Category.assoc,Category.assoc]; exact H _)
      (MotKan.both (q ≫ v) u)
      (MotKan.both_ext (by change (q ≫ v) ≫ edgeRestriction C 2 = SSet.const _;
                            rw [Category.assoc,m,comp_const]) l)
      (MotKan.both_ext (by change (q ≫ v) ≫ edgeRestriction C 1 = q ≫ incoming x f;
                            rw [Category.assoc,n]) q₂.symm)
    have a₀ : ι₀ ≫ w = q ≫ v := congrArg (MotKan.ins Y 0 ≫ ·) jw
    have a₁ : ι₁ ≫ w = u := congrArg (MotKan.ins Y 1 ≫ ·) jw
    exact incomingHomotopy (q := q ≫ p) (r := 𝟙 Y)
      (by rw [Category.assoc,p₁,q₁,Category.id_comp]) (w ≫ edgeRestriction C 0)
      (by rw [← (faceEnds w).2.2,w₂,const_comp,named_tgt])
      (by rw [← (faceEnds w).2.1,w₁,Category.assoc,Category.assoc,(incomingEnds x f).2,
            Category.assoc,← Category.assoc p,p₁])
      (by rw [← Category.assoc,a₀,Category.assoc,Category.assoc,p₂])
      (by rw [← Category.assoc,a₁,r,Category.id_comp])
  · have := rimMono X
    obtain ⟨w,w₂,w₀,jw⟩ := liftSpine (X ◁ ∂Δ[1].ι) (SSet.const (EdgeName a))
      (fst _ _ ≫ p ≫ incoming y f) (MotKan.both (p ≫ u) v)
      (by rw [const_comp,named_tgt,Category.assoc,Category.assoc,(incomingEnds y f).1,
        comp_const,comp_const])
      (MotKan.both_ext (by change (p ≫ u) ≫ edgeRestriction C 2 = SSet.const _;
                            rw [Category.assoc,l,comp_const]) m)
      (MotKan.both_ext (by change (p ≫ u) ≫ edgeRestriction C 0 = p ≫ incoming y f;
                            rw [Category.assoc,r]) p₂.symm)
    have a₀ : ι₀ ≫ w = p ≫ u := congrArg (MotKan.ins X 0 ≫ ·) jw
    have a₁ : ι₁ ≫ w = v := congrArg (MotKan.ins X 1 ≫ ·) jw
    exact incomingHomotopy (q := p ≫ q) (r := 𝟙 X)
      (by rw [Category.assoc,q₁,p₁,Category.id_comp]) (w ≫ edgeRestriction C 1)
      (by rw [(faceEnds w).1,w₂,const_comp,named_src])
      (by rw [(faceEnds w).2.1,w₀,Category.assoc,Category.assoc,(incomingEnds y f).2,
            Category.assoc,← Category.assoc q,q₁])
      (by rw [← Category.assoc,a₀,Category.assoc,Category.assoc,q₂])
      (by rw [← Category.assoc,a₁,n,Category.id_comp])

lemma firstVertex (v : T ⟶ Tri C) :
    (v ≫ edgeRestriction C 2) ≫ src C = v ≫ evalAt C 2 0 := by
  rw [← end_uncurry,edgeRestriction,uncurry_pre_app,← Category.assoc]
  have eq : MappingCore.atEnd 0 T ≫ (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ▷ T) =
      (λ_ T).inv ≫ (atVertex 2 0 ▷ T) := by
    ext n z
    · apply stdSimplex.ext; intro k; rfl
    · rfl
  have h := uncurry_natural_left v (𝟙 (Mapping Δ[2] C))
  rw [Category.comp_id] at h
  rw [eq,h,← Category.assoc]
  rfl

section Total
variable (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f))
abbrev idx : triangles x f c ⟶ J := first (lift (SSet.const x) (legs f c))
    (lift (evalAt C 2 0) (edgeRestriction C 0))
abbrev cell : triangles x f c ⟶ Tri C := second (lift (SSet.const x) (legs f c))
    (lift (evalAt C 2 0) (edgeRestriction C 0))

lemma cellEnds :
    cell x f c ≫ evalAt C 2 0 = SSet.const x ∧
    cell x f c ≫ edgeRestriction C 0 = idx x f c ≫ legs f c := by
  have h : idx x f c ≫ lift (SSet.const x) (legs f c) =
      cell x f c ≫ lift (evalAt C 2 0) (edgeRestriction C 0) := by
    apply NatTrans.ext; funext n; ext z; exact z.property
  constructor
  · exact Eq.trans (congrArg (· ≫ fst _ _) h.symm) (comp_const (idx x f c) x)
  · exact congrArg (· ≫ snd _ _) h.symm

lemma makeCell (p : T ⟶ J) (t : T ⟶ Tri C)
    (s : (t ≫ edgeRestriction C 2) ≫ src C = SSet.const x)
    (r : t ≫ edgeRestriction C 0 = p ≫ legs f c) :
    ∃ a : T ⟶ triangles x f c, a ≫ idx x f c = p ∧ a ≫ cell x f c = t := by
  rw [firstVertex] at s
  refine ⟨pairOver p t ?_,rfl,rfl⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact (comp_const p x).trans s.symm
  · exact r.symm

lemma compareExists :
    ∃ d : triangles x f c ⟶ mappingSpace x (apex f c),
      d ≫ forgetEndpoints _ _ = compositeEdge x f c := by
  have e := cellEnds x f c
  refine ⟨restrictTo (cell x f c ≫ edgeRestriction C 1) ?_ ?_,rfl⟩
  · erw [(faceEnds (cell x f c)).1,firstVertex,e.1]
  · erw [(faceEnds (cell x f c)).2.1,e.2,Category.assoc,(legs_ends f c).2,comp_const]

def Evaluation (p : Incoming x f ⟶ mappingSpace x (apex f c)) :=
  ∃ t : Incoming x f ⟶ Tri C, t ≫ edgeRestriction C 2 = incoming x f ∧
    t ≫ edgeRestriction C 0 = stage x f ≫ legs f c ∧
    t ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _

lemma evaluationExists [C.Quasicategory] : ∃ p, Evaluation x f c p := by
  obtain ⟨t,l,r⟩ := Comparison.compose (incoming x f) (stage x f ≫ legs f c)
    (by rw [Category.assoc,(legs_ends f c).1,(incomingEnds x f).2])
  refine ⟨restrictTo (t ≫ edgeRestriction C 1) ?_ ?_,t,l,r,rfl⟩
  · rw [(faceEnds t).1,l,(incomingEnds x f).1]
  · rw [(faceEnds t).2.1,r,Category.assoc,(legs_ends f c).2,comp_const]

/-- Forgetting a triangle filler is inverse up to homotopy to any coherent choice. -/
lemma evalCriterion [C.Quasicategory] {p} (h : Evaluation x f c p) :
    PreservesAt x f c ↔ Tests p := by
  obtain ⟨t,l,r,m⟩ := h
  obtain ⟨s,s₁,s₂⟩ := makeCell x f c (stage x f) t (by rw [l,(incomingEnds x f).1]) r
  have e := cellEnds x f c
  obtain ⟨q,q₁,q₂⟩ := ofIncoming x f (idx x f c) (cell x f c ≫ edgeRestriction C 2)
    (by rw [firstVertex,e.1])
    (by rw [(faceEnds (cell x f c)).2.2,e.2,Category.assoc,(legs_ends f c).1])
  have sq : s ≫ q = 𝟙 _ := by
    apply over_ext
    · erw [Category.assoc,q₁,s₁,Category.id_comp]
    · erw [Category.assoc,q₂,← Category.assoc,s₂,l,Category.id_comp]
  have ts : Tests s := by
    apply testsInv s q (by rw [sq]; exact .refl _)
    let Z := triangles x f c
    have := rimMono Z
    have b : (q ≫ s) ≫ cell x f c ≫ edgeRestriction C 2 = cell x f c ≫ edgeRestriction C 2 := by
      rw [Category.assoc,← Category.assoc s,s₂,l,q₂]
    have d : (q ≫ s) ≫ cell x f c ≫ edgeRestriction C 0 = idx x f c ≫ legs f c := by
      rw [Category.assoc,← Category.assoc s,s₂,r,← Category.assoc,q₁]
    obtain ⟨w,w₂,w₀,j⟩ := liftSpine (Z ◁ ∂Δ[1].ι)
      (fst _ _ ≫ cell x f c ≫ edgeRestriction C 2) (fst _ _ ≫ idx x f c ≫ legs f c)
      (MotKan.both ((q ≫ s) ≫ cell x f c) (cell x f c))
      (by rw [Category.assoc (fst ..),Category.assoc (fst ..) (idx x f c ≫ legs f c),(faceEnds (cell x f c)).2.2,e.2])
      (MotKan.both_ext ((Category.assoc _ _ _).trans b) rfl)
      (MotKan.both_ext ((Category.assoc _ _ _).trans d) e.2)
    obtain ⟨H,u,v⟩ := makeCell x f c (fst _ _ ≫ idx x f c) w
      (by rw [w₂,Category.assoc,firstVertex,e.1,comp_const]) (by rw [w₀,Category.assoc])
    have a₀ : ι₀ ≫ w = (q ≫ s) ≫ cell x f c := congrArg (MotKan.ins Z 0 ≫ ·) j
    have a₁ : ι₁ ≫ w = cell x f c := congrArg (MotKan.ins Z 1 ≫ ·) j
    refine .rel _ _ ⟨H,over_ext ?_ ?_,over_ext ?_ ?_⟩
    · erw [Category.assoc,u,Category.assoc q,s₁,q₁]; rfl
    · erw [Category.assoc,v,a₀]; rfl
    · erw [Category.assoc,u,Category.id_comp]; rfl
    · erw [Category.assoc,v,a₁,Category.id_comp]
  have := mappingKan x (apex f c)
  have eq (d : triangles x f c ⟶ mappingSpace x (apex f c))
      (w : d ≫ forgetEndpoints _ _ = compositeEdge x f c) : Mot.WeakEquivalence d ↔ Tests p := by
    have sd : s ≫ d = p := mapExt (by
      rw [Category.assoc,w]
      change s ≫ cell x f c ≫ edgeRestriction C 1 = _
      rw [← Category.assoc,s₂,m])
    rw [criterion,← cancel ts,sd]
  constructor
  · rintro ⟨d,w,h⟩
    exact (eq d w).mp h
  · obtain ⟨d,w⟩ := compareExists x f c
    exact fun h => ⟨d,w,(eq d w).mpr h⟩
end Total

lemma tetra [C.Quasicategory] (a b d : T ⟶ Tri C)
    (h : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (l : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2) :
    ∃ t : T ⟶ Tri C, t ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 1 ∧
      t ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 0 ∧
      t ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 := by
  let M := Mapping T C
  have := unitInner (C := M)
  obtain ⟨z,z₀,z₂,z₃,_⟩ := lift31 (toUnit M) PUnit.unit
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm b) ((Pointwise.flip T C 2).symm d)
    (by rw [face_flip,face_flip,h]) (by rw [face_flip,face_flip,k])
    (by rw [face_flip,face_flip,l]) rfl rfl rfl
  refine ⟨Pointwise.flip T C 2 (M.δ 1 z),?_,?_,?_⟩ <;>
    apply (Pointwise.flip _ _ 1).symm.injective <;>
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]
  · rw [← z₃]; exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) z).symm
  · rw [← z₀]; exact δ_comp_δ_apply (i := 0) (j := 0) (by decide) z
  · rw [← z₂]; exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).symm

lemma sameSpine [C.Quasicategory] {x y : Vertex C} {a b : T ⟶ mappingSpace x y}
    (u v : T ⟶ Tri C) (s : u ≫ edgeRestriction C 2 = v ≫ edgeRestriction C 2)
    (t : u ≫ edgeRestriction C 0 = v ≫ edgeRestriction C 0)
    (l : u ≫ edgeRestriction C 1 = a ≫ forgetEndpoints _ _)
    (r : v ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _) : Rel a b := by
  refine compareTriangles u v l r t (fst _ _ ≫ u ≫ edgeRestriction C 2) rfl ?_ ?_ ?_
  · exact s
  · rw [Category.assoc,← (faceEnds u).1,l,(MappingUniversal.mem a).1,comp_const]
  · rw [Category.assoc,(faceEnds u).2.2,Category.assoc]

def Restriction (a : C _⦋1⦌) (z : Vertex C)
    (p : mappingSpace (C.δ 0 a) z ⟶ mappingSpace (C.δ 1 a) z) :=
  ∃ h : mappingSpace (C.δ 0 a) z ⟶ Tri C,
    h ≫ edgeRestriction C 2 = SSet.const (EdgeName a) ∧
    h ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _
lemma restriction_exists [C.Quasicategory] (a : C _⦋1⦌) (z : Vertex C) :
    ∃ p, Restriction a z p := by
  obtain ⟨t, h, k⟩ := Comparison.compose (SSet.const (Named (SSet.yonedaEquiv.symm a)))
    (forgetEndpoints (C.δ 0 a) z) (by
      rw [SSet.const_comp, named_tgt]
      exact (MappingUniversal.mem (𝟙 (mappingSpace (C.δ 0 a) z))).1.symm.trans
        (by rw [Category.id_comp]))
  have h₀ : (t ≫ edgeRestriction C 1) ≫ src C = SSet.const (C.δ 1 a) := by
    rw [(faceEnds t).1, h, SSet.const_comp, named_src]
  have h₁ : (t ≫ edgeRestriction C 1) ≫ tgt C = SSet.const z := by
    rw [(faceEnds t).2.1, k]
    simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (mappingSpace (C.δ 0 a) z))).2
  exact ⟨restrictTo _ h₀ h₁, t, h, k, rfl⟩

open SSet

lemma testsRel {p q : A ⟶ B} (h : Rel p q) : Tests p ↔ Tests q := by
  unfold Tests
  exact forall_congr' fun Z => by rw [pullRel h Z]

/-- The two compactness comparisons and the two precomposition maps commute up to homotopy. -/
lemma transfer [C.Quasicategory] (a : C _⦋1⦌) (f : J ⟶ C) (c : Vertex (cocones f))
    (h : ∀ j : Vertex J, Orthogonal a (f.app _ j)) (hx : PreservesAt (C.δ 1 a) f c)
    (p : mappingSpace (C.δ 0 a) (apex f c) ⟶ mappingSpace (C.δ 1 a) (apex f c))
    (hp : Restriction a (apex f c) p) :
    PreservesAt (C.δ 0 a) f c ↔ Mot.WeakEquivalence p := by
  obtain ⟨q,u,hq,st,l,r,m⟩ := precompose a f h
  obtain ⟨d,hd⟩ := evaluationExists (C.δ 1 a) f c
  obtain ⟨e,he⟩ := evaluationExists (C.δ 0 a) f c
  have td := (evalCriterion _ _ _ hd).mp hx
  have := mappingKan (C.δ 1 a) (apex f c)
  rw [evalCriterion _ _ _ he,criterion]
  obtain ⟨t,t₂,t₀,t₁⟩ := hd
  obtain ⟨v,v₂,v₀,v₁⟩ := he
  obtain ⟨w,w₂,w₀,w₁⟩ := hp
  obtain ⟨z,z₂,z₀,z₁⟩ := tetra v (e ≫ w) u (by rw [Category.assoc,w₀,v₁])
    (v₂.trans r.symm) (by rw [Category.assoc,w₂,comp_const,l])
  have rel : Rel (e ≫ p) (q ≫ d) := sameSpine z (q ≫ t)
    (by rw [z₂,m,Category.assoc,t₂])
    (by rw [z₀,v₀,Category.assoc,t₀,← Category.assoc,st])
    (by rw [z₁,Category.assoc,w₁,Category.assoc]) (by rw [Category.assoc,t₁,Category.assoc])
  have both := (testsRel rel).mpr (Testing.comp hq td)
  exact ⟨fun k => (Testing.cancel k).mp both,fun k => (Testing.cancelRight k).mp both⟩

theorem closed_conditional : CellTests.Expected.closed.{u,v} := by
  intro κ _ _ C _ a x y J s h f k c hc
  obtain ⟨p,hp⟩ := restriction_exists a (apex f c)
  exact ⟨p,hp,(transfer a f c k (x J s h f c hc) p hp).mp (y J s h f c hc)⟩

section Inclusion
variable {i : D ⟶ C}
def Full (i : D ⟶ C) :=
  ∀ (T : SSet.{u}) (f : T ⟶ C), (∀ t : Vertex T, ∃ z : Vertex D, i.app _ z = f.app _ t) →
    ∃! g : T ⟶ D, g ≫ i = f

lemma inclusion_mono (hi : Full i) : Mono i := by
  constructor
  intro T f g h
  obtain ⟨r,_,hr⟩ := hi T (f ≫ i) (fun t => ⟨f.app _ t,rfl⟩)
  exact (hr f rfl).trans (hr g h.symm).symm
lemma lift_family (hi : Full i) (v : A ⟶ Arr C) (p q : A ⟶ D)
    (s : v ≫ src C = p ≫ i) (t : v ≫ tgt C = q ≫ i) :
    ∃ w : A ⟶ Arr D, w ≫ act i = v ∧ w ≫ src D = p ∧ w ≫ tgt D = q := by
  have := inclusion_mono hi
  have hv : ∀ t : Vertex (Δ[1] ⊗ A), ∃ z : Vertex D, i.app _ z = ((uncurry v).app _ t) := by
    rintro ⟨u,a⟩
    obtain ⟨k,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective u
    change ∃ z : Vertex D, i.app _ z = ((MappingCore.atEnd k A ≫ uncurry v).app (Opposite.op ⦋0⦌) a)
    rw [end_uncurry]
    fin_cases k
    · change ∃ z : Vertex D, i.app _ z = ((v ≫ src C).app (Opposite.op ⦋0⦌) a)
      rw [s]
      exact ⟨_,rfl⟩
    · change ∃ z : Vertex D, i.app _ z = ((v ≫ tgt C).app (Opposite.op ⦋0⦌) a)
      rw [t]
      exact ⟨_,rfl⟩
  obtain ⟨u,e,_⟩ := hi _ (uncurry v) hv
  have eq : curry u ≫ act i = v := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,e]
  exact ⟨curry u,eq,(cancel_mono i).mp (by rw [src,← ev,eq,s]),
    (cancel_mono i).mp (by rw [tgt,← ev,eq,t])⟩

lemma fullIncoming (hi : Full i) (x : Vertex D) (f : J ⟶ D) (g : J ⟶ C) (e : f ≫ i = g) :
    ∃ p : Incoming x f ⟶ Incoming (i.app _ x) g, Tests p ∧
      p ≫ stage _ g = stage _ f ∧ p ≫ incoming _ g = incoming _ f ≫ act i := by
  have := inclusion_mono hi
  let y := i.app _ x
  obtain ⟨p,s,t⟩ := ofIncoming y g (stage x f) (incoming x f ≫ act i)
    (by rw [src,ev,(incomingEnds x f).1,const_comp])
    (by rw [tgt,ev,(incomingEnds x f).2,Category.assoc,e])
  obtain ⟨w,k,l,r⟩ := lift_family hi (incoming y g) (SSet.const x) (stage y g ≫ f)
    (by rw [(incomingEnds y g).1,const_comp])
    (by rw [(incomingEnds y g).2,Category.assoc,e])
  obtain ⟨q,u,v⟩ := ofIncoming x f (stage y g) w l r
  have qp : q ≫ p = 𝟙 _ := by
    apply over_ext
    · erw [Category.assoc,s,u,Category.id_comp]
    · erw [Category.assoc,t,← Category.assoc,v,k,Category.id_comp]
  have pq : p ≫ q = 𝟙 _ := by
    apply over_ext
    · erw [Category.assoc,u,s,Category.id_comp]
    · change (p ≫ q) ≫ incoming x f = 𝟙 _ ≫ incoming x f
      rw [Category.assoc,v,Category.id_comp]
      apply uncurry_injective
      apply (cancel_mono i).mp
      rw [← uncurry_natural_right,← uncurry_natural_right]
      change uncurry ((p ≫ w) ≫ act i) = uncurry (incoming x f ≫ act i)
      rw [Category.assoc,k,t]
  exact ⟨p,testsInv p q (by rw [pq]; exact .refl _) (by rw [qp]; exact .refl _),s,t⟩

lemma imageLegs (f : J ⟶ D) (c : Vertex (cocones f)) (d : Vertex (cocones (f ≫ i)))
    (h : Diagram.imageCocone i f c d) :
    legs (f ≫ i) d = legs f c ≫ act i := by
  apply uncurry_injective
  rw [legs,legs,uncurry_curry,act,uncurry_natural_right,uncurry_curry,h.2,
    ← const_comp,uncurry_natural_right,← Category.assoc ((ρ_ _).inv),
    uncurry_natural_right,Category.assoc]

lemma reflectPreserves [C.Quasicategory] [D.Quasicategory] (hi : Full i) (x : Vertex D)
    (f : J ⟶ D) (c : Vertex (cocones f)) (d : Vertex (cocones (f ≫ i)))
    (h : Diagram.imageCocone i f c d) (hp : PreservesAt (i.app _ x) (f ≫ i) d) :
    PreservesAt x f c := by
  obtain ⟨p,s,p₁,p₂⟩ := fullIncoming hi x f (f ≫ i) rfl
  obtain ⟨q,t,_,q₂⟩ := fullIncoming hi x (SSet.const (X := 𝟙_ SSet) (apex f c))
    (SSet.const (apex (f ≫ i) d)) (by rw [const_comp]; exact congrArg SSet.const h.1.symm)
  obtain ⟨a,ha⟩ := evaluationExists x f c
  obtain ⟨b,hb⟩ := evaluationExists (i.app _ x) (f ≫ i) d
  apply (evalCriterion _ _ _ ha).mpr
  have tb := (evalCriterion _ _ _ hb).mp hp
  obtain ⟨u,l,r,m⟩ := ha
  obtain ⟨v,L,R,M⟩ := hb
  have rel : Rel (p ≫ b) (a ≫ q) := by
    apply sameSpine (p ≫ v) (u ≫ (ihom Δ[2]).map i)
    · rw [Category.assoc,L,p₂,Category.assoc,edgeRestriction,← pre_comm_ihom_map,
        ← Category.assoc]
      unfold edgeRestriction at l
      rw [l]
    · rw [Category.assoc,R,← Category.assoc,p₁,imageLegs f c d h,Category.assoc u,
        edgeRestriction,← pre_comm_ihom_map,← Category.assoc u]
      unfold edgeRestriction at r
      rw [r,Category.assoc]
    · rw [Category.assoc,M,Category.assoc]
    · change q ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act i at q₂
      rw [Category.assoc,edgeRestriction,← pre_comm_ihom_map,← Category.assoc u]
      unfold edgeRestriction at m
      rw [m,Category.assoc]
      exact (Category.assoc a q _ |>.trans (congrArg (a ≫ ·) q₂)).symm
  exact (Testing.cancelRight t).mp ((testsRel rel).mp (Testing.comp s tb))
end Inclusion

theorem transport_conditional : CellTests.Expected.transport.{u,v} := by
  intro κ _ _ C D _ _ i _ hi pres x y a s t hx h
  subst x
  intro J sj hj f c hc
  obtain ⟨d,hd,hcol⟩ := pres J sj hj f c hc
  apply reflectPreserves hi y f c d hd
  have ha : Orthogonal a (apex (f ≫ i) d) := by
    rw [show apex (f ≫ i) d = i.app _ (apex f c) from hd.1]
    exact h _
  obtain ⟨p,hp,w⟩ := ha
  rw [← t]
  exact (transfer a _ d (fun j => h (f.app _ j)) (hx J sj hj _ d hcol) p hp).mpr w

end GeoVolumeTwo.MotRelationsTransfer

universe v8_closure_eb3e29dfe8f34309_u0 v8_closure_eb3e29dfe8f34309_u1
theorem _root_.«GeoVolumeTwo».«MotRelationsTransfer».«closed» : _root_.«GeoVolumeTwo».«Mot».«CellTests».«Expected».«closed».{v8_closure_eb3e29dfe8f34309_u0, v8_closure_eb3e29dfe8f34309_u1} :=
  @_root_.«GeoVolumeTwo».«MotRelationsTransfer».«closed_conditional».{v8_closure_eb3e29dfe8f34309_u0, v8_closure_eb3e29dfe8f34309_u1}
theorem _root_.«GeoVolumeTwo».«MotRelationsTransfer».«transport» : _root_.«GeoVolumeTwo».«Mot».«CellTests».«Expected».«transport».{v8_closure_eb3e29dfe8f34309_u0, v8_closure_eb3e29dfe8f34309_u1} :=
  @_root_.«GeoVolumeTwo».«MotRelationsTransfer».«transport_conditional».{v8_closure_eb3e29dfe8f34309_u0, v8_closure_eb3e29dfe8f34309_u1}
