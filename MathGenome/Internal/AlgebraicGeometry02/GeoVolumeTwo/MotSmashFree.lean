import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashFree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open Comparison MotMappingPointwise MotMappingPointwise.Border MotKan SSet
open Products Strict Mot.MappingCore
open private postIso preservesComp from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A C D T : SSet.{u+1}}
namespace Free

abbrev Double (x t : Vertex C) := paths (SSet.const x) (forget t)
abbrev Pair (x t : Vertex C) := paths (SSet.const (x,t)) (dup C)

lemma joinEnd (a b : T ⟶ Arr C) (i : Fin 2) :
    joinArr a b ≫ evalAt _ 1 i =
      CartesianMonoidalCategory.lift (a ≫ evalAt _ 1 i) (b ≫ evalAt _ 1 i) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [← ev,join_fst,lift_fst]
  · rw [← ev,join_snd,lift_snd]

def combine (x t : Vertex C) : Double x t ⟶ Pair x t :=
  pack (base (SSet.const x) (forget t) ≫ forget t)
    (joinArr (leg (SSet.const x) (forget t)) (base (SSet.const x) (forget t) ≫ sectionMap t))
    (by
      have h := (endsOf (𝟙 (Double x t))).1
      rw [Category.id_comp,Category.id_comp,comp_const] at h
      have k := (endsOf (base (SSet.const x) (forget t))).1
      rw [comp_const] at k
      rw [src,joinEnd,h,k,comp_const]
      rfl)
    (by
      have h := (endsOf (𝟙 (Double x t))).2
      rw [Category.id_comp,Category.id_comp] at h
      have k := (endsOf (base (SSet.const x) (forget t))).2
      rw [Category.comp_id] at k
      rw [tgt,joinEnd,h,k]
      rfl)

def split (x t : Vertex C) : Pair x t ⟶ Double x t :=
  pack (pack (base (SSet.const (x,t)) (dup C)) (leg (SSet.const (x,t)) (dup C) ≫ act (snd _ _))
    (by
      have h := (endsOf (𝟙 (Pair x t))).1
      rw [Category.id_comp,Category.id_comp,comp_const] at h
      rw [src,ev,h,SSet.const_comp,comp_const]; rfl)
    (by
      have h := (endsOf (𝟙 (Pair x t))).2
      rw [Category.id_comp,Category.id_comp] at h
      rw [tgt,ev,h,Category.comp_id]; rfl))
    (leg (SSet.const (x,t)) (dup C) ≫ act (fst _ _))
    (by
      have h := (endsOf (𝟙 (Pair x t))).1
      rw [Category.id_comp,Category.id_comp,comp_const] at h
      rw [comp_const]; exact (ev _ _ 0).trans ((congrArg (· ≫ fst C C) h).trans (SSet.const_comp _ _)) )
    (by
      have h := (endsOf (𝟙 (Pair x t))).2
      rw [Category.id_comp,Category.id_comp] at h
      exact (ev _ _ 1).trans (congrArg (· ≫ fst C C) h))

instance (x t : Vertex C) : IsIso (combine x t) := by
  refine ⟨split x t,over_ext (over_ext rfl ?_) ?_,over_ext rfl ?_⟩
  · exact join_snd (leg (SSet.const x) (forget t)) (base (SSet.const x) (forget t) ≫ sectionMap t)
  · exact join_fst (leg (SSet.const x) (forget t)) (base (SSet.const x) (forget t) ≫ sectionMap t)
  · let a := leg (SSet.const (x,t)) (dup C)
    change joinArr (a ≫ act (fst _ _)) (a ≫ act (snd _ _)) = a
    apply uncurry_injective
    rw [joinArr,uncurry_curry,act,act,uncurry_natural_right,uncurry_natural_right]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)


lemma initialImage (p : A ⟶ C) [IsIso p] (x : Vertex A) (h : Initial x) :
    Initial (p.app _ x) := by
  intro y n a
  have e : p.app _ ((inv p).app _ y) = y := by
    change (inv p ≫ p).app _ y = _
    rw [IsIso.inv_hom_id]; rfl
  let q : mappingSpace x ((inv p).app _ y) ⟶ mappingSpace (p.app _ x) y :=
    mapPaths (𝟙 _) p (by rw [comp_const,SSet.const_comp]) (by rw [comp_const,SSet.const_comp,e])
  have : IsIso q := postIso _ _ _
  obtain ⟨b,w⟩ := h _ n (a ≫ inv q)
  exact ⟨b ≫ q,by rw [← Category.assoc,w,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩

def encode (x t : Vertex C) : Pair x t ⟶ cocones (pairDiagram x t) :=
  mapPaths (𝟙 C) (pairing C)
    (by
      rw [fixedDiagram,name,pairDiagram,← Category.assoc (ρ_ _).hom,Iso.hom_inv_id,
        Category.id_comp,Category.id_comp,curry_uncurry,pairPre,comp_const,comp_const,
        pairing,pairPre,SSet.const_comp,SSet.const_comp]; rfl)
    (by
      rw [pairing,pairPre,dup,lift_fst,lift_snd,Category.id_comp]
      apply uncurry_injective
      rw [diagonal,pairEnds,uncurry_curry,uncurry_curry]
      apply (cancel_epi (β_ _ _).hom).mp
      exact MotKan.both_ext rfl rfl)

def coc (x t : Vertex C) := combine x t ≫ encode x t
instance (x t : Vertex C) : IsIso (coc x t) := by
  have : IsIso (encode x t) := postIso _ _ _
  unfold coc
  infer_instance

lemma initialIff (x t : Vertex C) (a : Vertex (Double x t)) :
    Initial a ↔ IsColimit _ ((coc x t).app _ a) := by
  refine ⟨initialImage _ _,fun h => ?_⟩
  have h' := initialImage (inv (coc x t)) _ h
  change Initial (((coc x t) ≫ inv (coc x t)).app _ a) at h'
  rw [IsIso.hom_inv_id] at h'
  exact h'

lemma existsDouble (t x : Vertex C) (h : HasSmallColimits.{u+1,u} C) :
    ∃ a : Vertex (Double x t), Initial a := by
  obtain ⟨c,hc⟩ := h bd (by infer_instance) (pairDiagram x t)
  exact ⟨_,initialImage (inv (coc x t)) c hc⟩

lemma pairingNat (p : C ⟶ D) :
    pairing C ≫ (ihom bd).map p = (p ⊗ₘ p) ≫ pairing D := by
  rw [pairing,pairPost,pairing,pairPre]
  rfl

lemma diagramNat (x t : Vertex C) (p : C ⟶ D) :
    pairDiagram x t ≫ p = pairDiagram (p.app _ x) (p.app _ t) := by
  rw [pairDiagram,Category.assoc,← uncurry_natural_right,pairPost,SSet.const_comp,
    SSet.const_comp]; rfl

lemma joinNat (a b : T ⟶ Arr C) (p : C ⟶ D) :
    joinArr a b ≫ act (p ⊗ₘ p) = joinArr (a ≫ act p) (b ≫ act p) := by
  apply uncurry_injective
  simp only [act,uncurry_natural_right,joinArr,uncurry_curry]
  rfl

lemma joinPre (a b : T ⟶ Arr C) (q : A ⟶ T) :
    q ≫ joinArr a b = joinArr (q ≫ a) (q ≫ b) := by
  apply uncurry_injective
  simp only [uncurry_natural_left,joinArr,uncurry_curry]
  rfl

lemma preserved (t x : Vertex C) (p : C ⟶ D)
    (L : Under t ⟶ Under (p.app _ t))
    (s : L ≫ sectionMap _ = sectionMap t ≫ act p)
    (w : L ≫ forget _ = forget t ≫ p)
    (hp : Relations.Preserves.{u+1,u} p)
    (a : Vertex (Double x t)) (ha : Initial a) :
    ∃ b : Vertex (Double (p.app _ x) (p.app _ t)),
      b.val.1 = L.app _ a.val.1 ∧ b.val.2 = (act p).app _ a.val.2 ∧ Initial b := by
  let q : Double x t ⟶ Double (p.app _ x) (p.app _ t) :=
    mapPaths L p (by rw [comp_const,SSet.const_comp]) w
  refine ⟨q.app _ a,rfl,rfl,(initialIff _ _ _).mpr ?_⟩
  have h := (imageCocone_iff _ _ _).mp
    (hp bd (by infer_instance) _ _ ((initialIff _ _ _).mp ha))
  have aux (f g : bd ⟶ D) (e : f = g) (u : Vertex (cocones f)) (v : Vertex (cocones g))
      (e₁ : u.val.1 = v.val.1) (e₂ : u.val.2 = v.val.2) (hu : IsColimit f u) : IsColimit g v := by
    subst g
    rwa [← show u = v from Subtype.ext (Prod.ext e₁ e₂)]
  refine aux _ _ (diagramNat x t p) _ _ ?_ ?_ h
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app w _) a.val.1).symm
  · let d := base (SSet.const x) (forget t)
    let e := leg (SSet.const x) (forget t)
    have eq :
        (joinArr e (d ≫ sectionMap t) ≫ act (pairing C)) ≫ act ((ihom bd).map p) =
        q ≫ joinArr (leg (SSet.const (p.app _ x)) (forget (p.app _ t)))
          (base (SSet.const (p.app _ x)) (forget (p.app _ t)) ≫ sectionMap _) ≫ act (pairing D) := by
      rw [actComp,pairingNat,← actComp,joinNat,← Category.assoc q,joinPre]
      change _ = joinArr (e ≫ act p) ((d ≫ L) ≫ sectionMap _) ≫ _
      rw [Category.assoc d,Category.assoc d L,s]
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app eq (Opposite.op ⦋0⦌)) a
    refine Eq.trans ?_ (he.trans ?_) <;> rfl

/-- A family of universal arrows over a specified functor. -/
def Units (p : T ⟶ C) (F : T ⟶ A) (g : A ⟶ C) (η : T ⟶ Arr C) : Prop :=
  η ≫ src _ = p ∧ η ≫ tgt _ = F ≫ g ∧
    ∀ x : Vertex T, ∃ c : Vertex (paths (SSet.const (p.app _ x)) g),
      c.val.1 = F.app _ x ∧ c.val.2 = η.app _ x ∧ Initial c

lemma construct [C.Quasicategory] (t : Vertex C) (h : HasSmallColimits.{u+1,u} C) :
    ∃ G : C ⟶ Under t, Adj G (forget t) := by
  have : (Under t).Quasicategory := pathsQuasi _ _
  have := Frame.inner 0 (forget t)
  choose v hv hu using fun x : Vertex C =>
    Frame.chooseVertex 0 (forget t) x (existsDouble t x h)
  obtain ⟨z,hz,k⟩ := sectionOfLocal Frame.proj (𝟙 C) v hv
    (fun x y => Frame.localOfUniversal _ _ (hu x))
  refine ⟨z ≫ Frame.tip,z ≫ Frame.line,(Frame.sides z).1.trans hz,(Frame.sides z).2,fun x => ?_⟩
  change ∃ c : Vertex (Double x t), c.val.1 = Frame.tip.app _ (z.app _ x) ∧
    c.val.2 = Frame.line.app _ (z.app _ x) ∧ Initial c
  rw [k]
  have aux (a : Vertex (Frame 0 (forget t))) (y : Vertex C)
      (e : Frame.proj.app _ a = y) (ha : Initial (Frame.pin a)) :
      ∃ c : Vertex (Double y t), c.val.1 = Frame.tip.app _ a ∧
        c.val.2 = Frame.line.app _ a ∧ Initial c := by
    subst y
    exact ⟨Frame.pin a,rfl,rfl,ha⟩
  exact aux _ _ (hv x) (hu x)

lemma natural [A.Quasicategory] (d : T ⟶ Arr A)
    (h : ∀ x : Vertex T, Good (readSimplex (SSet.const (d.app _ x)))) :
    NaturallyEquivalent (d ≫ src _) (d ≫ tgt _) := by
  have ends (i : Fin 2) :
      (Mapping T A).δ i ((Pointwise.flip T A 1).symm d) = Named (d ≫ evalAt _ 1 i.rev) := by
    apply (Pointwise.flip T A 0).injective
    rw [flip_ends,← Category.assoc d,flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  let e : Edge (Named (d ≫ src _)) (Named (d ≫ tgt _)) :=
    .mk _ (ends 1) (ends 0)
  have : IsIso (HomotopyCategory.homMk e) := by
    apply (good_iff e).mp
    apply detect
    intro x
    change Good ((evaluate A x).app _ ((Pointwise.flip T A 1).symm d))
    rw [eval_flip]
    exact h x
  exact ⟨asIso (HomotopyCategory.homMk e)⟩

lemma compare [A.Quasicategory] [C.Quasicategory] {p : T ⟶ C} {F G : T ⟶ A}
    {g : A ⟶ C} {η θ : T ⟶ Arr C} (hf : Units p F g η) (hg : Units p G g θ) :
    NaturallyEquivalent F G := by
  obtain ⟨a,ap,af,ae⟩ := Frame.make 0 g p F η hf.1 hf.2.1
  obtain ⟨b,bp,bg,be⟩ := Frame.make 0 g p G θ hg.1 hg.2.1
  have := Frame.inner 0 g
  have loc (x y : Vertex T) : Border.Local Frame.proj (a.app _ x) (b.app _ y) := by
    apply Frame.localOfUniversal
    obtain ⟨c,u,v,w⟩ := hf.2.2 x
    have aux (z : Vertex (Frame 0 g)) (r : Vertex C) (e : Frame.proj.app _ z = r)
        (k : Vertex (paths (SSet.const r) g)) (i : Frame.tip.app _ z = k.val.1)
        (j : Frame.line.app _ z = k.val.2) (hk : Initial k) : Initial (Frame.pin z) := by
      subst r
      rwa [show Frame.pin z = k from Subtype.ext (Prod.ext i j)]
    exact aux _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app ap _) x) c
      ((ConcreteCategory.congr_hom (NatTrans.congr_app af _) x).trans u.symm)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app ae _) x).trans v.symm) w
  obtain ⟨d,s,t,w,_⟩ := relArrowSub Frame.proj a b (ap.trans bp.symm) loc ⊥
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  rw [ap] at w
  have l : (d ≫ act Frame.tip) ≫ src _ = F := by rw [src,ev,s,af]
  have r : (d ≫ act Frame.tip) ≫ tgt _ = G := by rw [tgt,ev,t,bg]
  rw [← l,← r]
  apply natural
  intro x
  obtain ⟨c,cf,ce,hc⟩ := hf.2.2 x
  obtain ⟨v,vg,ve,hv⟩ := hg.2.2 x
  let z := uncurry (SSet.const (X := pt) x ≫ d)
  have proj : z ≫ Frame.proj = SSet.const (p.app _ x) := by
    unfold z
    rw [← uncurry_natural_right,Category.assoc,w,stillPre,SSet.const_comp,
      still,uncurry_curry,comp_const]
  let i : paths (SSet.const (p.app _ x)) g ⟶ A := base _ _
  let j : paths (SSet.const (p.app _ x)) g ⟶ Arr C := leg _ _
  obtain ⟨m,mi,mj⟩ := Span.make 0 (SSet.const (p.app _ x)) g (z ≫ Frame.tip)
    (z ≫ Frame.line) (by rw [(Frame.sides z).1,proj,comp_const]) (Frame.sides z).2
  change m ≫ i = _ at mi
  change m ≫ j = _ at mj
  have endAt (k : Fin 2) (f : T ⟶ Frame 0 g) (e : d ≫ evalAt _ 1 k = f)
      (o : Vertex (paths (SSet.const (p.app _ x)) g))
      (u : o.val.1 = (f ≫ Frame.tip).app _ x) (q : o.val.2 = (f ≫ Frame.line).app _ x) :
      curry m ≫ evalAt _ 1 k = SSet.const o := by
    have ez : atEnd k pt ≫ z = SSet.const (f.app _ x) := by
      unfold z
      rw [end_uncurry,Category.assoc,e,SSet.const_comp]
    rw [← end_uncurry,uncurry_curry]
    apply over_ext
    · change (_ ≫ m) ≫ i = _ ≫ i
      rw [Category.assoc,mi,← Category.assoc,ez,SSet.const_comp,SSet.const_comp]
      exact congrArg (SSet.const (X := pt)) u.symm
    · change (_ ≫ m) ≫ j = _ ≫ j
      rw [Category.assoc,mj,← Category.assoc,ez,SSet.const_comp,SSet.const_comp]
      exact congrArg (SSet.const (X := pt)) q.symm
  have : (paths (SSet.const (p.app _ x)) g).Quasicategory := pathsQuasi _ _
  have good := good_map i (goodBetween 0 (x := c) (y := v) hc hv (curry m)
    (endAt 0 a s c (by rw [af,cf]) (by rw [ae,ce]))
    (endAt 1 b t v (by rw [bg,vg]) (by rw [be,ve])))
  rw [← readAct] at good
  have eq : curry m ≫ act i = SSet.const (X := pt) ((d ≫ act Frame.tip).app _ x) := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,mi,← SSet.const_comp,← Category.assoc (SSet.const x),
      act,uncurry_natural_right]
  rwa [eq] at good

lemma compatibility [C.Quasicategory] [D.Quasicategory] (t : Vertex C) (p : C ⟶ D)
    (L : Under t ⟶ Under (p.app _ t))
    (s : L ≫ sectionMap _ = sectionMap t ≫ act p)
    (w : L ≫ forget _ = forget t ≫ p)
    (hp : Relations.Preserves.{u+1,u} p)
    {G : C ⟶ Under t} (hg : Adj G (forget t))
    {F : D ⟶ Under (p.app _ t)} (hf : Adj F (forget _)) :
    NaturallyEquivalent (G ≫ L) (p ≫ F) := by
  have : (Under (p.app _ t)).Quasicategory := pathsQuasi _ _
  obtain ⟨η,l,r,h⟩ := hg
  obtain ⟨θ,m,n,k⟩ := hf
  refine compare (p := p) (g := forget (p.app _ t)) (η := η ≫ act p) (θ := p ≫ θ)
    ⟨by rw [src,ev,l,Category.id_comp],by rw [tgt,ev,r,Category.assoc,Category.assoc,w],?_⟩
    ⟨by rw [src,Category.assoc,m,Category.comp_id],by rw [tgt,Category.assoc,n,Category.assoc],
      fun x => k (p.app _ x)⟩
  intro x
  obtain ⟨c,e,f,hc⟩ := h x
  obtain ⟨b,i,j,hb⟩ := preserved t x p L s w hp c hc
  exact ⟨b,i.trans (congrArg (L.app _) e),j.trans (congrArg ((act p).app _) f),hb⟩

end Free

theorem freeComparison : Expected.freeComparison.{u} := by
  intro k _ M t _ _ y _ L R s w _ _ F hf
  obtain ⟨_,hc,_⟩ := M.ambient.1.1
  obtain ⟨_,hd,_⟩ := M.line.generated.1.1
  obtain ⟨G,hg⟩ := Free.construct t M.ambient.1.2
  exact ⟨G,hg,Free.compatibility t (Motivic.localization M) L s w
    (preservesComp M.nis.preserves M.line.preserves) hg hf⟩

end GeoVolumeTwo.Mot.Based
