import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashPointwise
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashDistribute
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashDistribute
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashPointwise
open Mot Mot.MappingCore Mot.MappingPointwise Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet SSet.HomotopyCategory
open MotMappingPointwise Mot.Pointed

variable {C D K J : SSet.{u}}

def SumLegs {x y w : Vertex C} (i : mk x ⟶ mk w) (j : mk y ⟶ mk w) : Prop :=
  ∀ (b : Vertex C) (a : mk x ⟶ mk b) (d : mk y ⟶ mk b),
    ∃! f : mk w ⟶ mk b, i ≫ f = a ∧ j ≫ f = d

def ProdLegs {x y p : Vertex C} (r : mk p ⟶ mk x) (t : mk p ⟶ mk y) : Prop :=
  ∀ (b : Vertex C) (a : mk b ⟶ mk x) (d : mk b ⟶ mk y),
    ∃! f : mk b ⟶ mk p, f ≫ r = a ∧ f ≫ t = d

/- Apply a functor to the entire quotient diagram, including the two branch simplices. -/
lemma transport {C D : SSet.{u+1}} (F : C ⟶ D) {x y z s : Vertex C}
    (h : QuotientDiagram x y z s)
    (hs : ∀ {w : Vertex C} (i : mk x ⟶ mk w) (j : mk y ⟶ mk w), SumLegs i j →
      SumLegs ((mapHomotopyCategory F).map i) ((mapHomotopyCategory F).map j))
    (hp : ∀ {p : Vertex C} (r : mk p ⟶ mk x) (t : mk p ⟶ mk y), ProdLegs r t →
      ProdLegs ((mapHomotopyCategory F).map r) ((mapHomotopyCategory F).map t))
    (hc : ∀ (f : Mot.Motivic.Span ⟶ C) c, IsColimit f c →
      IsColimit _ ((mapCocone f F).app _ c)) :
    QuotientDiagram (F.app _ x) (F.app _ y) (F.app _ z) (F.app _ s) := by
  obtain ⟨w,p,i,j,r,t,hi,hr,a,b,f,c,ha,hb,⟨l,m,hl,hm⟩,e,g,q,⟨v⟩⟩ := h
  let G := mapHomotopyCategory F
  refine ⟨_,_,_,_,_,_,hs i j hi,hp r t hr,a.map F,b.map F,f ≫ F,_,?_,?_,
    ⟨G.map l,G.map m,?_,?_⟩,?_,?_,hc f c q,⟨G.mapIso v⟩⟩
  · simpa only [Functor.map_comp,Functor.map_id,mapHomotopyCategory_map_homMk] using!
      congrArg (mapHomotopyCategory F).map ha
  · simpa only [Functor.map_comp,Functor.map_id,mapHomotopyCategory_map_homMk] using!
      congrArg (mapHomotopyCategory F).map hb
  · simpa only [Functor.map_comp,mapHomotopyCategory_map_homMk] using! congrArg (mapHomotopyCategory F).map hl
  · simpa only [Functor.map_comp,mapHomotopyCategory_map_homMk] using! congrArg (mapHomotopyCategory F).map hm
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,e]; rfl
  · rw [← Category.assoc,SSet.yonedaEquiv_comp,g]; rfl

lemma evalColimit [C.Quasicategory] (complete : ∀ F : J ⟶ C, ∃ c, IsColimit F c)
    (k : Vertex K) (f : J ⟶ Mapping K C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    IsColimit _ ((mapCocone f (evaluate C k)).app _ c) := by
  obtain ⟨d,l,p⟩ := Family.jointOfFamily 0 f complete
  refine (imageCocone_iff f _ _).mp ((colimitDetection f d l ?_ c).mp hc k)
  intro j
  obtain ⟨e,a,b,q⟩ := p j
  exact (imageCocone_iff f _ _).mp ⟨e,⟨a,b⟩,q⟩

open Border
def endpoint (i : Fin 2) : Vertex bd.{u} :=
  ((MotKan.ins pt i).app _ PUnit.unit).2
abbrev atSide (C : SSet.{u}) (i : Fin 2) := evaluate C (endpoint i)

lemma pairAt (a b : K ⟶ C) :
    pairEnds a b ≫ atSide C 0 = a ∧ pairEnds a b ≫ atSide C 1 = b := by
  have val (i : Fin 2) : pairEnds a b ≫ atSide C i =
      MotKan.ins K i ≫ (β_ _ _).hom ≫ uncurry (pairEnds a b) := by
    rw [show uncurry (pairEnds a b) =
        (bd ◁ pairEnds a b) ≫ uncurry (𝟙 _) by rw [← uncurry_natural_left,Category.comp_id]]
    fin_cases i <;> rfl
  rw [val,val,pairEnds,uncurry_curry]
  exact ⟨rfl,rfl⟩

lemma jointAt {a b : K ⟶ Mapping bd C}
    (h : a ≫ atSide C 0 = b ≫ atSide C 0)
    (k : a ≫ atSide C 1 = b ≫ atSide C 1) : a = b := by
  apply uncurry_injective
  apply (cancel_epi (β_ K bd).hom).mp
  rw [show uncurry a = (bd ◁ a) ≫ uncurry (𝟙 _) by rw [← uncurry_natural_left,Category.comp_id],
    show uncurry b = (bd ◁ b) ≫ uncurry (𝟙 _) by rw [← uncurry_natural_left,Category.comp_id]]
  exact MotKan.both_ext h k

lemma jointSimplex {n : ℕ} {a b : (Mapping bd C) _⦋n⦌}
    (h : (atSide C 0).app _ a = (atSide C 0).app _ b)
    (k : (atSide C 1).app _ a = (atSide C 1).app _ b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply jointAt <;> apply SSet.yonedaEquiv.injective <;>
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply] <;>
    assumption

lemma glueSimplex {n : ℕ} (a b : C _⦋n⦌) :
    ∃ t : (Mapping bd C) _⦋n⦌, (atSide C 0).app _ t = a ∧ (atSide C 1).app _ t = b := by
  let f := SSet.yonedaEquiv.symm a
  let g := SSet.yonedaEquiv.symm b
  refine ⟨SSet.yonedaEquiv (pairEnds f g),?_,?_⟩
  · rw [← SSet.yonedaEquiv_comp,(pairAt f g).1]; exact Equiv.apply_symm_apply _ _
  · rw [← SSet.yonedaEquiv_comp,(pairAt f g).2]; exact Equiv.apply_symm_apply _ _

abbrev sideMap {a b : Vertex (Mapping bd C)} (i : Fin 2) (f : mk a ⟶ mk b) :
    mk ((atSide C i).app _ a) ⟶ mk ((atSide C i).app _ b) :=
  (mapHomotopyCategory (atSide C i)).map (X := mk a) (Y := mk b) f

set_option maxHeartbeats 600000 in
/- Homotopy classes of maps of two-point diagrams split into the two component classes. Glue representatives for existence and triangles for uniqueness. -/
lemma splitHom [C.Quasicategory] (a b : Vertex (Mapping bd C)) :
    Function.Bijective (fun f : mk a ⟶ mk b => (sideMap 0 f, sideMap 1 f)) := by
  constructor
  · intro f g h
    obtain ⟨x,rfl⟩ := representative f
    obtain ⟨y,rfl⟩ := representative g
    have aux (i : Fin 2) (hi : sideMap i (homMk x) = sideMap i (homMk y)) :
        Nonempty ((x.map (atSide C i)).CompStruct (.id _) (y.map (atSide C i))) := by
      apply Pointwise.triangle
      rw [homMk_id,Category.comp_id,← mapHomotopyCategory_map_homMk,
        ← mapHomotopyCategory_map_homMk]
      exact hi
    obtain ⟨u⟩ := aux 0 (congrArg Prod.fst h)
    obtain ⟨v⟩ := aux 1 (congrArg Prod.snd h)
    obtain ⟨t,hu,hv⟩ := glueSimplex (C := C) (n := 2) u.simplex v.simplex
    have w : x.CompStruct (.id _) y := by
      refine ⟨t,?_,?_,?_⟩
      · change (Mapping bd C).δ 2 t = x.edge
        apply jointSimplex <;> rw [δ_naturality_apply] <;> first | rw [hu]; exact u.d₂ | rw [hv]; exact v.d₂
      · change (Mapping bd C).δ 0 t = (Mapping bd C).σ 0 _
        apply jointSimplex <;> rw [δ_naturality_apply,σ_naturality_apply] <;>
          first | rw [hu]; exact u.d₀ | rw [hv]; exact v.d₀
      · change (Mapping bd C).δ 1 t = y.edge
        apply jointSimplex <;> rw [δ_naturality_apply] <;> first | rw [hu]; exact u.d₁ | rw [hv]; exact v.d₁
    exact (Category.comp_id _).symm.trans (by rw [← homMk_id]; exact homMk_comp_homMk w)
  · rintro ⟨f,g⟩
    obtain ⟨x,rfl⟩ := representative f
    obtain ⟨y,rfl⟩ := representative g
    obtain ⟨t,hu,hv⟩ := glueSimplex x.edge y.edge
    let z : Edge a b := Edge.mk t
      (by apply jointSimplex <;> rw [δ_naturality_apply] <;>
            first | rw [hu]; exact x.src_eq | rw [hv]; exact y.src_eq)
      (by apply jointSimplex <;> rw [δ_naturality_apply] <;>
            first | rw [hu]; exact x.tgt_eq | rw [hv]; exact y.tgt_eq)
    refine ⟨homMk z,Prod.ext ?_ ?_⟩
    · exact (mapHomotopyCategory_map_homMk _ _).trans (congrArg homMk (by ext; exact hu))
    · exact (mapHomotopyCategory_map_homMk _ _).trans (congrArg homMk (by ext; exact hv))

lemma diagSide (i : Fin 2) (C : SSet.{u}) :
    diagonal bd C ≫ atSide C i = 𝟙 _ := by
  have h := uncurry_natural_left (diagonal bd C) (𝟙 (Mapping bd C))
  rw [Category.comp_id] at h
  have l : diagonal bd C ≫ atSide C i =
      CartesianMonoidalCategory.lift (SSet.const (endpoint i)) (𝟙 C) ≫ uncurry (diagonal bd C) := by
    rw [h]; rfl
  rw [l,diagonal,uncurry_curry]; rfl

lemma mapId [C.Quasicategory] {a b : Vertex C} (f : mk a ⟶ mk b) :
    (mapHomotopyCategory (𝟙 C)).map f = f := by
  obtain ⟨e,rfl⟩ := representative f
  rfl

lemma sumReduce [C.Quasicategory] (F G : C ⟶ C) (hf : F = 𝟙 _) (hg : G = 𝟙 _)
    {x y w : Vertex C} (i : Edge x (F.app _ w)) (j : Edge y (G.app _ w))
    (h : ∀ b : Vertex C, Function.Bijective (fun f : mk w ⟶ mk b =>
      (homMk i ≫ (mapHomotopyCategory F).map f,homMk j ≫ (mapHomotopyCategory G).map f))) :
    ∃ (a : Edge x w) (b : Edge y w), a.edge = i.edge ∧ b.edge = j.edge ∧
      SumLegs (homMk a) (homMk b) := by
  subst F G
  refine ⟨i,j,rfl,rfl,?_⟩
  intro b a d
  specialize h b
  simp only [mapId] at h
  obtain ⟨f,hf⟩ := h.surjective (a,d)
  exact ⟨f,Prod.mk.inj hf,fun g hg => h.injective ((Prod.ext hg.1 hg.2).trans hf.symm)⟩

lemma sumBinary [C.Quasicategory] {x : Vertex (Mapping bd C)} {w : Vertex C}
    (e : Edge x ((diagonal bd C).app _ w))
    (h : ∀ b : Vertex C, Function.Bijective (fun f : mk w ⟶ mk b =>
      homMk e ≫ (mapHomotopyCategory (diagonal bd C)).map f)) :
    ∃ (a : Edge ((atSide C 0).app _ x) w) (b : Edge ((atSide C 1).app _ x) w),
      a.edge = (atSide C 0).app _ e.edge ∧ b.edge = (atSide C 1).app _ e.edge ∧
      SumLegs (homMk a) (homMk b) := by
  refine sumReduce _ _ (diagSide 0 C) (diagSide 1 C) (w := w) (e.map (atSide C 0)) (e.map (atSide C 1)) ?_
  intro b
  have q := (splitHom x ((diagonal bd C).app _ b)).comp (h b)
  refine (show ∀ {A B : Type u} {f g : A → B}, Function.Bijective f → (∀ a, f a = g a) → Function.Bijective g from fun h k => funext k ▸ h) q ?_
  intro f
  obtain ⟨a,rfl⟩ := representative f
  exact Prod.ext
    ((mapHomotopyCategory (atSide C 0)).map_comp (homMk e) (homMk (a.map (diagonal bd C))))
    ((mapHomotopyCategory (atSide C 1)).map_comp (homMk e) (homMk (a.map (diagonal bd C))))

lemma prodReduce [C.Quasicategory] (F G : C ⟶ C) (hf : F = 𝟙 _) (hg : G = 𝟙 _)
    {x y w : Vertex C} (i : Edge (F.app _ w) x) (j : Edge (G.app _ w) y)
    (h : ∀ b : Vertex C, Function.Bijective (fun f : mk b ⟶ mk w =>
      ((mapHomotopyCategory F).map f ≫ homMk i,(mapHomotopyCategory G).map f ≫ homMk j))) :
    ∃ (a : Edge w x) (b : Edge w y), a.edge = i.edge ∧ b.edge = j.edge ∧
      ProdLegs (homMk a) (homMk b) := by
  subst F G
  refine ⟨i,j,rfl,rfl,?_⟩
  intro b a d
  specialize h b
  simp only [mapId] at h
  obtain ⟨f,hf⟩ := h.surjective (a,d)
  exact ⟨f,Prod.mk.inj hf,fun g hg => h.injective ((Prod.ext hg.1 hg.2).trans hf.symm)⟩

lemma prodBinary [C.Quasicategory] {x : Vertex (Mapping bd C)} {w : Vertex C}
    (e : Edge ((diagonal bd C).app _ w) x)
    (h : ∀ b : Vertex C, Function.Bijective (fun f : mk b ⟶ mk w =>
      (mapHomotopyCategory (diagonal bd C)).map f ≫ homMk e)) :
    ∃ (a : Edge w ((atSide C 0).app _ x)) (b : Edge w ((atSide C 1).app _ x)),
      a.edge = (atSide C 0).app _ e.edge ∧ b.edge = (atSide C 1).app _ e.edge ∧
      ProdLegs (homMk a) (homMk b) := by
  refine prodReduce _ _ (diagSide 0 C) (diagSide 1 C) (w := w) (e.map (atSide C 0)) (e.map (atSide C 1)) ?_
  intro b
  have q := (splitHom ((diagonal bd C).app _ b) x).comp (h b)
  refine (show ∀ {A B : Type u} {f g : A → B}, Function.Bijective f → (∀ a, f a = g a) → Function.Bijective g from fun h k => funext k ▸ h) q ?_
  intro f
  obtain ⟨a,rfl⟩ := representative f
  exact Prod.ext
    ((mapHomotopyCategory (atSide C 0)).map_comp (homMk (a.map (diagonal bd C))) (homMk e))
    ((mapHomotopyCategory (atSide C 1)).map_comp (homMk (a.map (diagonal bd C))) (homMk e))

lemma compareSum {w v x y : Vertex C} (i : mk x ⟶ mk w) (j : mk y ⟶ mk w)
    (r : mk x ⟶ mk v) (s : mk y ⟶ mk v) (hi : SumLegs i j) (hr : SumLegs r s)
    (F : C ⟶ D) (hf : SumLegs ((mapHomotopyCategory F).map r) ((mapHomotopyCategory F).map s)) :
    SumLegs ((mapHomotopyCategory F).map i) ((mapHomotopyCategory F).map j) := by
  let G := mapHomotopyCategory F
  obtain ⟨u,⟨iu,ju⟩,_⟩ := hi v r s
  obtain ⟨d,⟨rd,sd⟩,_⟩ := hr w i j
  have ud : u ≫ d = 𝟙 _ := (hi w i j).unique
    (by simp only [← Category.assoc,iu,ju,rd,sd,and_self]) (by simp)
  intro b a c
  obtain ⟨f,⟨rf,sf⟩,uniq⟩ := hf b a c
  refine ⟨G.map u ≫ f,⟨?_,?_⟩,?_⟩
  · erw [← Category.assoc,← Functor.map_comp,iu]; exact rf
  · erw [← Category.assoc,← Functor.map_comp,ju]; exact sf
  · rintro g ⟨ig,jg⟩
    have e : G.map d ≫ g = f := uniq _ (by dsimp only; erw [← Category.assoc,← Category.assoc,
      ← Functor.map_comp,← Functor.map_comp,rd,sd]; exact ⟨ig,jg⟩)
    erw [← e,← Category.assoc,← Functor.map_comp,ud,CategoryTheory.Functor.map_id,Category.id_comp]

lemma compareProd {w v x y : Vertex C} (i : mk w ⟶ mk x) (j : mk w ⟶ mk y)
    (r : mk v ⟶ mk x) (s : mk v ⟶ mk y) (hi : ProdLegs i j) (hr : ProdLegs r s)
    (F : C ⟶ D) (hf : ProdLegs ((mapHomotopyCategory F).map r) ((mapHomotopyCategory F).map s)) :
    ProdLegs ((mapHomotopyCategory F).map i) ((mapHomotopyCategory F).map j) := by
  let G := mapHomotopyCategory F
  obtain ⟨u,⟨iu,ju⟩,_⟩ := hi v r s
  obtain ⟨d,⟨rd,sd⟩,_⟩ := hr w i j
  have ud : d ≫ u = 𝟙 _ := (hi w i j).unique
    (by simp only [Category.assoc,iu,ju,rd,sd,and_self]) (by simp)
  intro b a c
  obtain ⟨f,⟨rf,sf⟩,uniq⟩ := hf b a c
  refine ⟨f ≫ G.map u,⟨?_,?_⟩,?_⟩
  · erw [Category.assoc,← Functor.map_comp,iu]; exact rf
  · erw [Category.assoc,← Functor.map_comp,ju]; exact sf
  · rintro g ⟨ig,jg⟩
    have e : g ≫ G.map d = f := uniq _ (by dsimp only; erw [Category.assoc,Category.assoc,
      ← Functor.map_comp,← Functor.map_comp,rd,sd]; exact ⟨ig,jg⟩)
    erw [← e,Category.assoc,← Functor.map_comp,ud,CategoryTheory.Functor.map_id,Category.comp_id]

def SumData (x y w : Vertex C) (s t : C _⦋1⦌) : Prop :=
  ∃ (a : Edge x w) (b : Edge y w), a.edge = s ∧ b.edge = t ∧ SumLegs (homMk a) (homMk b)

def ProdData (x y w : Vertex C) (s t : C _⦋1⦌) : Prop :=
  ∃ (a : Edge w x) (b : Edge w y), a.edge = s ∧ b.edge = t ∧ ProdLegs (homMk a) (homMk b)

def component (i : Fin 2) (a : Vertex (Arr (Mapping bd C))) : C _⦋1⦌ :=
  (atSide C i).app _ (readSimplex (SSet.const a))

lemma componentPost (i : Fin 2) (a : Vertex (Arr (Mapping bd C))) (p : C ⟶ D) :
    component i ((act ((ihom bd).map p)).app _ a) = p.app _ (component i a) := by
  have evp : (ihom bd).map p ≫ atSide D i = atSide C i ≫ p := by
    unfold atSide
    rw [← Family.atK,← Category.id_comp ((ihom bd).map p),
      uncurry_natural_right,← Category.assoc,Family.atK,Category.id_comp]
  unfold component
  rw [← SSet.const_comp,readAct]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app evp (Opposite.op ⦋1⦌)) (readSimplex (SSet.const a))

def HasSumData (C : SSet.{u}) := ∀ (f : bd ⟶ C) (c : Vertex (cocones f)), IsColimit f c →
  SumData (f.app _ (endpoint 0)) (f.app _ (endpoint 1)) c.val.1
    (component 0 c.val.2) (component 1 c.val.2)

def HasProdData (C : SSet.{u}) := ∀ (f : bd ⟶ C) (c : Vertex (cones f)), IsLimit f c →
  ProdData (f.app _ (endpoint 0)) (f.app _ (endpoint 1)) c.val.1
    (component 0 c.val.2) (component 1 c.val.2)

lemma pairDiagram (x y : Vertex C) :
    ∃ f : bd ⟶ C, f.app _ (endpoint 0) = x ∧ f.app _ (endpoint 1) = y := by
  let f := (λ_ bd).inv ≫ MotKan.both (SSet.const x) (SSet.const y)
  refine ⟨f,?_,?_⟩
  · exact constVertex x (A := pt) PUnit.unit
  · exact constVertex y (A := pt) PUnit.unit

/- Choose a genuine pointwise coproduct and compare both of its legs with the prescribed ones in the homotopy category. -/
lemma evalSum [C.Quasicategory] (hc : ∀ f : bd ⟶ C, ∃ c, IsColimit f c)
    (h₁ : HasSumData C) (h₂ : HasSumData (Mapping K C)) (k : Vertex K)
    {x y w : Vertex (Mapping K C)} (i : mk x ⟶ mk w) (j : mk y ⟶ mk w)
    (hi : SumLegs i j) :
    SumLegs ((mapHomotopyCategory (evaluate C k)).map i) ((mapHomotopyCategory (evaluate C k)).map j) := by
  obtain ⟨f,hx,hy⟩ := pairDiagram x y
  obtain ⟨c,h,p⟩ := Family.jointOfFamily 0 f hc
  have a := h₂ f c h
  rw [hx,hy] at a
  obtain ⟨r,s,hr,hs,hu⟩ := a
  obtain ⟨d,l,m,t⟩ := p k
  have b := h₁ _ d t
  change SumData ((evaluate C k).app _ (f.app _ (endpoint 0)))
    ((evaluate C k).app _ (f.app _ (endpoint 1))) _ _ _ at b
  rw [hx,hy,l,m,componentPost,componentPost,← hr,← hs] at b
  obtain ⟨u,v,eu,ev,hb⟩ := b
  rw [show u = r.map (evaluate C k) from by ext; exact eu,
    show v = s.map (evaluate C k) from by ext; exact ev] at hb
  exact compareSum i j _ _ hi hu (evaluate C k) hb

/- The limit case of the same comparison. Only the chosen pointwise cone needs the evaluation property. -/
lemma evalProd [C.Quasicategory] (hc : ∀ f : bd ⟶ C, ∃ c, IsLimit f c)
    (h₁ : HasProdData C) (h₂ : HasProdData (Mapping K C)) (k : Vertex K)
    {x y w : Vertex (Mapping K C)} (i : mk w ⟶ mk x) (j : mk w ⟶ mk y)
    (hi : ProdLegs i j) :
    ProdLegs ((mapHomotopyCategory (evaluate C k)).map i) ((mapHomotopyCategory (evaluate C k)).map j) := by
  obtain ⟨f,hx,hy⟩ := pairDiagram x y
  obtain ⟨c,h,p⟩ := Family.jointOfFamily 1 f hc
  have a := h₂ f c h
  rw [hx,hy] at a
  obtain ⟨r,s,hr,hs,hu⟩ := a
  obtain ⟨d,l,m,t⟩ := p k
  have b := h₁ _ d t
  change ProdData ((evaluate C k).app _ (f.app _ (endpoint 0)))
    ((evaluate C k).app _ (f.app _ (endpoint 1))) _ _ _ at b
  rw [hx,hy,l,m,componentPost,componentPost,← hr,← hs] at b
  obtain ⟨u,v,eu,ev,hb⟩ := b
  rw [show u = r.map (evaluate C k) from by ext; exact eu,
    show v = s.map (evaluate C k) from by ext; exact ev] at hb
  exact compareProd i j _ _ hi hu (evaluate C k) hb


lemma fixedValue (f : bd ⟶ C) (x : Vertex C) :
    SSet.const (X := pt) x ≫ fixedDiagram f = SSet.const (Named f) := by
  rw [show fixedDiagram f = SSet.const (Named f) from (constName _ _).symm,comp_const]

lemma sumData [C.Quasicategory] : HasSumData C := by
  intro f c hc
  let e : Edge (Named f) ((diagonal bd C).app _ c.val.1) :=
    edgeOf (SSet.const c.val.2)
      (by rw [(barEnds c pt).1,fixedValue])
      (by rw [(barEnds c pt).2,SSet.const_comp])
  have h (b : Vertex C) : Function.Bijective (fun g : mk c.val.1 ⟶ mk b =>
      homMk e ≫ (mapHomotopyCategory (diagonal bd C)).map g) := by
    obtain ⟨p,t,hp,h2,h0,h1⟩ := (MotMappingExistence.isColimit_iff f c).mp hc b
    apply MotCompact.homBijection p hp
    intro a
    let T := SSet.const (X := pt) a ≫ t
    erw [mapHomotopyCategory_map_homMk]
    apply homMk_comp_homMk
    refine ⟨readSimplex T,?_,?_,?_⟩
    · change (Mapping bd C).δ 2 (readSimplex T) = e.edge
      unfold T
      rw [readFace,Category.assoc,h2,comp_const]
      rfl
    · change (Mapping bd C).δ 0 (readSimplex T) = (diagonal bd C).app _ (MotCompact.edge a).edge
      unfold T
      rw [readFace,Category.assoc,h0,← Category.assoc,SSet.const_comp,readAct]
      rfl
    · change (Mapping bd C).δ 1 (readSimplex T) = (MotCompact.edge (p.app _ a)).edge
      unfold T
      rw [readFace,Category.assoc,h1,← Category.assoc,SSet.const_comp,SSet.const_comp]
      rfl
  rw [← MotCompact.evaluateNamed f (endpoint 0),← MotCompact.evaluateNamed f (endpoint 1)]
  exact sumBinary e h

lemma prodData [C.Quasicategory] : HasProdData C := by
  intro f c hc
  let e : Edge ((diagonal bd C).app _ c.val.1) (Named f) :=
    edgeOf (SSet.const c.val.2)
      (by rw [(barEnds c pt).1,SSet.const_comp])
      (by rw [(barEnds c pt).2,fixedValue])
  have h (b : Vertex C) : Function.Bijective (fun g : mk b ⟶ mk c.val.1 =>
      (mapHomotopyCategory (diagonal bd C)).map g ≫ homMk e) := by
    obtain ⟨p,t,hp,h0,h2,h1⟩ := (MotMappingExistence.isLimit_iff f c).mp hc b
    apply MotCompact.homBijection p hp
    intro a
    let T := SSet.const (X := pt) a ≫ t
    erw [mapHomotopyCategory_map_homMk]
    apply homMk_comp_homMk
    refine ⟨readSimplex T,?_,?_,?_⟩
    · change (Mapping bd C).δ 2 (readSimplex T) = (diagonal bd C).app _ (MotCompact.edge a).edge
      unfold T
      rw [readFace,Category.assoc,h2,← Category.assoc,SSet.const_comp,readAct]
      rfl
    · change (Mapping bd C).δ 0 (readSimplex T) = e.edge
      unfold T
      rw [readFace,Category.assoc,h0,comp_const]
      rfl
    · change (Mapping bd C).δ 1 (readSimplex T) = (MotCompact.edge (p.app _ a)).edge
      unfold T
      rw [readFace,Category.assoc,h1,← Category.assoc,SSet.const_comp,SSet.const_comp]
      rfl
  rw [← MotCompact.evaluateNamed f (endpoint 0),← MotCompact.evaluateNamed f (endpoint 1)]
  exact prodBinary e h

/- Evaluate the diagram in the definition of smash, keeping the chosen zero object. -/
lemma pointwise {C : SSet.{u+1}} (pr : Presentable.{u+1,u} C)
    (l : ∀ f : bd ⟶ C, ∃ c, IsLimit f c) {F : C ⊗ C ⟶ C} (h : Smash F)
    (x y : Vertex C) :
    ∃ z, Initial z ∧ Terminal z ∧ QuotientDiagram x y z (F.app _ (x,y)) := by
  obtain ⟨κ,hκ⟩ := pr.1
  have : C.Quasicategory := hκ.1
  obtain ⟨z,hi,ht,hq⟩ := h
  refine ⟨z,hi,ht,?_⟩
  let k : Vertex (C ⊗ C) := (x,y)
  have a := transport (evaluate C k) hq
    (fun i j e => evalSum (pr.2 bd (by infer_instance)) sumData sumData k i j e)
    (fun i j e => evalProd l prodData prodData k i j e)
    (evalColimit (pr.2 _ (by infer_instance)) k)
  rw [MotCompact.evaluateNamed,MotCompact.evaluateNamed,MotCompact.evaluateNamed,
    MotCompact.evaluateNamed,constVertex] at a
  exact a
/- Pass from the universal unit to universal counits. Pasting the naturality square with the counit triangle identifies the composite on mapping spaces with the identity up to homotopy. -/
namespace Dual
open MotCompact MotCompact.Reflect Square Border
variable {A B T : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
variable (F : A ⟶ B) (R : B ⟶ A) (η : A ⟶ Arr A)
  (s : η ≫ src A = 𝟙 _) (t : η ≫ tgt A = F ≫ R)
  (h : ∀ x : Vertex A, ∃ c : Vertex (paths (SSet.const x) R),
    c.val.1 = F.app _ x ∧ c.val.2 = η.app _ x ∧ Universal 0 c)

include h in
lemma unitWeak (x : Vertex A) (y : Vertex B) :
    ∃ (e : mappingSpace (F.app _ x) y ⟶ mappingSpace x (R.app _ y))
      (a : mappingSpace (F.app _ x) y ⟶ Tri A),
      Mot.WeakEquivalence e ∧ a ≫ edgeRestriction A 2 = SSet.const (η.app _ x) ∧
      a ≫ edgeRestriction A 0 = forgetEndpoints _ _ ≫ act R ∧
      a ≫ edgeRestriction A 1 = e ≫ forgetEndpoints _ _ := by
  obtain ⟨c,hc,he,l⟩ := h x
  have a := col x R y c l
  unfold inc fiberAt foot bar at a
  rw [constVertex,hc,he] at a
  exact a

include h in
lemma counit (y : Vertex B) :
    ∃ (e : pt ⟶ Arr B) (a : pt ⟶ Tri A),
      e ≫ src B = SSet.const (F.app _ (R.app _ y)) ∧ e ≫ tgt B = SSet.const y ∧
      a ≫ edgeRestriction A 2 = SSet.const (η.app _ (R.app _ y)) ∧
      a ≫ edgeRestriction A 0 = e ≫ act R ∧
      a ≫ edgeRestriction A 1 = still (SSet.const (R.app _ y)) := by
  let x := R.app _ y
  obtain ⟨c,hc,he,l⟩ := h x
  let U := (⊥ : pt.Subcomplex)
  let z : pt ⟶ fiberAt (SSet.const x) R y :=
    restrictTo (still (SSet.const x)) (by rw [constVertex]; exact stillEnd _ 0) (stillEnd _ 1)
  obtain ⟨d,a,_,_,u,v,w⟩ := triangleCol U.ι x R c l y
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _) z
    (Subcomplex.isInitialBot.hom_ext _ _)
  have k : foot c = F.app _ x := hc
  refine ⟨d ≫ forgetEndpoints _ _,a,(mem d).1.trans (by rw [k]),(mem d).2,?_,v,w⟩
  rw [u,bar,he]

include s t in
omit [B.Quasicategory] in
lemma identityTriangle (x : Vertex A) (y : Vertex B) (e : pt ⟶ Arr B) (a : pt ⟶ Tri A)
    (u : a ≫ edgeRestriction A 2 = SSet.const (η.app _ (R.app _ y)))
    (v : a ≫ edgeRestriction A 0 = e ≫ act R)
    (w : a ≫ edgeRestriction A 1 = still (SSet.const (R.app _ y)))
    (b : T ⟶ Arr A) (bs : b ≫ src A = SSet.const x) (bt : b ≫ tgt A = SSet.const (R.app _ y))
    (d : T ⟶ Tri B) (l : d ≫ edgeRestriction B 2 = b ≫ act F)
    (r : d ≫ edgeRestriction B 0 = toUnit T ≫ e) :
    ∃ z : T ⟶ Tri A, z ≫ edgeRestriction A 2 = SSet.const (η.app _ x) ∧
      z ≫ edgeRestriction A 0 = (d ≫ edgeRestriction B 1) ≫ act R ∧ z ≫ edgeRestriction A 1 = b := by
  let q := b ≫ act η
  have k : deg 1 b ≫ edgeRestriction A 0 = still (SSet.const (R.app _ y)) := by
    rw [degConst 1 b b _ 0 bt (.inr ⟨rfl,rfl⟩)]
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const,still,uncurry_curry,comp_const]
  obtain ⟨j,j₀,j₁,j₂⟩ := paste (toUnit T ≫ a) (deg 1 b) (tri q 1)
    (by rw [Category.assoc,w,k,stillPre,comp_const])
    (by rw [Category.assoc,u,comp_const,top]; unfold q; rw [tgt,ev,bt,SSet.const_comp])
    (by rw [degId 1 b 2 (.inr rfl),left]; unfold q; rw [actComp,s,act,CategoryTheory.Functor.map_id,Category.comp_id])
  obtain ⟨z,z₀,z₁,z₂⟩ := MotCompactAssembly.Compose.paste (d ≫ (ihom Δ[2]).map R) j (tri q 0)
    (by rw [facePost,r,j₀,Category.assoc,Category.assoc,v])
    (by rw [facePost,l,right]; unfold q; rw [actComp,actComp,t])
    (by rw [j₂,seam])
  refine ⟨z,?_,?_,?_⟩
  · rw [z₂,bottom]; unfold q; rw [src,ev,bs,SSet.const_comp]
  · rw [z₀,facePost]
  · rw [z₁,j₁,degId 1 b 1 (.inl rfl)]

include s t h in
lemma dual (y : Vertex B) : ∃ c : Vertex (paths F (SSet.const y)), Universal 1 c := by
  obtain ⟨e,a,es,et,u,v,w⟩ := counit F R η h y
  let z := R.app _ y
  let c : Vertex (paths F (SSet.const y)) :=
    ⟨(z,e.app _ PUnit.unit),by
      apply Prod.ext
      · have k := ConcreteCategory.congr_hom (NatTrans.congr_app es (Opposite.op ⦋0⦌)) PUnit.unit
        rw [constVertex] at k
        exact k.symm
      · have k := ConcreteCategory.congr_hom (NatTrans.congr_app et (Opposite.op ⦋0⦌)) PUnit.unit
        rw [constVertex] at k
        exact (constVertex y z).trans k.symm⟩
  refine ⟨c,MotMappingExistence.terminalOfComparison y F c ?_⟩
  intro x
  unfold inc fiberAt
  rw [constVertex]
  let T := mappingSpace x z
  let b := forgetEndpoints x z
  have bs : b ≫ src A = SSet.const x := by simpa using (Mot.MappingUniversal.mem (𝟙 T)).1
  have bt : b ≫ tgt A = SSet.const z := by simpa using (Mot.MappingUniversal.mem (𝟙 T)).2
  obtain ⟨d,l,r⟩ := Comparison.compose (b ≫ act F) (toUnit T ≫ e)
    (by rw [tgt,ev,bt,SSet.const_comp,Category.assoc,es,comp_const])
  let g : T ⟶ mappingSpace (F.app _ x) y := restrictTo (d ≫ edgeRestriction B 1)
    (by rw [(faceEnds d).1,l,src,ev,bs,SSet.const_comp])
    (by rw [(faceEnds d).2.1,r,Category.assoc,et,comp_const])
  refine ⟨g,d,?_,?_,l,rfl⟩
  · obtain ⟨p,m,hp,m2,m0,m1⟩ := unitWeak F R η h x y
    obtain ⟨j,j2,j0,j1⟩ := identityTriangle F R η s t x y e a u v w b bs bt d l r
    apply (Tests.weak g).mp
    apply (Tests.cancelRight g p ((Tests.weak p).mpr hp)).mp
    apply (Tests.weak _).mpr
    apply weakRelated (b := 𝟙 T)
    · exact same (g ≫ m) j (by rw [Category.assoc,m1,Category.assoc])
        (by rw [j1,Category.id_comp])
        (by rw [Category.assoc,m0,j0,← Category.assoc]; rfl)
        (by rw [Category.assoc,m2,j2,comp_const])
    · apply (Tests.weak _).mp
      exact Tests.ofInverse _ (𝟙 T) (by rw [Category.id_comp]; exact .refl _) (by rw [Category.id_comp]; exact .refl _)
  · rw [r,show bar c = e.app _ PUnit.unit from rfl,← SSet.const_comp]
    congr 1

end Dual

lemma terminalIso (e : C ≅ D) (x : Vertex C) (h : Universal 1 x) :
    Universal 1 (e.hom.app _ x) := by
  change ∀ y, Contractible (mappingSpace y (e.hom.app _ x))
  change ∀ y, Contractible (mappingSpace y x) at h
  intro y n a
  let d := a ≫ forgetEndpoints y (e.hom.app _ x)
  have l : (d ≫ act e.inv) ≫ src C = SSet.const (e.inv.app _ y) := by
    rw [src,ev,show d ≫ src D = _ from (mem a).1,SSet.const_comp]
  have r : (d ≫ act e.inv) ≫ tgt C = SSet.const x := by
    rw [tgt,ev,show d ≫ tgt D = _ from (mem a).2,← SSet.const_comp,
      Category.assoc,e.hom_inv_id,Category.comp_id]
  obtain ⟨b,bs,bt,hb⟩ := extendFixed (h (e.inv.app _ y)) _ l r
  refine ⟨restrictTo (b ≫ act e.hom) ?_ ?_,mapExt ?_⟩
  · rw [src,ev,bs,← SSet.const_comp,Category.assoc,e.inv_hom_id,Category.comp_id]
  · rw [tgt,ev,bt,SSet.const_comp]
  · change ∂Δ[n].ι ≫ b ≫ act e.hom = d
    rw [← Category.assoc,hb,actComp,e.inv_hom_id,act,CategoryTheory.Functor.map_id,Category.comp_id]

def pairIso (C : SSet.{u}) : Mapping bd C ≅ C ⊗ C where
  hom := CartesianMonoidalCategory.lift (atSide C 0) (atSide C 1)
  inv := pairEnds (fst C C) (snd C C)
  hom_inv_id := by
    apply jointAt <;> rw [Category.assoc,Category.id_comp]
    · rw [(pairAt _ _).1]; rfl
    · rw [(pairAt _ _).2]; rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> rw [Category.assoc,Category.id_comp]
    · exact (pairAt _ _).1
    · exact (pairAt _ _).2

lemma limitsOfAdj {C : SSet.{u+1}} [C.Quasicategory] (m : C ⊗ C ⟶ C)
    (h : Adj (CartesianMonoidalCategory.lift (𝟙 C) (𝟙 C)) m) (f : bd ⟶ C) :
    ∃ c, IsLimit f c := by
  have : (C ⊗ C).Quasicategory := productQuasi
  let F := CartesianMonoidalCategory.lift (𝟙 C) (𝟙 C)
  let e := pairIso C
  let y := e.hom.app _ (Named f)
  obtain ⟨η,s,t,hη⟩ := h
  obtain ⟨c,hc⟩ := Dual.dual F m η s t hη y
  have a : 𝟙 C ≫ F = diagonal bd C ≫ e.hom := by
    rw [Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext <;> rw [Category.assoc]
    · exact (diagSide 0 C).symm
    · exact (diagSide 1 C).symm
  have b : 𝟙 C ≫ SSet.const y = fixedDiagram f ≫ e.hom := by
    rw [Category.id_comp,show fixedDiagram f = SSet.const (Named f) from (constName _ _).symm,
      SSet.const_comp]
  have rev {p : C ⟶ C ⊗ C} {q : C ⟶ Mapping bd C} (hp : 𝟙 C ≫ p = q ≫ e.hom) :
      𝟙 C ≫ q = p ≫ e.inv := by
    rw [Category.id_comp] at hp
    rw [Category.id_comp,hp,Category.assoc,e.hom_inv_id,Category.comp_id]
  let d : paths F (SSet.const y) ≅ cones f :=
    ⟨mapPaths (𝟙 C) e.inv (rev a) (rev b),mapPaths (𝟙 C) e.hom a b,
      MotCompact.pathsRound _ _ _ _ _ _ e.inv_hom_id,
      MotCompact.pathsRound _ _ _ _ _ _ e.hom_inv_id⟩
  exact ⟨_,terminalIso d c hc⟩
/- Model a cone in the undercategory by a family of cones over the pointing interval. Its restriction to zero is fixed, including the entire family of legs. -/
namespace UnderLimits
open Family Border
variable {C J T U : SSet.{u+1}} {t : Vertex C} {f : J ⟶ Under t}
abbrev I := (Δ[1] : SSet.{u+1})
abbrev Space (J C : SSet.{u+1}) := Total 1 J C
abbrev zero (T : SSet.{u+1}) := MappingCore.atEnd 0 T
abbrev one (T : SSet.{u+1}) := MappingCore.atEnd 1 T

lemma source (a : T ⟶ Under t) : (a ≫ sectionMap t) ≫ src C = SSet.const t :=
  (endsOf a).1.trans (comp_const _ _)

lemma liftSection (a : T ⟶ Arr C) (h : a ≫ src C = SSet.const t) :
    ∃ b : T ⟶ Under t, b ≫ sectionMap t = a :=
  ⟨pack (a ≫ tgt C) a (by rw [comp_const,h]) (by rw [Category.comp_id]),rfl⟩

local instance sectionMono (t : Vertex C) : Mono (sectionMap t) where
  right_cancellation := by
    intro T x y h
    apply over_ext _ h
    have a := (endsOf x).2
    have b := (endsOf y).2
    rw [Category.comp_id] at a b
    exact a.symm.trans ((congrArg (· ≫ tgt C) h).trans b)

lemma lineStart (a : T ⟶ Arr (Mapping J (Arr C))) :
    uncurry (uncurry (zero T ≫ crossLeg a)) = uncurry (uncurry a) ≫ src C := by
  change uncurry (uncurry (insert (stdSimplex.obj₀Equiv.symm 0) T ≫ crossLeg a)) = _
  rw [atLeg,act,uncurry_natural_right,uncurry_natural_right]
  rfl

def Pinned (t : Vertex C) (b : I ⊗ T ⟶ Space J C) :=
  (zero T ≫ b) ≫ Frame.tip = SSet.const t ∧
    uncurry (uncurry ((zero T ≫ b) ≫ Frame.line)) = SSet.const t

abbrev Rep (a : T ⟶ cones f) (b : I ⊗ T ⟶ Space J C) :=
  Models (i := 1) (f := f ≫ sectionMap t) (a ≫ mapCone f (sectionMap t)) b

lemma pinned {a : T ⟶ cones f} {b : I ⊗ T ⟶ Space J C} (h : Rep a b) : Pinned t b := by
  constructor
  · rw [Category.assoc,h.obj,end_uncurry]
    exact source (a ≫ base _ _)
  · rw [Category.assoc,h.line,lineStart]
    change uncurry (uncurry ((a ≫ leg _ _) ≫ act ((ihom J).map (sectionMap t)))) ≫ _ = _
    rw [act,uncurry_natural_right,uncurry_natural_right]
    exact source _

lemma lineLift (a : T ⟶ Arr (Mapping J (Arr C)))
    (h : uncurry (uncurry a) ≫ src C = SSet.const t) :
    ∃ b : T ⟶ Arr (Mapping J (Under t)), b ≫ act ((ihom J).map (sectionMap t)) = a := by
  obtain ⟨z,w⟩ := liftSection _ h
  refine ⟨curry (curry z),uncurry_injective (uncurry_injective ?_)⟩
  rw [act,uncurry_natural_right,uncurry_natural_right,uncurry_curry,uncurry_curry,w]

local instance coneMono (f : J ⟶ Under t) : Mono (mapCone f (sectionMap t)) where
  right_cancellation := by
    intro T a b e
    apply over_ext
    · apply (cancel_mono (sectionMap t)).mp
      exact congrArg (· ≫ base _ _) e
    · apply (cancel_mono (act ((ihom J).map (sectionMap t)))).mp
      exact congrArg (· ≫ leg _ _) e

lemma realizePinned (b : I ⊗ T ⟶ Space J C)
    (s : b ≫ Frame.proj = fst I T ≫ turn (f ≫ sectionMap t)) (h : Pinned t b) :
    ∃ a : T ⟶ cones f, Rep a b := by
  obtain ⟨a,ha⟩ := Family.realize (f := f ≫ sectionMap t) b s
  obtain ⟨x,l⟩ := liftSection (a ≫ Span.obj) (t := t) (by
    rw [src,← end_uncurry,← ha.obj,← Category.assoc]; exact h.1)
  obtain ⟨e,k⟩ := lineLift (a ≫ Span.hom) (t := t) (by
    rw [← lineStart,← ha.line,← Category.assoc]; exact h.2)
  obtain ⟨d,r,w⟩ := Span.make 1 (fixedDiagram f) (diagonal J _) x e
    (by
      apply (cancel_mono ((ihom J).map (sectionMap t))).mp
      rw [atI,← ev,k,(Span.sides a).1,Category.assoc x,← fixedNat,← Category.assoc x,l])
    (by
      apply (cancel_mono ((ihom J).map (sectionMap t))).mp
      rw [atI,← ev,k,(Span.sides a).2,Category.assoc x,← diagNat,← Category.assoc x,l])
  have eq : d ≫ mapCone f (sectionMap t) = a := by
    apply Span.ext (i := 1) (b := fixedDiagram (f ≫ sectionMap t)) (g := diagonal J _)
    · exact (congrArg (· ≫ sectionMap t) r).trans l
    · exact (congrArg (· ≫ act ((ihom J).map (sectionMap t))) w).trans k
  refine ⟨d,?_⟩
  unfold Rep
  erw [eq]
  exact ha

def Root (t : Vertex C) (a : U ⟶ Space J C) : Prop :=
  a ≫ Frame.tip = SSet.const t ∧ uncurry (uncurry (a ≫ Frame.line)) = SSet.const t

lemma Root.pre {a : U ⟶ Space J C} (h : Root t a) (p : T ⟶ U) : Root t (p ≫ a) := by
  constructor
  · rw [Category.assoc,h.1,comp_const]
  · rw [Category.assoc,uncurry_natural_left,uncurry_natural_left,h.2,comp_const]

lemma Root.unique {a b : U ⟶ Space J C} (h : Root t a) (k : Root t b)
    (e : a ≫ Frame.proj = b ≫ Frame.proj) : a = b :=
  Frame.ext e (h.1.trans k.1.symm) (uncurry_injective (uncurry_injective (h.2.trans k.2.symm)))

def start (t : Vertex C) (J : SSet.{u+1}) : pt ⟶ Space J C :=
  let d := SSet.const (X := pt) t
  let a := d ≫ diagonal J C
  (Frame.make 1 (diagonal J C) a d (still a) (stillEnd a 1) (stillEnd a 0)).choose

lemma atStart (f : J ⟶ Under t) :
    start t J ≫ Frame.proj = zero pt ≫ fst I pt ≫ turn (f ≫ sectionMap t) ∧
    Root t (start t J) := by
  let d := SSet.const (X := pt) t
  let a := d ≫ diagonal J C
  obtain ⟨l,r,w⟩ := (Frame.make 1 (diagonal J C) a d (still a) (stillEnd a 1)
    (stillEnd a 0)).choose_spec
  unfold start
  refine ⟨?_,r,?_⟩
  · rw [l]
    apply uncurry_injective
    unfold a d
    rw [diagonal,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_natural_left,
      turn,uncurry_curry]
    exact (congrArg (snd J pt ≫ ·) (show SSet.const (X := pt) t = SSet.const t from rfl)).trans
      ((comp_const _ _).trans (by
        rw [← comp_const (fst J pt) t,← source f,← end_uncurry]; rfl))
  · rw [w,still,uncurry_curry,uncurry_natural_left]
    unfold a d
    rw [diagonal,uncurry_natural_left,uncurry_curry]
    change _ ≫ snd J pt ≫ SSet.const t = _
    rw [comp_const,comp_const]

abbrev lastVertex {n : ℕ} (x : T _⦋n+1⦌) : Vertex T :=
  (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))

lemma endpointOne {n : ℕ} (x : (I ⊗ T) _⦋n+1⦌)
    (h : x.1 ∉ (stdSimplex.face {0}).obj _) :
    lastVertex x = (stdSimplex.obj₀Equiv.symm 1,lastVertex (T := T) x.2) := by
  have r : stdSimplex.asOrderHom x.1 (Fin.last _) = 1 := by
    by_contra hh
    apply h
    rw [stdSimplex.mem_face_iff]
    intro i
    have u := (stdSimplex.asOrderHom x.1).monotone (Fin.le_last i)
    rw [Finset.mem_singleton]
    change stdSimplex.asOrderHom x.1 i = 0
    have aux : ∀ a : Fin 2, a ≠ 1 → a ≤ 0 := by decide
    exact le_antisymm (u.trans (aux _ hh)) (Fin.zero_le _)
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    have : i = 0 := by omega
    subst i
    exact r
  · rfl

lemma restrictZero (b : I ⊗ T ⟶ C) :
    let Z := stdSimplex.face (n := 1) ({0} : Finset (Fin 2))
    (Z.ι ▷ T) ≫ b = snd (Z : SSet) T ≫ zero T ≫ b := by
  intro Z
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · apply NatTrans.ext; funext m; ext x
    apply stdSimplex.ext; intro i
    have h := x.1.property
    rw [stdSimplex.mem_face_iff] at h
    exact Finset.mem_singleton.mp (h i)
  · rfl

/- Extend over the union of the prescribed parameter subcomplex and the zero end. Each missing simplex ends over one, where the chosen terminal cone gives relative lifting. -/
lemma liftPinned [C.Quasicategory] (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _)
    (b : I ⊗ (S : SSet) ⟶ Space J C)
    (s : b ≫ Frame.proj = fst I (S : SSet) ≫ turn (f ≫ sectionMap t)) (h : Pinned t b)
    (endpt : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      Universal 1 (Frame.pin (b.app _ (stdSimplex.obj₀Equiv.symm 1,⟨lastVertex x,all _⟩)))) :
    ∃ z : I ⊗ T ⟶ Space J C, z ≫ Frame.proj = fst I T ≫ turn (f ≫ sectionMap t) ∧
      Pinned t z ∧ (I ◁ S.ι) ≫ z = b := by
  let Z : I.Subcomplex := stdSimplex.face {0}
  let Y := turn (f ≫ sectionMap t)
  let a := start t J
  have l : a ≫ Frame.proj = zero pt ≫ fst I pt ≫ Y := (atStart f).1
  have r : Root t a := (atStart f).2
  have w : zero (S : SSet) ≫ b = toUnit _ ≫ a :=
    Root.unique h (r.pre _) (by rw [Category.assoc,s,Category.assoc,l]; rfl)
  let q := Subcomplex.unionProd.isPushout Z S
  have eq : (Z.ι ▷ (S : SSet)) ≫ b = ((Z : SSet) ◁ S.ι) ≫ toUnit _ ≫ a := by
    rw [restrictZero,w]; rfl
  let d := q.desc _ _ eq
  have dl : Subcomplex.unionProd.ι₁ Z S ≫ d = b := q.inl_desc _ _ _
  have dr : Subcomplex.unionProd.ι₂ Z S ≫ d = toUnit _ ≫ a := q.inr_desc _ _ _
  let L := Z.unionProd S
  have k : d ≫ Frame.proj = L.ι ≫ fst I T ≫ Y := by
    apply q.hom_ext
    · rw [← Category.assoc,dl,s,Subcomplex.unionProd.ι₁_ι_assoc]; rfl
    · rw [← Category.assoc,dr,Category.assoc,l,Subcomplex.unionProd.ι₂_ι_assoc,
        restrictZero (fst I T ≫ Y)]; rfl
  have total (x : Vertex (I ⊗ T)) : x ∈ L.obj _ := Or.inl ⟨trivial,all _⟩
  let v (x : Vertex (I ⊗ T)) := d.app _ ⟨x,total x⟩
  have : InnerFibration (Frame.proj (i := 1) (g := diagonal J C)) := Frame.inner _ _
  obtain ⟨z,hz,m,_⟩ := relativeLift Frame.proj (fst I T ≫ Y) L d k v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app k _) ⟨x,total x⟩)
    (fun _ => rfl) (by
      intro n x hx
      apply Frame.localOfUniversal
      change Universal 1 (Frame.pin (v (lastVertex x)))
      rw [endpointOne x (fun h => hx (.inr ⟨h,trivial⟩))]
      have g := ConcreteCategory.congr_hom (NatTrans.congr_app dl (Opposite.op ⦋0⦌))
        ((stdSimplex.obj₀Equiv.symm 1,⟨lastVertex x.2,all _⟩) : Vertex (I ⊗ (S : SSet)))
      have ge : v (stdSimplex.obj₀Equiv.symm 1,lastVertex x.2) = b.app _ (stdSimplex.obj₀Equiv.symm 1,⟨lastVertex x.2,all _⟩) := g
      rw [ge]
      exact endpt n x.2 (fun h => hx (.inl ⟨trivial,h⟩)))
  refine ⟨z,hz,?_,by rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,m,dl]⟩
  have u : (Z.ι ▷ T) ≫ z = toUnit _ ≫ a := by
    rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,m,dr]
  let p : T ⟶ (Z : SSet) ⊗ T := CartesianMonoidalCategory.lift
    (SSet.const ⟨stdSimplex.obj₀Equiv.symm 0,by rw [stdSimplex.mem_face_iff]; intro i; simp; rfl⟩) (𝟙 T)
  have fz : zero T ≫ z = toUnit _ ≫ a := congrArg (p ≫ ·) u
  change Root t (zero T ≫ z)
  rw [fz]
  exact r.pre _

def EndUniversal (a : Vertex (cones f)) : Prop :=
  ∃ b : I ⊗ pt ⟶ Space J C, Rep (SSet.const a) b ∧
    Universal 1 (Frame.pin (b.app _ (stdSimplex.obj₀Equiv.symm 1,PUnit.unit)))

lemma extendCones [C.Quasicategory] (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _)
    (a : (S : SSet) ⟶ cones f)
    (endpt : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      EndUniversal (a.app _ ⟨lastVertex x,all _⟩)) :
    ∃ z : T ⟶ cones f, S.ι ≫ z = a := by
  obtain ⟨b,hb⟩ := Family.model (i := 1) (f := f ≫ sectionMap t) (a ≫ mapCone f (sectionMap t))
  obtain ⟨z,hz,u,w⟩ := liftPinned S all b hb.base (pinned hb) (by
    intro n x hx
    let j : Vertex (S : SSet) := ⟨lastVertex x,all _⟩
    obtain ⟨d,hd,k⟩ := endpt n x hx
    have l := hb.pre (SSet.const (X := pt) j)
    erw [← Category.assoc,SSet.const_comp] at l
    have e := hd.right l
    rw [e] at k
    change Universal 1 (Frame.pin (b.app _ (stdSimplex.obj₀Equiv.symm 1,
      (SSet.const (X := pt) j).app _ PUnit.unit))) at k
    rw [constVertex] at k
    exact k)
  obtain ⟨v,hv⟩ := realizePinned z hz u
  have l := hv.pre S.ι
  rw [w] at l
  exact ⟨v,(cancel_mono (mapCone f (sectionMap t))).mp ((Category.assoc _ _ _).trans (l.left hb))⟩

/- Apply extension with the endpoints of an arrow and the parameter boundary fixed. This fills every boundary in the space of maps into the chosen cone. -/
lemma limitOfEnd [C.Quasicategory] (c : Vertex (cones f)) (hc : EndUniversal c) :
    IsLimit f c := by
  intro y n a
  let A := cones f
  let S := ∂Δ[n]
  let L := (∂Δ[1]).unionProd S
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  let i := a ≫ forgetEndpoints y c
  let g := SSet.const (X := Δ[n]) y
  let h := SSet.const (X := Δ[n]) c
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry i = bd ◁ S.ι ≫ uncurry (pairEnds g h) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,comp_const,comp_const,
      (pairIff _ _ _).mpr (mem a)]
  let d := q.desc _ _ e
  have l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry i := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds g h) := q.inr_desc _ _ _
  have all (x : Vertex (I ⊗ Δ[n])) : x ∈ L.obj _ :=
    Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,trivial⟩
  obtain ⟨v,hv⟩ := extendCones L all d (by
    intro m x hx
    have h₁ : x.1 ∉ (stdSimplex.face {0}).obj _ := by
      intro k
      apply hx
      refine Or.inr ⟨?_,trivial⟩
      intro sur
      obtain ⟨j,hj⟩ := sur 1
      rw [stdSimplex.mem_face_iff] at k
      exact Fin.zero_ne_one ((Finset.mem_singleton.mp (k j)).symm.trans hj)
    have last (z : Vertex (Δ[n] : SSet)) :
        d.app _ ⟨(stdSimplex.obj₀Equiv.symm 1,z),all _⟩ = c := by
      rw [pairEnds,uncurry_curry] at r
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
        ((endpoint 1,z) : Vertex (bd ⊗ Δ[n]))
      exact w.trans (constVertex c z)
    rw [endpointOne x h₁,last]
    exact hc)
  have p : curry v ≫ (pre ∂Δ[1].ι).app A = pairEnds g h := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,hv,r]
  obtain ⟨u,w⟩ := (pairIff _ _ _).mp p
  refine ⟨restrictTo (curry v) u w,mapExt ?_⟩
  change S.ι ≫ curry v = i
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,hv,l]

lemma hasLimit [C.Quasicategory] (complete : ∀ F : J ⟶ C, ∃ c, IsLimit F c)
    (f : J ⟶ Under t) : ∃ c, IsLimit f c := by
  let Y := turn (f ≫ sectionMap t)
  let a := start t J
  let x : Vertex (Space J C) := a.app _ PUnit.unit
  have ax : SSet.const (X := pt) x = a := by
    unfold x
    rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  obtain ⟨y,hy,ky⟩ := Frame.chooseVertex 1 (diagonal J C) (Y.app _ (stdSimplex.obj₀Equiv.symm 1))
    (by unfold Y; rw [turnAt,constName]; exact complete _)
  have localMap : Local Frame.proj x y := Frame.localOfUniversal _ _ ky
  let b := curry (fst I pt ≫ Y)
  obtain ⟨u,s,r,_,w⟩ := localMap (⊥ : pt.Subcomplex) (Subcomplex.isInitialBot.to _) b
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (by rw [src,← end_uncurry,← SSet.const_comp,ax]; unfold b; rw [uncurry_curry]; exact (atStart f).1.symm)
    (by rw [tgt,← end_uncurry,hy,← SSet.const_comp]; unfold b; rw [uncurry_curry]; rfl)
    (Subcomplex.isInitialBot.hom_ext _ _)
  have proj : uncurry u ≫ Frame.proj = fst I pt ≫ Y := by
    rw [← uncurry_natural_right]
    change uncurry (u ≫ act Frame.proj) = _
    rw [w,uncurry_curry]
  have pin : Pinned t (uncurry u) := by
    change Root t (MappingCore.atEnd 0 pt ≫ uncurry u)
    rw [end_uncurry,s,ax]
    exact (atStart f).2
  obtain ⟨v,hv⟩ := realizePinned (f := f) (uncurry u) proj pin
  let c : Vertex (cones f) := v.app _ PUnit.unit
  have cv : SSet.const (X := pt) c = v := by
    unfold c
    rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨c,limitOfEnd c ⟨uncurry u,by rw [cv]; exact hv,?_⟩⟩
  have eq : (uncurry u).app _ (stdSimplex.obj₀Equiv.symm 1,PUnit.unit) = y := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((end_uncurry u 1).trans r)
      (Opposite.op ⦋0⦌)) PUnit.unit
    exact e.trans (constVertex (A := pt) y PUnit.unit)
  rw [eq]
  exact ky

end UnderLimits

theorem quotient_conditional (cartesian : MotSmashDistribute.Expected.cartesian.{u}) :
    Expected.quotient.{u} := by
  intro k _ M p x y
  obtain ⟨κ,hκ⟩ := M.line.generated.1.1
  have : (Mot.Motivic.H M).Quasicategory := hκ.1
  obtain ⟨m,h,_⟩ := cartesian p
  exact pointwise p.presentable (UnderLimits.hasLimit (limitsOfAdj m h)) p.smash x y

end GeoVolumeTwo.MotSmashPointwise

universe v8_closure_7b331c81c0def867_u0
theorem _root_.«GeoVolumeTwo».«MotSmashPointwise».«quotient» : _root_.«GeoVolumeTwo».«MotSmashPointwise».«Expected».«quotient».{v8_closure_7b331c81c0def867_u0} :=
  @_root_.«GeoVolumeTwo».«MotSmashPointwise».«quotient_conditional».{v8_closure_7b331c81c0def867_u0} (@_root_.«GeoVolumeTwo».«MotSmashDistribute».«cartesian».{v8_closure_7b331c81c0def867_u0})
