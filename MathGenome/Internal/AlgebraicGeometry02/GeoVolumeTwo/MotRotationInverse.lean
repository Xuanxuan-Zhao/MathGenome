import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotationInverse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationSquares

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRotation
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Rotation GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotMappingCore MappingUniversal MappingCore Border SSet
open SSet.HomotopyCategory Pointwise Pointwise.Comparison
namespace Inverse
variable {C T A B : SSet.{u}} {z : Vertex C}

abbrev keep (i : Fin 2) (C : SSet.{u}) : SqC C ⟶ Rotation.Arr C :=
  chooseEnd i (atI 0 _) (side 1 C)
abbrev other (i : Fin 2) (C : SSet.{u}) : SqC C ⟶ Rotation.Arr C :=
  chooseEnd i (side 0 C) (atI 1 _)
abbrev sw (C : SSet.{u}) := atI 1 (Rotation.Arr C) ≫ atI 0 C

/-- Extend a family of arrows to or from zero while fixing the other endpoint. -/
lemma freeZero [C.Quasicategory] (hz : Rotation.Zero z) (i : Fin 2)
    (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _)
    (b : T ⟶ C) (w : (S : SSet) ⟶ Rotation.Arr C)
    (l : w ≫ atI i _ = S.ι ≫ b) (r : w ≫ atI i.rev _ = SSet.const z) :
    ∃ a : T ⟶ Rotation.Arr C, a ≫ atI i _ = b ∧ a ≫ atI i.rev _ = SSet.const z ∧ S.ι ≫ a = w := by
  let g : pt ⟶ C := SSet.const z
  have : pt.Quasicategory := by
    have := Pointwise.unitKan.{u}
    infer_instance
  have := Frame.inner i g
  obtain ⟨a,p,_,q⟩ := Frame.make i g _ (toUnit _) w l (by unfold g; rw [comp_const,r])
  let v (x : Vertex T) := a.app _ ⟨x,all x⟩
  have hu (d : Vertex (Frame i g)) : Universal i (Frame.pin d) := by
    have h : Contractible (Span i (SSet.const (Frame.proj.app _ d)) g) := by
      fin_cases i
      · exact (hz _).2
      · exact (hz _).1
    exact fun _ => contractibleMaps h _ _
  obtain ⟨d,u,t,_⟩ := relativeLift Frame.proj b S a p v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app p _) ⟨x,all x⟩)
    (fun _ => rfl) (fun _ _ _ => Frame.localOfUniversal _ _ (hu _))
  exact ⟨_,(Frame.sides d).1.trans u,(Frame.sides d).2.trans (comp_const _ z),
    by rw [← Category.assoc,t,q]⟩

/-- For a pushout prescribe its top row, and for a pullback prescribe its right side.
The second incident edge extends by universality of zero. Retain the entire square on S. -/
lemma extend [C.Quasicategory] (hc : FiniteComplete C) (hz : Rotation.Zero z) (i : Fin 2)
    (S : T.Subcomplex) (all : ∀ x : Vertex T, x ∈ S.obj _)
    (a : T ⟶ Rotation.Arr C) (w : (S : SSet) ⟶ SqC C)
    (l : w ≫ keep i C = S.ι ≫ a) (r : w ≫ sw C = SSet.const z)
    (u : ∀ n (x : T _⦋n+1⦌), x ∉ S.obj _ → ExactAt i (w.app _ ⟨startAt i x,all _⟩)) :
    ∃ d : T ⟶ SqC C, d ≫ keep i C = a ∧ d ≫ sw C = SSet.const z ∧ S.ι ≫ d = w := by
  have m (f : T ⟶ SqC C) : (f ≫ other i C) ≫ atI i.rev _ = f ≫ sw C := by
    fin_cases i
    · exact ev f _ _
    · exact Category.assoc _ _ _
  have k : (w ≫ other i C) ≫ atI i _ = S.ι ≫ a ≫ atI i _ := by
    rw [← Category.assoc,← l]
    fin_cases i
    · exact meet 0 w
    · exact (meet 1 w).symm
  have t : (w ≫ other i C) ≫ atI i.rev _ = SSet.const z := by
    fin_cases i
    · exact (ev w _ _).trans ((Category.assoc _ _ _).trans r)
    · exact (Category.assoc _ _ _).trans r
  obtain ⟨b,e,h,y⟩ := freeZero hz i S all _ _ k t
  suffices ∃ d : T ⟶ SqC C, d ≫ keep i C = a ∧ d ≫ other i C = b ∧ S.ι ≫ d = w by
    obtain ⟨d,p,q,s⟩ := this
    exact ⟨d,p,by rw [← m,q,h],s⟩
  fin_cases i
  · exact cornerExtension hc 0 S all a b e.symm w l y.symm u
  · obtain ⟨d,p,q,s⟩ := cornerExtension hc 1 S all b a e w y.symm l u
    exact ⟨d,q,p,s⟩

lemma arrow [C.Quasicategory] (hc : FiniteComplete C) (hz : Rotation.Zero z) (i : Fin 2)
    (f g : T ⟶ SqC C) (s : f ≫ sw C = SSet.const z) (t : g ≫ sw C = SSet.const z)
    (h : ∀ x : Vertex T, ExactAt i ((chooseEnd i f g).app _ x))
    (a : T ⟶ Rotation.Arr (Rotation.Arr C))
    (l : a ≫ atI 0 _ = f ≫ keep i C) (r : a ≫ atI 1 _ = g ≫ keep i C) :
    ∃ d : T ⟶ Rotation.Arr (SqC C), d ≫ atI 0 _ = f ∧ d ≫ atI 1 _ = g ∧
      d ≫ act (keep i C) = a ∧ d ≫ act (sw C) = still (SSet.const z) := by
  let S : T.Subcomplex := ⊥
  have hj : Limits.IsInitial (S : SSet) := Subcomplex.isInitialBot
  obtain ⟨d,hd⟩ := makeTube S f g (hj.to _) (hj.hom_ext _ _) (hj.hom_ext _ _)
  have e := hd.project (sw C) (still (SSet.const z)) (hj.hom_ext _ _)
    (by rw [s,stillEnd]) (by rw [t,stillEnd])
  rw [still,uncurry_curry,comp_const,comp_const] at e
  obtain ⟨w,p,q,b⟩ := extend hc hz i (tube S) (tubeAll S) (uncurry a) d
    (hd.project _ a (hj.hom_ext _ _) l r) e (by
      intro n x hx; rw [hd.vertex i _ (tubeStart i S x hx)]; exact h _)
  obtain ⟨u,v,_⟩ := hd.extract w b
  exact ⟨_,u,v,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,p]),
    uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,q,still,uncurry_curry,comp_const])⟩

lemma liftEdge [C.Quasicategory] (hc : FiniteComplete C) (hz : Rotation.Zero z)
    {x y : Vertex (SqC C)} (s : (sw C).app _ x = z) (t : (sw C).app _ y = z)
    (h : ExactAt 1 y) (a : Edge ((keep 1 C).app _ x) ((keep 1 C).app _ y)) :
    ∃ d : Edge x y, d.map (keep 1 C) = a ∧ (sw C).app _ d.edge = C.σ 0 z := by
  obtain ⟨b,p,l,r⟩ := realizeEdge a
  obtain ⟨d,u,v,k,m⟩ := arrow hc hz 1 (SSet.const (X := pt) x) (SSet.const y)
    (by rw [const_comp,s]) (by rw [const_comp,t])
    (fun j => by change ExactAt 1 ((SSet.const (X := pt) y).app _ j); rw [constVertex]; exact h)
    b (by rw [l,const_comp]) (by rw [r,const_comp])
  refine ⟨edgeOf d u v,?_,?_⟩
  · apply Edge.ext
    change (keep 1 C).app _ (readSimplex d) = _
    rw [← readAct,k,p]
  · change (sw C).app _ (readSimplex d) = _
    rw [← readAct,m,still,comp_const]; exact readIdent _

lemma endsEdge {x y : Vertex A} (d : Edge x y) (i : Fin 2) :
    (SSet.yonedaEquiv.symm d.edge).app _ (stdSimplex.obj₀Equiv.symm i) = chooseEnd i x y := by
  have e : stdSimplex.δ i.rev ≫ SSet.yonedaEquiv.symm d.edge =
      SSet.const (chooseEnd i x y) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero]
    fin_cases i
    · exact congrArg SSet.const d.src_eq
    · exact congrArg SSet.const d.tgt_eq
  have k : stdSimplex.δ i.rev = SSet.const.{u} (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  rw [k,const_comp] at e
  have r := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) (stdSimplex.const 0 0 _)
  rw [constVertex,constVertex] at r
  exact r

lemma makeBoundary [A.Quasicategory] {x y w : Vertex A} (a : Edge x y) (b : Edge y w)
    (d : Edge x w) :
    ∃ p : (∂Δ[2] : SSet) ⟶ A, SSet.boundary.ι 2 ≫ p = SSet.yonedaEquiv.symm a.edge ∧
      SSet.boundary.ι 0 ≫ p = SSet.yonedaEquiv.symm b.edge ∧
      SSet.boundary.ι 1 ≫ p = SSet.yonedaEquiv.symm d.edge := by
  obtain ⟨c,l,r⟩ := composite (a.tgt_eq.trans b.src_eq.symm)
  obtain ⟨p,h,k⟩ := splice (n := 1) 1 (SSet.yonedaEquiv.symm c) (SSet.yonedaEquiv.symm d.edge) (by
    apply SSet.boundary.hom_ext; intro j
    rw [SSet.boundary.ι_ι_assoc,SSet.boundary.ι_ι_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases j
    · change _ = SSet.yonedaEquiv.symm (A.δ 0 (A.δ 1 c))
      erw [show A.δ 0 (A.δ 1 c) = A.δ 0 (A.δ 0 c) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) c,r,b.tgt_eq,d.tgt_eq]
    · change _ = SSet.yonedaEquiv.symm (A.δ 1 (A.δ 1 c))
      erw [← show A.δ 1 (A.δ 2 c) = A.δ 1 (A.δ 1 c) from δ_comp_δ_apply (i := 1) (j := 1) (by decide) c,l,a.src_eq,d.src_eq])
  exact ⟨p,by rw [k 2 (by decide),stdSimplex.δ_comp_yonedaEquiv_symm,l],
    by rw [k 0 (by decide),stdSimplex.δ_comp_yonedaEquiv_symm,r],h⟩

lemma degConst (x : Vertex A) : SSet.yonedaEquiv.symm (A.σ 0 x) = SSet.const x := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]

/-- A triangle of maps of squares commutes in the homotopy category if it does
after projection to the specified edge, provided the first square is a pushout
for the top projection or the last square a pullback for the right projection.
We fill its actual simplicial boundary, keeping the zero corner constant. -/
lemma transferTriangle [C.Quasicategory] (hc : FiniteComplete C) (hz : Rotation.Zero z)
    (i : Fin 2) {x y w : Vertex (SqC C)} (h : ExactAt i (chooseEnd i x w))
    (a : Edge x y) (b : Edge y w) (d : Edge x w)
    (s : (sw C).app _ a.edge = C.σ 0 z) (t : (sw C).app _ b.edge = C.σ 0 z)
    (u : (sw C).app _ d.edge = C.σ 0 z)
    (eq : homMk (a.map (keep i C)) ≫ homMk (b.map (keep i C)) = homMk (d.map (keep i C))) :
    homMk a ≫ homMk b = homMk d := by
  obtain ⟨⟨c,l,r,m⟩⟩ := Pointwise.triangle _ _ _ eq
  obtain ⟨p,pa,pb,pd⟩ := makeBoundary a b d
  change (Rotation.Arr C).δ 2 c = (keep i C).app _ a.edge at l
  change (Rotation.Arr C).δ 0 c = (keep i C).app _ b.edge at r
  change (Rotation.Arr C).δ 1 c = (keep i C).app _ d.edge at m
  have all (v : Vertex (Δ[2] : SSet.{u})) : v ∈ ∂Δ[2].obj _ := by
    rw [boundary_obj_eq_univ 0 2 (by decide)]; trivial
  obtain ⟨q,_,_,k⟩ := extend hc hz i ∂Δ[2] all (SSet.yonedaEquiv.symm c) p (by
    apply SSet.boundary.hom_ext; intro j
    rw [← Category.assoc,SSet.boundary.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases j
    · erw [pb,r,← SSet.yonedaEquiv_symm_comp]
    · erw [pd,m,← SSet.yonedaEquiv_symm_comp]
    · erw [pa,l,← SSet.yonedaEquiv_symm_comp]) (by
    apply SSet.boundary.hom_ext; intro j
    rw [← Category.assoc,comp_const]
    fin_cases j
    · erw [pb,SSet.yonedaEquiv_symm_comp,t,degConst]
    · erw [pd,SSet.yonedaEquiv_symm_comp,u,degConst]
    · erw [pa,SSet.yonedaEquiv_symm_comp,s,degConst]) (by
    intro n v hv
    have sur : Function.Surjective (stdSimplex.asOrderHom v) := Classical.byContradiction hv
    have e : stdSimplex.asOrderHom v (chooseEnd i 0 (Fin.last _)) = (1 : Fin 3).succAbove i := by
      obtain ⟨j,hj⟩ := sur ((1 : Fin 3).succAbove i)
      fin_cases i
      · exact le_antisymm (((stdSimplex.asOrderHom v).monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)
      · exact le_antisymm (Fin.le_last _) (hj.ge.trans ((stdSimplex.asOrderHom v).monotone (Fin.le_last j)))
    have f : (⟨startAt i v,all _⟩ : Vertex (∂Δ[2] : SSet)) =
        (SSet.boundary.ι 1).app _ (stdSimplex.obj₀Equiv.symm i) := by
      apply Subtype.ext; apply stdSimplex.ext; intro j
      have : j = 0 := by omega
      subst j; exact e
    rw [f,← ConcreteCategory.comp_apply,← NatTrans.comp_app,pd,endsEdge]; exact h)
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (SSet.yonedaEquiv q) ?_ ?_ ?_
  all_goals
    apply SSet.yonedaEquiv.symm.injective
    rwa [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,← SSet.boundary.ι_ι,
      Category.assoc,k]

open MappingUniversal.Square

lemma commute {x y z w : Vertex B} (a : Edge x y) (b : Edge y w)
    (c : Edge x z) (d : Edge z w) (v : pt ⟶ SqC B)
    (s : readSimplex (v ≫ atI 0 _) = a.edge) (t : readSimplex (v ≫ side 1 _) = b.edge)
    (m : readSimplex (v ≫ side 0 _) = c.edge) (n : readSimplex (v ≫ atI 1 _) = d.edge) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let p := readSimplex (tri v 0)
  let q := readSimplex (tri v 1)
  have l : B.δ 2 p = a.edge := by unfold p; rw [readFace,bottom,s]
  have r : B.δ 0 p = b.edge := by unfold p; rw [readFace,right,t]
  have k : B.δ 1 p = B.δ 1 q := by unfold p q; rw [readFace,readFace,seam]
  let e : Edge x w := Edge.mk (B.δ 1 p)
    (by rw [← show B.δ 1 (B.δ 2 p) = B.δ 1 (B.δ 1 p) from δ_comp_δ_apply (i := 1) (j := 1) (by decide) p,l,a.src_eq])
    (by rw [show B.δ 0 (B.δ 1 p) = B.δ 0 (B.δ 0 p) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) p,r,b.tgt_eq])
  exact (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := e) p l r rfl)).trans
    (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := e) q
      (by unfold q; rw [readFace,left,m]) (by unfold q; rw [readFace,top,n]) k.symm)).symm

lemma evalName (f : A ⟶ B) (x : Vertex A) : (evaluate B x).app _ (Named f) = f.app _ x := by
  have e : name f ≫ evaluate B x = SSet.const (f.app _ x) := by
    have h := uncurry_natural_left (name f) (𝟙 (Mapping A B))
    rw [Category.comp_id] at h
    unfold evaluate
    rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,← h,name,uncurry_curry,
      ← SSet.const_comp]
    rfl
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex] at q
  exact q

lemma readName (e : A _⦋1⦌) (f : A ⟶ B) :
    readSimplex (SSet.const (Named (SSet.yonedaEquiv.symm e ≫ f))) = f.app _ e := by
  rw [constName,show toUnit pt = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
    Category.id_comp,readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,
    SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

lemma natIso [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B}
    (h : NaturallyEquivalent f g) :
    Nonempty (mapHomotopyCategory f ≅ mapHomotopyCategory g) := by
  obtain ⟨j⟩ := h
  obtain ⟨a,ha⟩ := representative j.hom
  obtain ⟨p,hp,l,r⟩ := realizeEdge a
  change p ≫ atI 0 _ = SSet.const (Named f) at l
  change p ≫ atI 1 _ = SSet.const (Named g) at r
  let b (x : Vertex A) : Edge (f.app _ x) (g.app _ x) :=
    edgeOf (p ≫ act (evaluate B x)) (by rw [ev,l,const_comp,evalName])
      (by rw [ev,r,const_comp,evalName])
  have be (x : Vertex A) : (b x).edge = (evaluate B x).app _ a.edge := by
    change readSimplex _ = _
    rw [readAct,hp]
  have hi (x : Vertex A) : IsIso (homMk (b x)) := by
    apply (good_iff _).mp
    rw [be]
    apply good_map
    rw [good_iff,ha]
    exact ⟨j.inv,j.hom_inv_id,j.inv_hom_id⟩
  refine ⟨NatIso.ofComponents (fun x => @asIso _ _ _ _ (homMk (b (objEquiv x))) (hi _)) ?_⟩
  intro x y e
  obtain ⟨d,rfl⟩ := representative e
  let k := (pre (SSet.yonedaEquiv.symm d.edge)).app B
  have q (i : Fin 2) : readSimplex ((p ≫ act k) ≫ side i _) =
      (b (chooseEnd i (objEquiv x) (objEquiv y))).edge := by
    rw [side,act,act,Category.assoc,← Functor.map_comp]
    have t : k ≫ atI i B = evaluate B (chooseEnd i (objEquiv x) (objEquiv y)) := by
      rw [← endsEdge d i]; exact eval_pre _ _
    rw [t,readAct,hp,be]
  apply commute (d.map f) (b _) (b _) (d.map g) (p ≫ act k)
  · rw [atI,ev,l,const_comp,preName]; exact readName _ _
  · exact q 1
  · exact q 0
  · rw [atI,ev,r,const_comp,preName]; exact readName _ _

lemma hoInverse [A.Quasicategory] {f g : A ⟶ A} (h : NaturallyEquivalent (f ≫ g) (𝟙 _)) :
    Nonempty (mapHomotopyCategory f ⋙ mapHomotopyCategory g ≅ 𝟭 _) := by
  have m : mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)
  have n : mapHomotopyCategory (𝟙 A) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id A)
  rw [← m,← n]
  exact natIso h

lemma hoFull [A.Quasicategory] {f : A ⟶ A} (h : CategoricalEquivalence f) :
    (mapHomotopyCategory f).Full := by
  obtain ⟨g,l,r⟩ := h
  obtain ⟨p⟩ := hoInverse l
  obtain ⟨q⟩ := hoInverse r
  have := CategoryTheory.Functor.Faithful.of_comp_iso q
  exact CategoryTheory.Functor.Full.of_comp_faithful_iso p

lemma fullLift [A.Quasicategory] {p : A ⟶ B} {k : B ⟶ A}
    (h : CategoricalEquivalence (p ≫ k)) {x y : Vertex A}
    (a : HomotopyCategory.mk (k.app _ (p.app _ x)) ⟶ HomotopyCategory.mk (k.app _ (p.app _ y))) :
    ∃ d : Edge x y, homMk ((d.map p).map k) = a := by
  have := hoFull h
  let F := mapHomotopyCategory (p ≫ k)
  obtain ⟨f,hf⟩ := F.map_surjective (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) a
  obtain ⟨d,rfl⟩ := representative f
  exact ⟨d,hf⟩

lemma reflectId {p : A ⟶ B} {k : B ⟶ A}
    (h : p ≫ k = 𝟙 _) {x : Vertex A} (a : Edge x x)
    (s : homMk ((a.map p).map k) = 𝟙 _) : homMk a = 𝟙 _ := by
  have aux (f : A ⟶ A) (e : f = 𝟙 _) (t : homMk (a.map f) = 𝟙 _) : homMk a = 𝟙 _ := by
    subst f; exact t
  exact aux _ h s

lemma zeroEdge {p : A ⟶ B} {z : Vertex B} (h : p = SSet.const z)
    {x y : Vertex A} (a : Edge x y) : p.app _ a.edge = B.σ 0 z := by
  subst p
  apply SSet.yonedaEquiv.symm.injective
  rw [degConst,← SSet.yonedaEquiv_symm_comp,comp_const]

lemma ess [A.Quasicategory] {f : A ⟶ A} (h : CategoricalEquivalence f) (x : Vertex A) :
    ∃ y : Vertex A, Nonempty (HomotopyCategory.mk (f.app _ y) ≅ HomotopyCategory.mk x) := by
  obtain ⟨g,_,r⟩ := h
  obtain ⟨q⟩ := hoInverse r
  exact ⟨g.app _ x,⟨q.app (HomotopyCategory.mk x)⟩⟩

/-- Suppose e goes from a chosen pushout to a pullback and is invertible on top.
Lift an isomorphism j on the right by the pullback property. On top the lift
factors through e, so transferTriangle for pushouts gives a section g on the right.
Fullness of rotation lifts the other composite to c. Applying transferTriangle
for pullbacks and cancelling on top forces c to be the identity. -/
lemma rightIso [C.Quasicategory] (hc : FiniteComplete C) (hz : Rotation.Zero z)
    (p : Rotation.Arr C ⟶ SqC C) (s : p ≫ sw C = SSet.const z)
    (hp : ∀ x, Pushout (p.app _ x)) (l : p ≫ keep 0 C = 𝟙 _)
    (r : CategoricalEquivalence (p ≫ keep 1 C))
    {x : Vertex (Rotation.Arr C)} {y : Vertex (SqC C)} (t : (sw C).app _ y = z)
    (hy : Pullback y) (e : Edge (p.app _ x) y)
    (u : (sw C).app _ e.edge = C.σ 0 z)
    (he : IsIso (homMk (e.map (keep 0 C)))) : IsIso (homMk (e.map (keep 1 C))) := by
  have h0 : CategoricalEquivalence (p ≫ keep 0 C) := by
    rw [l]
    exact ⟨𝟙 _,by rw [Category.id_comp]; exact ⟨Iso.refl _⟩,
      by rw [Category.id_comp]; exact ⟨Iso.refl _⟩⟩
  have vz (v : Vertex (Rotation.Arr C)) : (sw C).app _ (p.app _ v) = z := by
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,s,constVertex]
  obtain ⟨v,⟨j⟩⟩ := ess r ((keep 1 C).app _ y)
  obtain ⟨b,hb⟩ := representative j.hom
  obtain ⟨d,hd,zd⟩ := liftEdge hc hz (vz v) t hy b
  obtain ⟨a,ha⟩ := fullLift (p := p) (k := keep 0 C) h0 (x := v) (y := x)
    (homMk (d.map (keep 0 C)) ≫ inv (homMk (e.map (keep 0 C))))
  have q := transferTriangle hc hz 0 (hp v) (a.map p) e d (zeroEdge s a) u zd
    (by rw [ha,Category.assoc,IsIso.inv_hom_id,Category.comp_id])
  have k := congrArg (mapHomotopyCategory (keep 1 C)).map q
  rw [Functor.map_comp,mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk,hd] at k
  replace k := k.trans hb
  let g := j.inv ≫ homMk ((a.map p).map (keep 1 C))
  have gk : g ≫ homMk (e.map (keep 1 C)) = 𝟙 _ := by
    unfold g; erw [Category.assoc,k,j.inv_hom_id]
  obtain ⟨c,hc'⟩ := fullLift (p := p) (k := keep 1 C) r (x := x) (y := x)
    (homMk (e.map (keep 1 C)) ≫ g)
  have w := transferTriangle hc hz 1 hy (c.map p) e e (zeroEdge s c) u u
    (by rw [hc',Category.assoc,gk,Category.comp_id])
  have m := congrArg (mapHomotopyCategory (keep 0 C)).map w
  rw [Functor.map_comp,mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at m
  have ci := reflectId l c ((cancel_mono (homMk (e.map (keep 0 C)))).mp
    (m.trans (Category.id_comp _).symm))
  refine ⟨g,?_,gk⟩
  erw [← hc',← mapHomotopyCategory_map_homMk,← mapHomotopyCategory_map_homMk,
    ci,CategoryTheory.Functor.map_id]
  exact rfl

lemma edgeEnd (e : T ⟶ Rotation.Arr A) (i : Fin 2) :
    (Mapping T A).δ i.rev (simpOf e) = Named (e ≫ atI i A) := by
  have h : SSet.yonedaEquiv.symm (simpOf e) = Family.turn e := by
    rw [← turnTurn (SSet.yonedaEquiv.symm (simpOf e))]
    exact congrArg Family.turn ((Pointwise.flip T A 1).apply_symm_apply e)
  have k : stdSimplex.δ i.rev = SSet.const.{u} (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,h,k,const_comp,Family.turnAt,yonedaEquiv_symm_zero]
  rfl

lemma natural [A.Quasicategory] (e : T ⟶ Rotation.Arr A)
    (h : ∀ x : Vertex T, Good (readSimplex (SSet.const (e.app _ x)))) :
    NaturallyEquivalent (e ≫ atI 0 _) (e ≫ atI 1 _) := by
  let d := Edge.mk (simpOf e) (edgeEnd e 0) (edgeEnd e 1)
  have hd : Good (simpOf e) := Pointwise.detect _ (by
    intro j
    rw [simpOf,eval_flip]; exact h j)
  have : IsIso (homMk d) := (good_iff d).mp hd
  exact ⟨asIso (homMk d)⟩

lemma component (d : T ⟶ Rotation.Arr A) (x : Vertex T) (p : A ⟶ B) {f : T ⟶ B}
    (h : d ≫ act p = still f) :
    p.app _ (readSimplex (SSet.const (d.app _ x))) = B.σ 0 (f.app _ x) := by
  rw [← readAct,← const_comp,Category.assoc,h,stillPre,const_comp,still,comp_const]
  exact readIdent _

/-- Compare the chosen pushout of each fiber arrow with its defining pullback
by a coherent map over the identity of the fiber arrow. The right sides form
the counit, which is an equivalence by pointwise detection. -/
theorem counit [C.Quasicategory] (hc : FiniteComplete C) (hz : Rotation.Zero z)
    {R F : Rotation.Arr C ⟶ Rotation.Arr C}
    (hr : CofiberRotation z R) (hf : FiberRotation z F) (er : CategoricalEquivalence R) :
    NaturallyEquivalent (F ≫ R) (𝟙 _) := by
  obtain ⟨p,l,s,r,hp⟩ := hr
  obtain ⟨q,m,t,n,hq⟩ := hf
  change p ≫ keep 0 C = 𝟙 _ at l
  change p ≫ sw C = SSet.const z at s
  change p ≫ keep 1 C = R at r
  change q ≫ keep 1 C = 𝟙 _ at m
  change q ≫ sw C = SSet.const z at t
  change q ≫ keep 0 C = F at n
  obtain ⟨d,u,v,a,b⟩ := arrow hc hz 0 (F ≫ p) q
    (by rw [Category.assoc,s,comp_const]) t (fun x => hp (F.app _ x))
    (still F) (by rw [stillEnd,Category.assoc,l,Category.comp_id]) (by rw [stillEnd,n])
  have k := natural (d ≫ act (keep 1 C)) (by
    intro x
    let w := SSet.const (X := pt) x ≫ d
    let e : Edge (p.app _ (F.app _ x)) (q.app _ x) :=
      edgeOf w (by unfold w; rw [Category.assoc,u,const_comp]; rfl)
        (by unfold w; rw [Category.assoc,v,const_comp])
    have ee : e.edge = readSimplex (SSet.const (d.app _ x)) := by
      change readSimplex w = _
      unfold w; rw [const_comp]
    have h1 : (sw C).app _ (q.app _ x) = z := by
      rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,t,constVertex]
    have h2 : (sw C).app _ e.edge = C.σ 0 z := by
      rw [ee,component d x _ b,constVertex]
    have h3 : IsIso (homMk (e.map (keep 0 C))) := by
      apply (good_iff _).mp
      change Good ((keep 0 C).app _ e.edge)
      rw [ee,component d x _ a]
      exact goodConstant _ _
    have h4 := (good_iff _).mpr (rightIso hc hz p s hp l (by rw [r]; exact er) h1 (hq x) e h2 h3)
    change Good ((keep 1 C).app _ e.edge) at h4
    rw [ee,← readAct,const_comp] at h4
    exact h4)
  rw [atI,atI,ev,ev,u,v,Category.assoc,r,m] at k
  exact k

end Inverse

theorem rotationInverse {C : SSet.{u}} [C.Quasicategory] (hc : FiniteComplete C)
    (z : Vertex C) (hz : Rotation.Zero z) (S : C ⟶ C) (_hs : Suspension z S)
    (_es : CategoricalEquivalence S) (R F : Rotation.Arr C ⟶ Rotation.Arr C)
    (hr : CofiberRotation z R) (hf : FiberRotation z F) (er : CategoricalEquivalence R) :
    NaturallyEquivalent (F ≫ R) (𝟙 _) :=
  Inverse.counit hc hz hr hf er

end GeoVolumeTwo.MotRotation
