import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionTensor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsCells
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInversionTensor
open Mot Mot.Extension MotYonedaFree MotYonedaFree.Transport MotCategories.Arrows
open MotRelationsCells.Families (evaluate_named)
namespace Operations
variable {A B C : SSet.{v}}

lemma rev {a b : A ⟶ B} (h : NaturallyEquivalent a b) : NaturallyEquivalent b a :=
  ⟨h.some.symm⟩

lemma chain {a b c : A ⟶ B} (h : NaturallyEquivalent a b) (k : NaturallyEquivalent b c) :
    NaturallyEquivalent a c := ⟨h.some ≪≫ k.some⟩

lemma before (f : A ⟶ B) {a b : B ⟶ C} (h : NaturallyEquivalent a b) :
    NaturallyEquivalent (f ≫ a) (f ≫ b) := by
  simpa only [Category.comp_id] using whisker h f (𝟙 C)

lemma after {a b : A ⟶ B} (h : NaturallyEquivalent a b) (g : B ⟶ C) :
    NaturallyEquivalent (a ≫ g) (b ≫ g) := by
  simpa only [Category.id_comp] using whisker h (𝟙 A) g

lemma point {a b : A ⟶ B} (h : NaturallyEquivalent a b) (x : Vertex A) :
    Inverse.Same (a.app _ x) (b.app _ x) := by
  have e := transportIso (MappingCore.evaluate B x) h
  rwa [evaluate_named,evaluate_named] at e

lemma constPair {x y : Vertex B} (h : Inverse.Same x y) :
    NaturallyEquivalent (SSet.const (X := A) x) (SSet.const y) := by
  have e := transportIso (diagonal A B) h
  rwa [MotMappingCore.diagonalNamed,MotMappingCore.diagonalNamed] at e

lemma oneSide {a b : A ⟶ B} (h : NaturallyEquivalent a b) (g : A ⟶ C) :
    NaturallyEquivalent (lift a g) (lift b g) := by
  let p := curry (lift (uncurry (𝟙 (Mapping A B))) (fst A (Mapping A B) ≫ g))
  have eq (f : A ⟶ B) : p.app _ (Named f) = Named (lift f g) := by
    have w : name f ≫ p = name (lift f g) := by
      apply uncurry_injective
      unfold p
      rw [uncurry_natural_left,uncurry_curry,comp_lift,← uncurry_natural_left,
        Category.comp_id,name,name,uncurry_curry,uncurry_curry]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) PUnit.unit
  have e := transportIso p h
  rwa [eq,eq] at e

lemma joint {a b : A ⟶ B} {c d : A ⟶ C} (h : NaturallyEquivalent a b)
    (k : NaturallyEquivalent c d) : NaturallyEquivalent (lift a c) (lift b d) :=
  chain (oneSide h c) (after (oneSide k b) (lift (snd C B) (fst C B)))

open MotDay.Operations (entry collect)
variable {F G : SM.{u}}

lemma existsPair (F : SM.{u}) :
    ∃ s : base F ⊗ base F ⟶ value F.val 2,
    NaturallyEquivalent (s ≫ Mot.projection F.val 2 0) (fst _ _) ∧
    NaturallyEquivalent (s ≫ Mot.projection F.val 2 1) (snd _ _) := by
  obtain ⟨b,_,h⟩ := F.property 2
  let p := collect ![fst (base F) (base F),snd (base F) (base F)]
  have k (i : Fin 2) := before p (after h (entry _ 2 i))
  exact ⟨p ≫ b,k 0,k 1⟩

/-- Two maps into the binary fiber agree up to natural equivalence if
their coordinates do. Combine the two isomorphisms before applying
the inverse to the Segal comparison. -/
lemma cancelPair {X Y Z : SSet.{v}} {p : Y ⟶ power Z 2} (hp : CategoricalEquivalence p)
    {w z : X ⟶ Y}
    (l : NaturallyEquivalent (w ≫ p ≫ entry Z 2 0) (z ≫ p ≫ entry Z 2 0))
    (r : NaturallyEquivalent (w ≫ p ≫ entry Z 2 1) (z ≫ p ≫ entry Z 2 1)) :
    NaturallyEquivalent w z := by
  obtain ⟨i,h,_⟩ := hp
  let q := collect ![fst Z Z,snd Z Z]
  have eq (v : X ⟶ Y) :
      lift (v ≫ p ≫ entry Z 2 0) (v ≫ p ≫ entry Z 2 1) ≫ q = v ≫ p := by
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    funext a
    fin_cases a <;> rfl
  have e := after (joint l r) q
  rw [eq w,eq z] at e
  have qw := before w h
  have qz := before z h
  rw [Category.comp_id] at qw qz
  have d := after e i
  rw [Category.assoc,Category.assoc] at d
  exact chain (rev qw) (chain d qz)

lemma recover {X Y Z : SSet.{v}} {p : Y ⟶ power Z 2} (hp : CategoricalEquivalence p)
    (g : Y ⟶ Z) {m : Z ⊗ Z ⟶ Z} (s : Z ⊗ Z ⟶ Y)
    (l : NaturallyEquivalent (s ≫ p ≫ entry Z 2 0) (fst _ _))
    (r : NaturallyEquivalent (s ≫ p ≫ entry Z 2 1) (snd _ _))
    (t : NaturallyEquivalent (s ≫ g) m)
    (w : X ⟶ Y) {a b : X ⟶ Z}
    (ha : NaturallyEquivalent (w ≫ p ≫ entry Z 2 0) a)
    (hb : NaturallyEquivalent (w ≫ p ≫ entry Z 2 1) b) :
    NaturallyEquivalent (w ≫ g) (lift a b ≫ m) := by
  have l1 := before (lift a b) l
  have r1 := before (lift a b) r
  rw [lift_fst] at l1
  rw [lift_snd] at r1
  rw [← Category.assoc (lift a b) s] at l1 r1
  have q := cancelPair hp (w := w) (z := lift a b ≫ s) (chain ha (rev l1)) (chain hb (rev r1))
  have d := after q g
  rw [Category.assoc (lift a b)] at d
  exact chain d (before (lift a b) t)

lemma fromPair {m : base F ⊗ base F ⟶ base F} (hm : Day.Tensor F m)
    {X : SSet.{u+1}} (w : X ⟶ value F.val 2) {a b : X ⟶ base F}
    (ha : NaturallyEquivalent (w ≫ Mot.projection F.val 2 0) a)
    (hb : NaturallyEquivalent (w ≫ Mot.projection F.val 2 1) b) :
    NaturallyEquivalent (w ≫ Monoidal.fold F.val) (lift a b ≫ m) := by
  obtain ⟨s,l,r,t⟩ := hm
  exact recover (F.property 2) (Monoidal.fold F.val) (m := m) s l r t w ha hb

section Square
variable {J D : SSet.{v}} {x y : Vertex J} {f g : J ⟶ D}

def vertical (a : Edge (Named f) (Named g)) (x : Vertex J) :
    Edge (f.app _ x) (g.app _ x) :=
  ⟨(a.map (MappingCore.evaluate D x)).edge,
    (a.map (MappingCore.evaluate D x)).src_eq.trans (evaluate_named f x),
    (a.map (MappingCore.evaluate D x)).tgt_eq.trans (evaluate_named g x)⟩

def evalPair (J D : SSet.{v}) := uncurry (𝟙 (Mapping J D))

lemma horiz (f : J ⟶ D) (b : J _⦋1⦌) :
    (evalPair J D).app (op ⦋1⦌) (b,(Mapping J D).σ 0 (Named f)) = f.app _ b := by
  have e : (ρ_ J).inv ≫ (J ◁ name f) ≫ evalPair J D = f := by
    rw [evalPair,← uncurry_natural_left,Category.comp_id,name,uncurry_curry,
      Iso.inv_hom_id_assoc]
  have k : (Mapping J D).σ 0 (Named f) = (name f).app (op ⦋1⦌) PUnit.unit :=
    (σ_naturality_apply (n := 0) (name f) 0 PUnit.unit).symm
  rw [k]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌)) b

lemma vert (a : Edge (Named f) (Named g)) (x : Vertex J) :
    (evalPair J D).app (op ⦋1⦌) (J.σ 0 x,a.edge) = (vertical a x).edge := by
  have k : J.σ 0 x = (SSet.const (X := 𝟙_ SSet) x).app (op ⦋1⦌) PUnit.unit := by
    simpa using! (σ_naturality_apply (n := 0) (SSet.const (X := 𝟙_ SSet) x) 0 PUnit.unit).symm
  rw [k]
  rfl

lemma vertexEval (f : J ⟶ D) (x : Vertex J) :
    (evalPair J D).app (op ⦋0⦌) (x,Named f) = f.app _ x := by
  have k : (SSet.const (X := 𝟙_ SSet) x).app (op ⦋0⦌) PUnit.unit = x := by simp
  exact (congrArg (fun t => (evalPair J D).app (op ⦋0⦌) (t,Named f)) k.symm).trans (evaluate_named f x)

/-- Evaluate both triangulations of the square on the same diagonal.
The degenerate edges keep one of the two coordinates fixed. -/
lemma naturality (a : Edge (Named f) (Named g)) (b : Edge x y) :
    ∃ d : Edge (f.app _ x) (g.app _ y),
      Nonempty ((b.map f).CompStruct (vertical a y) d) ∧
      Nonempty ((vertical a x).CompStruct (b.map g) d) := by
  let q : Edge (X := J ⊗ Mapping J D) (x,Named f) (y,Named g) :=
    ⟨(b.edge,a.edge),Prod.ext b.src_eq a.src_eq,Prod.ext b.tgt_eq a.tgt_eq⟩
  let d : Edge (f.app _ x) (g.app _ y) :=
    ⟨(q.map (evalPair J D)).edge,(q.map (evalPair J D)).src_eq.trans (vertexEval f x),
      (q.map (evalPair J D)).tgt_eq.trans (vertexEval g y)⟩
  have face (i : Fin 3) (s : J _⦋2⦌) (t : Mapping J D _⦋2⦌) :
      D.δ i ((evalPair J D).app _ (s,t)) =
      (evalPair J D).app _ (J.δ i s,(Mapping J D).δ i t) :=
    (δ_naturality_apply (evalPair J D) i (s,t)).symm
  let l := Edge.CompStruct.compId b
  let r := Edge.CompStruct.idComp a
  let m := Edge.CompStruct.idComp b
  let n := Edge.CompStruct.compId a
  refine ⟨d,⟨Edge.CompStruct.mk ((evalPair J D).app _ (l.simplex,r.simplex)) ?_ ?_ ?_⟩,
    ⟨Edge.CompStruct.mk ((evalPair J D).app _ (m.simplex,n.simplex)) ?_ ?_ ?_⟩⟩
  · rw [face,l.d₂,r.d₂]; exact horiz f b.edge
  · rw [face,l.d₀,r.d₀]; exact vert a y
  · rw [face,l.d₁,r.d₁]; rfl
  · rw [face,m.d₂,n.d₂]; exact vert a x
  · rw [face,m.d₀,n.d₀]; exact horiz g b.edge
  · rw [face,m.d₁,n.d₁]; rfl
end Square

abbrev Ar (n : ℕ) : PointedArity.{u+2} := ⟨n⟩

def opMap (F : SM.{u}) {i j : ℕ} (p : Ar.{u} i ⟶ Ar.{u} j) :
    value F.val i ⟶ value F.val j :=
  edgeMap ((nerve.edgeMk p).map F.val)

lemma compOp (F : SM.{u}) {i j k : ℕ} (p : Ar.{u} i ⟶ Ar.{u} j)
    (q : Ar.{u} j ⟶ Ar.{u} k) (r : Ar.{u} i ⟶ Ar.{u} k) (h : p ≫ q = r) :
    NaturallyEquivalent (opMap F p ≫ opMap F q) (opMap F r) :=
  edgeMap_comp (((nerve.nonempty_compStruct_iff p q r).mpr h).some.map F.val)

open MotRelationsCells.Transport (rawEdge raw_src raw_tgt)

lemma atZero {T X : SSet.{v}} (x : Vertex X) (t : Vertex T) :
    (SSet.const x).app _ t = x := by simp

def unpack (a : Vertex (strong F G)) : Edge (Named F.val) (Named G.val) :=
  ⟨rawEdge a.val.2,(raw_src _).trans ((congrArg Prod.fst a.property).symm.trans (atZero _ a.val.1)),
    (raw_tgt _).trans ((congrArg Prod.snd a.property).symm.trans (atZero _ a.val.1))⟩

def component (a : Vertex (strong F G)) (i : ℕ) : value F.val i ⟶ value G.val i :=
  edgeMap (vertical (unpack a) (nerveEquiv.symm (Ar i)))

lemma atOne {a : Vertex (strong F G)} {f : base F ⟶ base G} (ha : Underlying a f) :
    component a 1 = f := by
  change Monoidal.Realizes (SSet.yonedaEquiv (unname a.val.2 ≫ Monoidal.ev)) f at ha
  rw [SSet.yonedaEquiv_comp] at ha
  obtain ⟨_,_,rfl⟩ := ha
  rfl

lemma square {a : Vertex (strong F G)} {f : base F ⟶ base G} (ha : Underlying a f)
    {i : ℕ} (p : Ar.{u} i ⟶ Ar.{u} 1) :
    NaturallyEquivalent (component a i ≫ opMap G p) (opMap F p ≫ f) := by
  rw [← atOne ha]
  obtain ⟨_,⟨s⟩,⟨t⟩⟩ := naturality (unpack a) (nerve.edgeMk p)
  exact chain (edgeMap_comp t) (rev (edgeMap_comp s))

def fold : Ar.{u} 2 ⟶ Ar.{u} 1 := fun _ => some 0

lemma preComp {X Y Z W : SSet.{v}} (w : X ⟶ Y) {p : Y ⟶ Z} {q : Z ⟶ W} {r : Y ⟶ W}
    (h : NaturallyEquivalent (p ≫ q) r) :
    NaturallyEquivalent ((w ≫ p) ≫ q) (w ≫ r) := by
  rw [Category.assoc]
  exact before w h

lemma product {a : Vertex (strong F G)} {f : base F ⟶ base G} (ha : Underlying a f)
    {n : base G ⊗ base G ⟶ base G} (hn : Day.Tensor G n)
    {X : SSet.{u+1}} (w : X ⟶ value F.val 2) {b c : X ⟶ base F}
    (hb : NaturallyEquivalent (w ≫ Mot.projection F.val 2 0) b)
    (hc : NaturallyEquivalent (w ≫ Mot.projection F.val 2 1) c) :
    NaturallyEquivalent (w ≫ Monoidal.fold F.val ≫ f) (lift (b ≫ f) (c ≫ f) ≫ n) := by
    have l := after hb f
    have r := after hc f
    rw [Category.assoc] at l r
    have k := fromPair hn (w ≫ component a 2)
      (chain (preComp w (square ha (inert 2 0))) l)
      (chain (preComp w (square ha (inert 2 1))) r)
    exact chain (rev (preComp w (square ha fold.{u}))) k

end Operations
open Operations

theorem preserves_conditional : Expected.preserves.{u} := by
  intro F G a f ha x hx
  obtain ⟨y,e,⟨z,hz⟩,w,hx,hy,he⟩ := hx
  have send {i : ℕ} (p : Ar.{u} i ⟶ Ar.{u} 1) (t : Vertex (value F.val i))
      {b : Vertex (base F)} (h : Inverse.Same ((opMap F p).app _ t) b) :
      Inverse.Same ((opMap G p).app _ ((Operations.component a i).app _ t)) (f.app _ b) :=
    ⟨(point (square ha p) t).some ≪≫ (transportIso f h).some⟩
  exact ⟨f.app _ y,f.app _ e,⟨(Operations.component a 0).app _ z,send (i := 0) (fun _ => none) z hz⟩,
    (Operations.component a 2).app _ w,send (inert 2 0) w hx,send (inert 2 1) w hy,
    send Operations.fold.{u} w he⟩

theorem comparison_conditional : Expected.comparison.{u} := by
  intro F G a f ha m n hm hn x
  obtain ⟨s,l,r,h⟩ := hm
  have e := chain (rev (product ha hn s l r)) (after h f)
  have k := before (lift (𝟙 (base F)) (SSet.const x)) e
  rw [← Category.assoc _ (lift _ _)] at k
  simp only [comp_lift,lift_fst_assoc,lift_snd_assoc,Category.id_comp,SSet.const_comp] at k
  unfold R
  rw [← Category.assoc f,comp_lift,Category.comp_id,SSet.comp_const]
  exact k

namespace Operations
variable {F : SM.{u}} {m : base F ⊗ base F ⟶ base F}
  {X : SSet.{u+1}}

lemma reflNat {A B : SSet.{v}} (f : A ⟶ B) : NaturallyEquivalent f f := ⟨Iso.refl _⟩

/-- Factor an operation through a binary partition. The two inert
composites identify its inputs and the fold identifies its output. -/
lemma splitFold (hm : Day.Tensor F m) {i : ℕ} (w : X ⟶ value F.val i)
    (p : Ar.{u} i ⟶ Ar.{u} 2) (r s t : Ar.{u} i ⟶ Ar.{u} 1)
    (hr : p ≫ inert 2 0 = r) (hs : p ≫ inert 2 1 = s) (ht : p ≫ fold.{u} = t)
    {a b : X ⟶ base F}
    (ha : NaturallyEquivalent (w ≫ opMap F r) a)
    (hb : NaturallyEquivalent (w ≫ opMap F s) b) :
    NaturallyEquivalent (w ≫ opMap F t) (lift a b ≫ m) :=
  chain (rev (preComp w (compOp F p fold.{u} t ht)))
    (fromPair hm (w ≫ opMap F p)
      (chain (preComp w (compOp F p _ r hr)) ha)
      (chain (preComp w (compOp F p _ s hs)) hb))

lemma symmetry (hm : Day.Tensor F m) (x : Vertex (base F)) :
    NaturallyEquivalent (R m x) (lift (SSet.const x) (𝟙 _) ≫ m) := by
  obtain ⟨w,h,k⟩ := existsPair F
  have l := fromPair hm w h k
  rw [lift_fst_snd,Category.id_comp] at l
  have s := splitFold hm w ![some 1,some 0] (inert 2 1) (inert 2 0) fold.{u}
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl) k h
  have e := before (lift (𝟙 (base F)) (SSet.const x)) (chain (rev l) s)
  rw [← Category.assoc,comp_lift,lift_snd,lift_fst] at e
  exact e

lemma triple (F : SM.{u}) (a b c : X ⟶ base F) :
    ∃ w : X ⟶ value F.val 3,
      NaturallyEquivalent (w ≫ opMap F (inert 3 0)) a ∧
      NaturallyEquivalent (w ≫ opMap F (inert 3 1)) b ∧
      NaturallyEquivalent (w ≫ opMap F (inert 3 2)) c := by
  obtain ⟨i,_,h⟩ := F.property 3
  let p := MotDay.Operations.collect ![a,b,c]
  have k (j : Fin 3) := before p (after h (MotDay.Operations.entry _ 3 j))
  exact ⟨p ≫ i,k 0,k 1,k 2⟩

set_option maxHeartbeats 650000 in
lemma assoc (hm : Day.Tensor F m) (a b c : X ⟶ base F) :
    NaturallyEquivalent (lift a (lift b c ≫ m) ≫ m) (lift (lift a b ≫ m) c ≫ m) := by
  obtain ⟨w,h₀,h₁,h₂⟩ := triple F a b c
  let ab : Ar.{u} 3 ⟶ Ar.{u} 1 := ![some 0,some 0,none]
  let bc : Ar.{u} 3 ⟶ Ar.{u} 1 := ![none,some 0,some 0]
  let all : Ar.{u} 3 ⟶ Ar.{u} 1 := fun _ => some 0
  have l := splitFold hm w ![some 0,some 1,none] (inert 3 0) (inert 3 1) ab
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl) h₀ h₁
  have r := splitFold hm w ![none,some 0,some 1] (inert 3 1) (inert 3 2) bc
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl) h₁ h₂
  -- Both parenthesizations compute the action of the same ternary fold.
  have left := splitFold hm w ![some 0,some 0,some 1] ab (inert 3 2) all
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl) l h₂
  have right := splitFold hm w ![some 0,some 1,some 1] (inert 3 0) bc all
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl) h₀ r
  exact chain (rev right) left
end Operations

theorem tensor_conditional : Expected.tensor.{u} := by
  intro F m hm
  refine ⟨⟨⟨𝟙 _,reflNat _,reflNat _⟩,?_⟩,Operations.symmetry hm⟩
  simp only [Category.comp_id]
  exact fromPair hm (𝟙 _) (reflNat _) (reflNat _)

theorem closure_conditional : Expected.closure.{u} := by
  intro F G a f ha n hn b c
  -- Use a binary lift in F without choosing a tensor there.
  obtain ⟨w,l,r⟩ := existsPair F
  let z : Vertex (base F ⊗ base F) := (b,c)
  let d := (w ≫ Monoidal.fold F.val).app (op ⦋0⦌) z
  refine ⟨d,?_⟩
  have h := before (SSet.const (X := base G) (Y := base F ⊗ base F) z)
    (product ha hn w l r)
  rw [← Category.assoc _ (lift _ _),comp_lift,SSet.const_comp,SSet.const_comp,
    SSet.const_comp] at h
  have e : NaturallyEquivalent (SSet.const (X := base G) (f.app _ d))
      (lift (SSet.const (f.app _ b)) (SSet.const (f.app _ c)) ≫ n) := h
  refine chain (after (joint (reflNat (𝟙 (base G))) e) n) ?_
  unfold R
  rw [← Category.assoc _ (lift (𝟙 _) _),comp_lift,Category.comp_id,SSet.comp_const]
  exact Operations.assoc hn _ _ _

end GeoVolumeTwo.MotInversionTensor

universe v8_closure_6f2a2f6f32767ed5_u0
theorem _root_.«GeoVolumeTwo».«MotInversionTensor».«closure» : _root_.«GeoVolumeTwo».«MotInversionTensor».«Expected».«closure».{v8_closure_6f2a2f6f32767ed5_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversionTensor».«closure_conditional».{v8_closure_6f2a2f6f32767ed5_u0}
theorem _root_.«GeoVolumeTwo».«MotInversionTensor».«comparison» : _root_.«GeoVolumeTwo».«MotInversionTensor».«Expected».«comparison».{v8_closure_6f2a2f6f32767ed5_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversionTensor».«comparison_conditional».{v8_closure_6f2a2f6f32767ed5_u0}
theorem _root_.«GeoVolumeTwo».«MotInversionTensor».«preserves» : _root_.«GeoVolumeTwo».«MotInversionTensor».«Expected».«preserves».{v8_closure_6f2a2f6f32767ed5_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversionTensor».«preserves_conditional».{v8_closure_6f2a2f6f32767ed5_u0}
theorem _root_.«GeoVolumeTwo».«MotInversionTensor».«tensor» : _root_.«GeoVolumeTwo».«MotInversionTensor».«Expected».«tensor».{v8_closure_6f2a2f6f32767ed5_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversionTensor».«tensor_conditional».{v8_closure_6f2a2f6f32767ed5_u0}
