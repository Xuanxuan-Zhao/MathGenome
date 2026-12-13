import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotationRows
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationSquares

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRotation.Rows
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Rotation
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.MotMappingCore
open MappingUniversal Border CartesianMonoidalCategory SSet
open Pointwise
open Pointwise.Comparison MappingUniversal.Square Family SSet.HomotopyCategory
variable {A B C J : SSet.{u}} {i : Fin 2}

abbrev G (e : pt ⟶ Rotation.Arr C) := Good (readSimplex e)
abbrev E (i : Fin 2) (e : pt ⟶ SqC C) := ExactAt i (e.app _ PUnit.unit)

lemma mapG {e : pt ⟶ Rotation.Arr C} (h : G e) (p : C ⟶ B) : G (e ≫ act p) := by
  unfold G
  rw [readAct]
  exact good_map p h

lemma stillG (a : pt ⟶ C) : G (still a) := by
  rw [readConst a]
  unfold still G
  rw [comp_const,show curry (SSet.const (a.app _ PUnit.unit)) = ident (a.app _ PUnit.unit) from rfl,readIdent]
  exact goodConstant _ _

lemma detectG [C.Quasicategory] (e : pt ⟶ SqC C)
    (h : ∀ j, G (e ≫ side j C)) : G e := by
  apply Pointwise.detect
  intro j
  obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  specialize h j
  unfold G side at h
  rw [readAct] at h
  exact h

open private dd201 dd202 dd212 from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

lemma triG (v : pt ⟶ Mapping Δ[2] C) (i : Fin 2) (h : G (v ≫ face i C)) :
    G (v ≫ edgeRestriction _ 1) ↔ G (v ≫ face i.rev C) := by
  let t := readSimplex v
  let a := Edge.mk' (C.δ 2 t)
  let b := Edge.mk (C.δ 0 t) (dd202 t).symm rfl
  let c := Edge.mk (C.δ 1 t) (dd212 t).symm (dd201 t)
  have eq := homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) (e₀₂ := c) t rfl rfl rfl)
  have l : G (v ≫ edgeRestriction _ 2) ↔ IsIso (homMk a) := by
    unfold G; rw [← readFace]; exact good_iff a
  have r : G (v ≫ edgeRestriction _ 0) ↔ IsIso (homMk b) := by
    unfold G; rw [← readFace]; exact good_iff b
  have m : G (v ≫ edgeRestriction _ 1) ↔ IsIso (homMk c) := by
    unfold G; rw [← readFace]; exact good_iff c
  rw [m,← eq]
  fin_cases i
  · have := l.mp h
    exact (isIso_comp_left_iff _ _).trans r.symm
  · have := r.mp h
    exact (isIso_comp_right_iff _ _).trans l.symm


lemma actComp (e : pt ⟶ Rotation.Arr A) (p : A ⟶ B) (q : B ⟶ C) :
    (e ≫ act p) ≫ act q = e ≫ act (p ≫ q) := by
  rw [act,act,act,Functor.map_comp,Category.assoc]

lemma squareG (e : pt ⟶ SqC C) (h : G e) :
    G (e ≫ atI 0 _) ↔ G (e ≫ atI 1 _) := by
  have l : G (tri e 1 ≫ face 0 C) := (left e).symm ▸ mapG h (atI 0 C)
  have r : G (tri e 0 ≫ face 1 C) := (right e).symm ▸ mapG h (atI 1 C)
  rw [← triBase,← triBase 1]
  exact (triG _ 1 r).symm.trans (by rw [seam]; exact triG _ 0 l)

lemma nameConst (x : Vertex A) :
    name (SSet.const (X := Δ[1]) x) = ident x := by
  rw [name,comp_const]; rfl

lemma nameAct (f : Δ[1] ⟶ A) (p : A ⟶ B) :
    name f ≫ act p = name (f ≫ p) := by
  rw [name,act,← curry_natural_right,Category.assoc]; rfl

lemma goodName [A.Quasicategory] (f : Δ[1] ⟶ A) : G (name f) ↔ Invertible f := by
  constructor
  · intro h
    let a := name f
    obtain ⟨w,l,r⟩ := Square.glue (deg 1 a) (deg 1 a) rfl
    have s : w ≫ atI 0 _ = a := by rw [← triBase,l]; exact degId 1 a 2 (by decide)
    let x : Vertex A := (a ≫ atI 1 _).app _ PUnit.unit
    have t : w ≫ atI 1 _ = name (SSet.const x) := by
      rw [← triBase,r,degStill,readConst (a ≫ atI 1 _),still,comp_const,nameConst]; rfl
    have g : G w := by
      apply detectG
      intro j
      rw [← triSide]
      fin_cases j
      · change G (tri w 1 ≫ face 0 A)
        rw [r,show deg 1 a ≫ face 0 A = a from degId 1 a 2 (by decide)]
        exact h
      · change G (tri w 0 ≫ face 1 A)
        rw [l,degStill]
        exact stillG _
    let e := edgeOf w (s.trans (readConst a)) (t.trans (readConst _))
    have : IsIso (homMk e) := (good_iff e).mp g
    have iso := asIso (homMk e)
    exact ⟨x,⟨iso⟩⟩
  · rintro ⟨x,⟨v⟩⟩
    obtain ⟨e,he⟩ := representative v.hom
    obtain ⟨w,l,s,t⟩ := realizeEdge e
    have g : G w := by
      rw [G,l,good_iff,he]; exact v.isIso_hom
    have a := squareG w g
    rw [s,t] at a
    change G (SSet.const (Named f)) ↔ G (SSet.const (Named (SSet.const x))) at a
    rw [Named,Named,← readConst,← readConst,nameConst] at a
    apply a.mpr
    rw [G,readIdent]
    exact goodConstant _ _

lemma asName (a : pt ⟶ Rotation.Arr C) : ∃ f, name f = a := by
  exact ⟨_,show name ((ρ_ _).inv ≫ uncurry a) = a by rw [name,Iso.hom_inv_id_assoc,curry_uncurry]⟩

lemma reflectG [A.Quasicategory] {p : A ⟶ A} (hp : CategoricalEquivalence p)
    (a : pt ⟶ Rotation.Arr A) (h : G (a ≫ act p)) : G a := by
  obtain ⟨f,rfl⟩ := asName a
  rw [nameAct,goodName,invReflect hp] at h
  exact (goodName f).mpr h


lemma preDetect [C.Quasicategory] {j k : Δ[1] ⟶ J}
    (p : IsPushout (stdSimplex.δ i.rev) (stdSimplex.δ i.rev) j k)
    (d : pt ⟶ Rotation.Arr (Mapping J C))
    (h : G (d ≫ act ((pre j).app C))) (g : G (d ≫ act ((pre k).app C))) : G d := by
  apply Pointwise.detect
  intro x
  have part (a : Δ[1] ⟶ J) (u : G (d ≫ act ((pre a).app C))) (v : Vertex (Δ[1] : SSet.{u})) :
      Good ((MappingCore.evaluate C (a.app _ v)).app _ (readSimplex d)) := by
    rw [← Pointwise.eval_pre,NatTrans.comp_app,ConcreteCategory.comp_apply,← readAct]
    exact good_map _ u
  have s := p.map ((CategoryTheory.evaluation _ _).obj (Opposite.op ⦋0⦌))
  rcases Limits.Types.eq_or_eq_of_isPushout s x with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · exact part j h v
  · exact part k g v

/- A family of exact squares computes its tips by applying the universal
cone construction to its corners. Evaluate that construction on an
equivalence of diagrams on the two-edge horn. -/
lemma cubeG [C.Quasicategory] (hc : FiniteComplete C)
    (i : Fin 2) (w : pt ⟶ Rotation.Arr (SqC C))
    (a : G (w ≫ act (atI i _))) (b : G (w ≫ act (side i C)))
    (h : ∀ j, E i (w ≫ atI j _)) :
    G (w ≫ act (tipAt i.rev C)) := by
  obtain ⟨f,rfl⟩ := asName w
  rw [nameAct] at a b ⊢
  obtain ⟨J,hJ,j,k,d,l,r,p⟩ := cornerDiagram _ _ i (meet i f).symm
  have g : G (name d) := preDetect p _ (by rw [nameAct,l]; exact a) (by rw [nameAct,r]; exact b)
  obtain ⟨s,u,v,_,hs⟩ := squareAsCones hc hJ p f d l r
  obtain ⟨t,e,ht⟩ := finiteFamily hc hJ i (𝟙 (Mapping J C))
  have hh (x : Vertex (Δ[1] : SSet.{u})) : ExactAt i (f.app _ x) := by
    obtain ⟨x,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    specialize h x
    unfold E at h
    rw [atI,← end_uncurry,name,uncurry_curry] at h
    exact h
  have ne := frameTipUnique s (d ≫ t) (by rw [u,Category.assoc,e,Category.comp_id])
    (fun x => (hs x).mp (hh x)) (fun x => ht _)
  rw [v,Category.assoc] at ne
  rw [goodName]
  exact invTransport (sym ne) (invPost ((goodName d).mp g) _)



lemma both (i : Fin 2) (P : Fin 2 → Prop) (a : P i) (b : P i.rev) : ∀ j, P j := by
  intro j
  fin_cases i <;> fin_cases j <;> first | exact a | exact b

lemma cross (w : A ⟶ SqC C) (j k : Fin 2) :
    (w ≫ side j C) ≫ atI k C = (w ≫ atI k _) ≫ atI j C := ev w _ _

lemma endAct (w : pt ⟶ Rotation.Arr A) (p : A ⟶ C) (j : Fin 2) :
    (w ≫ act p) ≫ atI j C = (w ≫ atI j _) ≫ p := ev w _ _

lemma zeroG [C.Quasicategory] {z : Vertex C} (hz : Rotation.Zero z)
    (a : pt ⟶ Rotation.Arr C) (h : ∀ j, a ≫ atI j _ = SSet.const z) : G a :=
  goodBetween 0 (fun x => (hz x).1) (fun x => (hz x).1) a (h _) (h _)

lemma cubeTip [C.Quasicategory] (hc : FiniteComplete C)
    {z : Vertex C} (hz : Rotation.Zero z) (i : Fin 2)
    (w : pt ⟶ Rotation.Arr (SqC C))
    (h : ∀ j, E i (w ≫ atI j _))
    (a : G ((w ≫ side i _) ≫ side i C))
    (b : ∀ j, ((w ≫ atI j _) ≫ atI i.rev _) ≫ atI i C = SSet.const z)
    (c : G ((w ≫ side i _) ≫ side i.rev C)) :
    G ((w ≫ side i.rev _) ≫ side i.rev C) := by
  unfold side
  rw [actComp]
  apply cubeG hc i w
  · exact detectG _ (both i _ a c)
  · apply detectG
    apply both i
    · unfold side at a ⊢
      have m := cross (𝟙 (SqC C)) i i
      rw [Category.id_comp,Category.id_comp] at m
      rw [actComp,m]
      rw [actComp] at a
      exact a
    · apply zeroG hz
      intro j
      unfold side
      rw [endAct,endAct,cross]
      exact b j
  · exact h

structure Data (i : Fin 2) (z : Vertex C) (R : Rotation.Arr C ⟶ Rotation.Arr C)
    (H : Rotation.Arr C ⟶ SqC C) : Prop where
  start : H ≫ atI i _ = 𝟙 _
  zero : (H ≫ atI i.rev _) ≫ atI i C = SSet.const z
  rot : H ≫ side i.rev C = R
  exactAt : ∀ x, ExactAt i (H.app _ x)

variable {z : Vertex C} {R : Rotation.Arr C ⟶ Rotation.Arr C} {H : Rotation.Arr C ⟶ SqC C}

lemma Data.base (d : Data i z R H) : R ≫ atI i C = atI i.rev C := by
  rw [← d.rot,cross,d.start,Category.id_comp]

lemma Data.tip (d : Data i z R H) :
    (H ≫ atI i.rev _) ≫ atI i.rev C = R ≫ atI i.rev C := by
  rw [← cross,d.rot]

lemma pasteI [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (t : A ⟶ Mapping Δ[2] (Rotation.Arr C))
    (a : ∀ x, ExactAt i ((t ≫ face i _).app _ x))
    (b : ∀ x, ExactAt i ((t ≫ face i.rev _).app _ x)) :
    ∀ x, ExactAt i ((t ≫ edgeRestriction _ 1).app _ x) := by
  fin_cases i
  · exact pasteFamily hc 0 t a b
  · exact pasteFamily hc 1 t b a

lemma otherSide {v : pt ⟶ Mapping Δ[2] A} {w : pt ⟶ SqC A} (h : Flat i v w) :
    w ≫ side i.rev A = v ≫ face i.rev A := by
  rw [← triSide,Fin.rev_rev,h.1]

/- Split the naturality cube along its diagonal. Pasting gives an exact
rectangle on one triangle. Flattening the other triangle compares the
first rotation square to this rectangle, fixing the initial row. -/
lemma forward [C.Quasicategory] (hc : FiniteComplete C)
    (hz : Rotation.Zero z) (d : Data i z R H) (q : pt ⟶ SqC C) (hq : E i q) :
    G ((q ≫ act R) ≫ side i.rev C) := by
  let w := q ≫ act H
  have l : w ≫ side i _ = q := by
    unfold w side
    rw [actComp,d.start,act,CategoryTheory.Functor.map_id,Category.comp_id]
  have e (j : Fin 2) : E i (w ≫ atI j _) := by
    unfold w
    rw [endAct]
    exact d.exactAt _
  have u : E i (tri w i ≫ edgeRestriction _ 1) := by
    rw [seamI]
    apply pasteI hc i
    · rw [triSide,l]; exact fun _ => hq
    · rw [triBase]; exact fun _ => e _
  obtain ⟨v,hv⟩ := flatExists i (tri w i)
  obtain ⟨s,t,r⟩ := hv.sides
  rw [triBase] at s r
  have m : v ≫ side i.rev _ = w ≫ side i.rev _ := by
    rw [otherSide hv,← triSide i.rev w,Fin.rev_rev]
  have k := cubeTip hc hz i v (both i _ (by rw [s]; exact e _) (by rw [t]; exact u))
    (by rw [r]; exact mapG (stillG _) _) (by
      intro j
      rw [← cross v i.rev j,m]
      unfold w side
      rw [endAct,endAct,Category.assoc,Category.assoc,← Category.assoc H,d.zero,comp_const])
    (by rw [r]; exact mapG (stillG _) _)
  rw [m] at k
  unfold w side at k
  rw [actComp,actComp,← Category.assoc,d.tip] at k
  unfold side
  rw [actComp]
  exact k


lemma composeI [A.Quasicategory] (i : Fin 2) (a b : B ⟶ Rotation.Arr A)
    (h : a ≫ atI i.rev A = b ≫ atI i A) :
    ∃ t : B ⟶ Mapping Δ[2] A, t ≫ face i A = a ∧ t ≫ face i.rev A = b := by
  fin_cases i
  · exact Pointwise.Comparison.compose a b h
  · obtain ⟨t,l,r⟩ := Pointwise.Comparison.compose b a h.symm
    exact ⟨t,r,l⟩

/- Paste two successive rotation squares after transposing the first.
The two off-diagonal vertices are zero, so the second tip only depends
up to equivalence on the starting vertex. -/
lemma second [C.Quasicategory] (hc : FiniteComplete C)
    (hz : Rotation.Zero z) (d : Data i z R H) (q : pt ⟶ SqC C)
    (hq : G (q ≫ side i C)) :
    G (((q ≫ act R) ≫ act R) ≫ side i.rev C) := by
  obtain ⟨t,l,r⟩ := composeI i (H ≫ squareTranspose C) (R ≫ H)
    (by rw [Category.assoc,turnRow,d.rot,Category.assoc,d.start,Category.comp_id])
  let v := t ≫ edgeRestriction _ 1
  have a : v ≫ atI i _ = H ≫ side i C := by rw [diagEnd,l,Category.assoc,turnRow]
  have b : v ≫ atI i.rev _ = R ≫ H ≫ atI i.rev _ := by rw [diagEnd,r,Category.assoc]
  have u : ∀ x, ExactAt i (v.app _ x) :=
    pasteI hc i t (by rw [l]; exact fun x => turnExact _ (d.exactAt x))
      (by rw [r]; exact fun x => d.exactAt _)
  have f : (v ≫ atI i _) ≫ atI i C = atI i C := by
    rw [a,cross,d.start,Category.id_comp]
  have g : (v ≫ atI i _) ≫ atI i.rev C = SSet.const z := by rw [a,cross,d.zero]
  have m : (v ≫ atI i.rev _) ≫ atI i C = SSet.const z := by
    rw [b,Category.assoc,d.zero,comp_const]
  have n : (v ≫ atI i.rev _) ≫ atI i.rev C = R ≫ R ≫ atI i.rev C := by
    rw [b,Category.assoc,d.tip]
  have k := cubeTip hc hz i (q ≫ act v)
    (by intro j; rw [endAct]; exact u _)
    (by unfold side; rw [actComp,actComp,← Category.assoc,f]; exact hq)
    (by intro j; rw [endAct,Category.assoc,Category.assoc,← Category.assoc v,m,comp_const])
    (by
      apply zeroG hz
      intro j
      unfold side
      rw [endAct,endAct,endAct,Category.assoc,Category.assoc,← Category.assoc v,g,comp_const])
  unfold side at k ⊢
  rw [actComp,actComp,← Category.assoc,n] at k
  rw [actComp,actComp]
  exact k

lemma joint [C.Quasicategory] (hc : FiniteComplete C)
    (hz : Rotation.Zero z) (d : Data i z R H) (er : CategoricalEquivalence R)
    (q : pt ⟶ SqC C) (a : G (q ≫ side i C)) (b : G ((q ≫ act R) ≫ side i.rev C)) : G q := by
  apply reflectG er
  apply reflectG er
  apply detectG
  apply both i
  · unfold side
    rw [actComp,d.base]
    exact b
  · exact second hc hz d q a


lemma constantAct (e : pt ⟶ Rotation.Arr A) (x : Vertex C) :
    e ≫ act (SSet.const x) = ident x := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,comp_const,ident,uncurry_curry]

lemma constG (e : pt ⟶ Rotation.Arr A) (x : Vertex C) :
    G (e ≫ act (SSet.const x)) := by
  rw [constantAct,G,readIdent]
  exact goodConstant _ _

lemma compG (i : Fin 2) (w : pt ⟶ SqC A)
    (a : G (w ≫ atI i _)) (b : G (w ≫ atI i.rev _)) (c : G (w ≫ side i A)) :
    G (w ≫ side i.rev A) := by
  rw [← triBase] at a b
  rw [← triSide] at c ⊢
  rw [Fin.rev_rev,← triG _ i a,seamI,triG _ i c]
  exact b

lemma transferE (i : Fin 2) (s : Vertex (SqC C)) (x : Vertex (completions s i)) :
    Universal i x ↔ ExactAt i ((incSq s i).app _ x) := by
  let t := (incSq s i).app _ x
  have l : (atI i _).app _ t = (atI i _).app _ s := by
    unfold t
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,incFirst,constVertex]
  have r : (side i C).app _ t = (side i C).app _ s := by
    unfold t
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,incSecond,constVertex]
  obtain ⟨a,ha⟩ := squareLift t i (incSq s i) (by rw [incFirst,l]) (by rw [incSecond,r])
  obtain ⟨b,hb⟩ := squareLift s i (incSq t i) (by rw [incFirst,l]) (by rw [incSecond,r])
  have f : a.app _ x = chosen t i := by
    apply Subtype.ext; apply Prod.ext; swap; · rfl
    change (incSq t i).app _ (a.app _ x) = t
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,ha]
  change Universal i x ↔ Universal i (chosen t i)
  rw [← f]
  constructor
  · intro h
    have e : b ≫ a = 𝟙 _ := by rw [← cancel_mono (incSq t i),Category.assoc,ha,hb,Category.id_comp]
    apply universalRetract b a e
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,show a ≫ b = 𝟙 _ by
      rw [← cancel_mono (incSq s i),Category.assoc,hb,ha,Category.id_comp]]
    exact h
  · exact universalRetract a b (by rw [← cancel_mono (incSq s i),Category.assoc,hb,ha,Category.id_comp]) x

lemma existsExact [C.Quasicategory] (hc : FiniteComplete C) (i : Fin 2)
    (s : Vertex (SqC C)) : ∃ x : Vertex (completions s i), Universal i x := by
  let a := SSet.const (X := pt) s
  obtain ⟨w,l,r,h⟩ := completeCorner hc _ _ i (meet i a).symm
  obtain ⟨v,e⟩ := squareLift s i w (by rw [l,const_comp]) (by rw [r,const_comp])
  refine ⟨v.app _ PUnit.unit,(transferE i s _).mpr ?_⟩
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,e]
  exact h _



/- Compare the universal completion to the given completion inside the
fiber over their common corner. The opposite row comparison is detected
by two rotations. Its tip detects equivalences in the cone category. -/
lemma backward [C.Quasicategory] (hc : FiniteComplete C)
    (hz : Rotation.Zero z) (d : Data i z R H) (er : CategoricalEquivalence R)
    (s : Vertex (SqC C))
    (h : G ((SSet.const (X := pt) s ≫ act R) ≫ side i.rev C)) : ExactAt i s := by
  obtain ⟨x,hx⟩ := existsExact hc i s
  obtain ⟨e,_⟩ := obtainArrow (hx (chosen s i))
  obtain ⟨l,r⟩ := endPair i x (chosen s i) e
  let a := e ≫ incl i x (chosen s i)
  let w := a ≫ act (incSq s i)
  have u : E i (w ≫ atI i _) := by
    unfold w a
    rw [endAct,l,const_comp]
    unfold E
    rw [constVertex]
    exact (transferE i s x).mp hx
  have v : w ≫ atI i.rev _ = SSet.const s := by
    unfold w a
    rw [endAct,r,const_comp]; rfl
  let P := R ≫ atI i.rev C
  have g : G (w ≫ side i.rev _) := by
    apply joint hc hz d er
    · unfold w side
      rw [actComp,actComp,← Category.assoc,show (incSq s i ≫ atI i.rev _) ≫ atI i C =
        (incSq s i ≫ side i C) ≫ atI i.rev C from (cross _ _ _).symm,incSecond,const_comp]
      exact constG _ _
    · unfold side
      rw [actComp]
      change G ((w ≫ side i.rev _) ≫ act P)
      have t : G (w ≫ side i _) := by
        unfold w side
        rw [actComp,incFirst]
        exact constG _ _
      have k := forward hc hz d _ u
      unfold side at k h
      rw [actComp] at k h
      have commute (j : Fin 2) : (w ≫ act (act P)) ≫ side j C = (w ≫ side j _) ≫ act P := by
        have eq : act P ≫ atI j C = atI j _ ≫ P := evaluateMap P j
        unfold side
        rw [actComp w (act P),actComp w (atI j _),eq]
      have m := compG i (w ≫ act (act P))
        (by rw [endAct]; exact k) (by rw [endAct,v]; exact h)
        (by rw [commute]; exact mapG t _)
      rw [commute] at m
      exact m
  obtain ⟨J,hJ,j,k,y,hl,hr,p⟩ := cornerDiagram _ _ i (meet i (SSet.const (X := pt) s)).symm
  rw [const_comp] at hl hr
  let b : Vertex (Mapping J C) := y.app _ PUnit.unit
  have l' : ((pre j).app C).app _ b = (atI i _).app _ s := by
    unfold b; rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,hl,constVertex]
  have r' : ((pre k).app C).app _ b = (side i C).app _ s := by
    unfold b; rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,hr,constVertex]
  obtain ⟨f,n,m⟩ := squareSection p s b l' r'
  have iff := squareSectionIff hc hJ p s b l' r' f n m
  have : (coneAt i b).Quasicategory := pathsQuasi _ _
  apply (iff _).mpr
  refine moveUniversal i (a ≫ act f) ?_ ?_ ?_ ((iff _).mp hx)
  · unfold a; rw [endAct,l,const_comp]
  · unfold a; rw [endAct,r,const_comp]
  · apply pathsGood
    change Good (Span.obj.app _ (readSimplex (a ≫ act f)))
    rw [← readAct,actComp,m]
    have k := mapG g (atI i.rev C)
    unfold w side at k
    rw [actComp,actComp] at k
    exact k



lemma test [C.Quasicategory] (hc : FiniteComplete C)
    (hz : Rotation.Zero z) (d : Data i z R H) (er : CategoricalEquivalence R)
    (q : Δ[1] ⟶ Rotation.Arr C) :
    ExactAt i (Named q) ↔ Invertible (q ≫ R ≫ atI i.rev C) := by
  rw [← goodName,← nameAct,← actComp]
  refine ⟨forward hc hz d (name q),fun h => backward hc hz d er _ ?_⟩
  rw [Named,← readConst]
  exact h

theorem push : Rotation.Rows.Expected.push.{u} := by
  intro C _ hc z hz S _ _ R hr er q
  obtain ⟨H,a,b,c,d⟩ := hr
  exact test hc hz (i := 0) (H := H) ⟨a,(Category.assoc _ _ _).trans b,c,d⟩ er q

theorem pull : Rotation.Rows.Expected.pull.{u} := by
  intro C _ hc z hz S _ _ F hf ef q
  obtain ⟨H,a,b,c,d⟩ := hf
  apply test hc hz (i := 1) (H := H ≫ squareTranspose C) _ ef q
  constructor
  · rw [Category.assoc,turnRow]; exact a
  · rw [Category.assoc H,turnRow,cross,Category.assoc]; exact b
  · rw [Category.assoc,turnSide]; exact c
  · exact fun x => turnExact _ (i := 1) (d x)

end GeoVolumeTwo.MotRotation.Rows



