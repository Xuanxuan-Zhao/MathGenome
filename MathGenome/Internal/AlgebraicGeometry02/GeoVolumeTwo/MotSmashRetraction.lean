import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashRetraction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashPointwise
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSmashCollapse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashCollapse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSmashPointwise
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSmashRetraction
open Mot.CompactGeneration MotSmashCollapse
open Mot Mot.Motivic MotMappingCore Mot.MappingCore SSet SSet.HomotopyCategory
open Pointwise Pointwise.Comparison Mot.MappingUniversal MotMappingPointwise
variable {C : SSet.{u+1}} {w y x : Vertex C}

abbrev simplex {n : ℕ} (a : Vertex (Mapping Δ[n] C)) :=
  readSimplex (SSet.const a)

lemma unitConst {Y : SSet.{u+1}} (a : pt ⟶ Y) :
    SSet.const (X := pt) (a.app _ PUnit.unit) = a := by
  rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma simplexEnd (a : Vertex (Arr C)) (i : Fin 2) :
    C.δ i (simplex a) = (evalAt C 1 i.rev).app _ a := by
  simpa using readEnd (SSet.const a) _ i.rev (SSet.const_comp _ _)

def coding (n : ℕ) (C : SSet.{u+1}) : (pt ⟶ Mapping Δ[n] C) ≃ C _⦋n⦌ :=
  ((ihom.adjunction Δ[n]).homEquiv _ _).symm.trans
    (((ρ_ Δ[n]).homFromEquiv).trans SSet.yonedaEquiv)

def encode {n : ℕ} (s : C _⦋n⦌) := (coding n C).symm s
lemma decode {n : ℕ} (s : C _⦋n⦌) : readSimplex (encode s) = s :=
  (coding n C).apply_symm_apply s

lemma readInjective {n : ℕ} : Function.Injective (readSimplex (C := C) (n := n)) :=
  (coding n C).injective

lemma square (a : Edge w y) (b : Edge y x) (d : Edge w x) (h : a.CompStruct b d) :
    ∃ e : (Arr C) _⦋1⦌, (Arr C).δ 1 e = (encode d.edge).app _ PUnit.unit ∧
      (Arr C).δ 0 e = (encode b.edge).app _ PUnit.unit ∧
      (src C).app _ e = a.edge ∧ (tgt C).app _ e = C.σ 0 x := by
  let g := Edge.CompStruct.compId d
  have face (z : C _⦋2⦌) (i : Fin 3) :
      encode z ≫ edgeRestriction C i = encode (C.δ i z) := by
    apply readInjective
    rw [← readFace,decode,decode]
  obtain ⟨s,u,v⟩ := Square.glue (encode g.simplex) (encode h.simplex)
    (by rw [face,face,g.d₁,h.d₁])
  have ends (i : Fin 2) : (Arr C).δ i.rev (readSimplex s) =
      (s ≫ evalAt (Arr C) 1 i).app _ PUnit.unit := by
    apply readEnd
    exact (unitConst _).symm
  refine ⟨readSimplex s,?_,?_,?_,?_⟩
  · refine (ends 0).trans ?_
    rw [← show Square.tri s 0 ≫ edgeRestriction C 2 = s ≫ evalAt _ 1 0 from Square.bottom s,
      u,face,g.d₂]
  · refine (ends 1).trans ?_
    rw [← show Square.tri s 1 ≫ edgeRestriction C 0 = s ≫ evalAt _ 1 1 from Square.top s,
      v,face,h.d₀]
  · rw [← readAct,← Square.left,v,face,h.d₂,decode]
  · rw [← readAct,← Square.right,u,face,g.d₀,decode]; rfl


lemma squareComm {v : Vertex C} (a : Edge w y) (b : Edge y x) (c : Edge w v) (d : Edge v x)
    (z : (Arr C) _⦋1⦌) (ha : simplex ((Arr C).δ 1 z) = a.edge)
    (hd : simplex ((Arr C).δ 0 z) = d.edge)
    (hc : (src C).app _ z = c.edge) (hb : (tgt C).app _ z = b.edge) :
    homMk a ≫ homMk b = homMk c ≫ homMk d := by
  let q := encode z
  let L := readSimplex (Square.tri q 0)
  let R := readSimplex (Square.tri q 1)
  have ends (i : Fin 2) : q ≫ evalAt (Arr C) 1 i = SSet.const ((Arr C).δ i.rev z) := by
    rw [← unitConst (q ≫ _)]
    congr 1
    exact (readEnd q _ i (unitConst _).symm).symm.trans (by rw [show readSimplex q = z from decode z])
  have l : C.δ 2 L = a.edge := by unfold L; rw [readFace,Square.bottom,ends]; exact ha
  have r : C.δ 0 L = b.edge := by unfold L; rw [readFace,Square.right,readAct,decode]; exact hb
  have m : C.δ 2 R = c.edge := by unfold R; rw [readFace,Square.left,readAct,decode]; exact hc
  have n : C.δ 0 R = d.edge := by unfold R; rw [readFace,Square.top,ends]; exact hd
  have k : C.δ 1 L = C.δ 1 R := by unfold L R; rw [readFace,readFace,Square.seam]
  let t : Edge w x := Edge.mk (C.δ 1 L)
    (by rw [← show C.δ 1 (C.δ 2 L) = C.δ 1 (C.δ 1 L) from δ_comp_δ_apply (i := 1) (j := 1) (by decide) L,l]; exact a.src_eq)
    (by rw [show C.δ 0 (C.δ 1 L) = C.δ 0 (C.δ 0 L) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) L,r]; exact b.tgt_eq)
  exact (homMk_comp_homMk (show a.CompStruct b t from ⟨L,l,r,rfl⟩)).trans
    (homMk_comp_homMk (show c.CompStruct d t from ⟨R,m,n,k.symm⟩)).symm

variable {A : SSet.{u+1}} {t : Vertex C}

def sectionEdge (x : Vertex (Pointed.Under t)) : Edge t (U x) :=
  ⟨simplex x.val.2, (simplexEnd _ 1).trans
    ((congrArg Prod.fst x.property.symm).trans (constVertex t x.val.1)),
    (simplexEnd _ 0).trans (congrArg Prod.snd x.property.symm)⟩

lemma pointedEdge {a b : Vertex (Pointed.Under t)} (e : Edge a b) :
    homMk (sectionEdge a) ≫ homMk (e.map (Pointed.forget t)) = homMk (sectionEdge b) := by
  rw [← Category.id_comp (homMk (sectionEdge b)),← homMk_id]
  apply squareComm _ _ _ _ e.edge.val.2
  · exact congrArg simplex (congrArg (fun z => z.val.2) e.src_eq)
  · exact congrArg simplex (congrArg (fun z => z.val.2) e.tgt_eq)
  · exact (congrArg Prod.fst e.edge.property.symm).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op t) (Subsingleton.elim _ _))
  · exact congrArg Prod.snd e.edge.property.symm

lemma encodeSimplex {n : ℕ} (v : Vertex (Mapping Δ[n] C)) :
    (encode (simplex v)).app _ PUnit.unit = v := by
  have e : encode (simplex v) = SSet.const v := readInjective (decode _)
  rw [e,constVertex]

lemma decodePt {n : ℕ} (v : C _⦋n⦌) :
    simplex ((encode v).app _ PUnit.unit) = v := by
  unfold simplex
  rw [unitConst]
  exact decode _

lemma liftPointed [C.Quasicategory] {a b : Vertex (Pointed.Under t)}
    (f : mk (U a) ⟶ mk (U b)) (h : homMk (sectionEdge a) ≫ f = homMk (sectionEdge b)) :
    ∃ e : Edge a b, homMk (e.map (Pointed.forget t)) = f := by
  obtain ⟨p,hp⟩ := representative f
  let d := sectionEdge b
  let g := Edge.CompStruct.idComp d
  let k := (triangle (sectionEdge a) p d (by erw [hp]; exact h)).some
  have face (z : C _⦋2⦌) (i : Fin 3) :
      encode z ≫ edgeRestriction C i = encode (C.δ i z) := by
    apply readInjective
    rw [← readFace,decode,decode]
  obtain ⟨s,u,v⟩ := Square.glue (encode k.simplex) (encode g.simplex)
    (by rw [face,face,k.d₁,g.d₁]; rfl)
  have ends (i : Fin 2) : (Arr C).δ i.rev (readSimplex s) =
      (s ≫ evalAt (Arr C) 1 i).app _ PUnit.unit := by
    apply readEnd
    exact (unitConst _).symm
  let z : (Pointed.Under t) _⦋1⦌ := ⟨(p.edge, readSimplex s), by
    apply Prod.ext
    · change (SSet.const (X := C) t).app _ p.edge = (src C).app _ (readSimplex s)
      rw [← readAct,← Square.left,v,face,g.d₂,decode]
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op t) (Subsingleton.elim _ _)
    · change p.edge = (tgt C).app _ (readSimplex s)
      rw [← readAct,← Square.right,u,face,k.d₀,decode]; rfl⟩
  refine ⟨⟨z,Subtype.ext (Prod.ext p.src_eq ?_),Subtype.ext (Prod.ext p.tgt_eq ?_)⟩,hp⟩
  · refine (ends 0).trans ?_
    rw [← show Square.tri s 0 ≫ edgeRestriction C 2 = s ≫ evalAt _ 1 0 from Square.bottom s,
      u,face,k.d₂]
    exact encodeSimplex _
  · refine (ends 1).trans ?_
    rw [← show Square.tri s 1 ≫ edgeRestriction C 0 = s ≫ evalAt _ 1 1 from Square.top s,
      v,face,g.d₀]
    exact encodeSimplex _

lemma someEdge (h : Contractible (mappingSpace x y)) : Nonempty (Edge x y) := by
  obtain ⟨p,_⟩ := obtainArrow h
  exact ⟨edgeOf _ (mem p).1 (mem p).2⟩

lemma endo [C.Quasicategory] (h : Contractible (mappingSpace x x))
    (f : mk x ⟶ mk x) : f = 𝟙 _ := by
  obtain ⟨e,he⟩ := representative f
  have ends (i : Fin 2) (h : C.δ i.rev e.edge = x) :
      encode e.edge ≫ evalAt C 1 i = SSet.const x := by
    rw [← unitConst (encode e.edge ≫ _)]
    congr 1
    exact (readEnd _ _ i (unitConst _).symm).symm.trans (by rw [decode,h])
  exact he.symm.trans (endoHom h _ (ends 0 e.src_eq) (ends 1 e.tgt_eq) e (decode _))

lemma zeroUnique [C.Quasicategory] (ht : Pointed.Terminal t)
    {z : Vertex (Pointed.Under t)} (hz : Pointed.Initial z) (f : mk t ⟶ mk (U z)) :
    f = homMk (sectionEdge z) := by
  have : (Pointed.Under t).Quasicategory := pathsQuasi _ _
  let o : Vertex (Pointed.Under t) := ⟨(t,(ident t).app _ PUnit.unit),by
    apply Prod.ext
    · change (SSet.const (X := C) t).app _ t = (ident t ≫ src C).app _ PUnit.unit
      rw [identEnd,constVertex,constVertex]
    · change t = (ident t ≫ tgt C).app _ PUnit.unit
      rw [identEnd,constVertex]⟩
  obtain ⟨a⟩ := someEdge (hz o)
  have ho : homMk (sectionEdge o) = 𝟙 (mk t) := endo (ht t) _
  obtain ⟨b,hb⟩ := liftPointed (a := o) (b := z) (homMk (sectionEdge z))
    (by rw [ho]; exact Category.id_comp _)
  let r : mk (U z) ⟶ mk t := homMk (a.map (Pointed.forget t))
  have e : r ≫ homMk (sectionEdge z) = 𝟙 _ := by
    have v := congrArg ((mapHomotopyCategory (Pointed.forget t)).map)
      (endo (hz z) (homMk a ≫ homMk b))
    rw [Functor.map_comp,CategoryTheory.Functor.map_id,mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk,hb] at v
    exact v
  calc
    f = f ≫ r ≫ homMk (sectionEdge z) := by rw [e,Category.comp_id]
    _ = _ := by rw [← Category.assoc,endo (ht t) (f ≫ r),Category.id_comp]

section Cocone
variable {J : SSet.{u+1}} {f : J ⟶ C}

lemma evalDiagonal (j : Vertex J) : diagonal J C ≫ evaluate C j = 𝟙 C := by
  have h := uncurry_natural_left (diagonal J C) (𝟙 (Mapping J C))
  rw [Category.comp_id] at h
  change diagonal J C ≫ evaluate C j = _
  have k : diagonal J C ≫ evaluate C j =
      lift (SSet.const j) (𝟙 C) ≫ uncurry (diagonal J C) := by rw [h]; rfl
  rw [k,diagonal,uncurry_curry]
  rfl

lemma flipZero (a : J ⟶ C) : Pointwise.flip J C 0 (Named a) = a ≫ diagonal Δ[0] C := by
  rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
  rfl

def diagramEdge (c : Vertex (cocones f)) : Edge (Named f) ((diagonal J C).app _ (apex f c)) :=
  ⟨simplex c.val.2, (simplexEnd _ 1).trans (congrArg Prod.fst c.property.symm),
    (simplexEnd _ 0).trans (congrArg Prod.snd c.property.symm)⟩

def family (c : Vertex (cocones f)) := Pointwise.flip J C 1 (diagramEdge c).edge

lemma familyEnds (c : Vertex (cocones f)) :
    family c ≫ src C = f ∧ family c ≫ tgt C = SSet.const (apex f c) := by
  have := diagZeroMono C
  have he (i : Fin 2) := flip_ends (family c) i
  have e : (Pointwise.flip J C 1).symm (family c) = (diagramEdge c).edge :=
    Equiv.symm_apply_apply _ _
  constructor
  · apply (cancel_mono (diagonal Δ[0] C)).mp
    have h := he 1
    rw [e,(diagramEdge c).src_eq,flipZero] at h
    rw [Category.assoc]
    exact h.symm
  · apply (cancel_mono (diagonal Δ[0] C)).mp
    have h := he 0
    rw [e,(diagramEdge c).tgt_eq,diagonalNamed,flipZero] at h
    rw [Category.assoc]
    exact h.symm

lemma legValue (c : Vertex (cocones f)) (j : Vertex J) :
    (evaluate C j).app _ (simplex c.val.2) = simplex ((family c).app _ j) := by
  have h := eval_flip (family c) j
  unfold family at h
  rw [Equiv.symm_apply_apply] at h
  exact h

def leg (c : Vertex (cocones f)) (j : Vertex J) (h : f.app _ j = y) :
    Edge y (apex f c) :=
  ⟨simplex ((family c).app _ j), by
    change C.δ 1 _ = _
    rw [simplexEnd]
    change (family c ≫ src C).app _ j = _
    rw [(familyEnds c).1,h], by
    change C.δ 0 _ = _
    rw [simplexEnd]
    change (family c ≫ tgt C).app _ j = _
    rw [(familyEnds c).2,constVertex]⟩

lemma evalNamed (j : Vertex J) : (evaluate C j).app _ (Named f) = f.app _ j := by
  have h := uncurry_natural_left (name f) (𝟙 (Mapping J C))
  rw [Category.comp_id] at h
  have k : name f ≫ evaluate C j =
      lift (SSet.const j) (𝟙 pt) ≫ uncurry (name f) := by rw [h]; rfl
  rw [name,uncurry_curry] at k
  have e : name f ≫ evaluate C j = SSet.const j ≫ f := k
  simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit

lemma evAct (a : A ⟶ C) (i : Fin 2) :
    act a ≫ evalAt C 1 i = evalAt A 1 i ≫ a := by
  simpa using ev (𝟙 _) a i

/-- One comparison works simultaneously at every vertex. -/
lemma factor (c d : Vertex (cocones f)) (hc : IsColimit f c) :
    ∃ r : mk (apex f c) ⟶ mk (apex f d), ∀ (j : Vertex J) {y : Vertex C}
      (h : f.app _ j = y), homMk (leg c j h) ≫ r = homMk (leg d j h) := by
  obtain ⟨e⟩ := someEdge (hc d)
  let r : Edge (apex f c) (apex f d) := e.map (base _ _)
  refine ⟨homMk r,?_⟩
  intro j y h
  rw [← Category.id_comp (homMk (leg d j h)),← homMk_id]
  let a := evaluate C j
  let z := (act a).app _ e.edge.val.2
  apply squareComm _ _ _ _ z
  · unfold z
    rw [← δ_naturality_apply,show (Arr (Mapping J C)).δ 1 e.edge.val.2 = c.val.2 from
      congrArg (fun z => z.val.2) e.src_eq]
    change readSimplex (SSet.const c.val.2 ≫ act a) = _
    rw [readAct]
    exact legValue c j
  · unfold z
    rw [← δ_naturality_apply,show (Arr (Mapping J C)).δ 0 e.edge.val.2 = d.val.2 from
      congrArg (fun z => z.val.2) e.tgt_eq]
    change readSimplex (SSet.const d.val.2 ≫ act a) = _
    rw [readAct]
    exact legValue d j
  · change (act a ≫ evalAt _ 1 0).app _ e.edge.val.2 = _
    rw [evAct]
    change a.app _ ((evalAt _ 1 0).app _ e.edge.val.2) = _
    rw [← show (fixedDiagram f).app _ e.edge.val.1 = (evalAt _ 1 0).app _ e.edge.val.2 from
      congrArg Prod.fst e.edge.property]
    change (fixedDiagram f ≫ evaluate C j).app _ e.edge.val.1 = _
    unfold fixedDiagram
    generalize e.edge.val.1 = q
    rw [← constName,SSet.const_comp,evalNamed,h]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => C.map g.op y) (Subsingleton.elim _ _)
  · change (act a ≫ evalAt _ 1 1).app _ e.edge.val.2 = _
    rw [evAct]
    change a.app _ ((evalAt _ 1 1).app _ e.edge.val.2) = _
    rw [← show (diagonal J C).app _ e.edge.val.1 = (evalAt _ 1 1).app _ e.edge.val.2 from
      congrArg Prod.snd e.edge.property]
    change (diagonal J C ≫ evaluate C j).app _ e.edge.val.1 = _
    rw [evalDiagonal]
    rfl

lemma extend (c : Vertex (cocones f)) (hc : IsColimit f c)
    (e : J ⟶ Arr C) (s : e ≫ src C = f) (t : e ≫ tgt C = SSet.const x) :
    ∃ r : mk (apex f c) ⟶ mk x, ∀ (j : Vertex J) {y : Vertex C} (hj : f.app _ j = y)
      (b : Edge y x), e.app _ j = (encode b.edge).app _ PUnit.unit →
      homMk (leg c j hj) ≫ r = homMk b := by
  let a : Edge (Named f) ((diagonal J C).app _ x) :=
    Edge.mk ((Pointwise.flip J C 1).symm e)
      (by apply (Pointwise.flip J C 0).injective
          rw [flip_ends,flipZero,← Category.assoc]; exact congrArg (· ≫ _) s)
      (by apply (Pointwise.flip J C 0).injective
          rw [diagonalNamed,flip_ends,flipZero,← Category.assoc]; exact congrArg (· ≫ _) t)
  let u : Vertex (Arr (Mapping J C)) := (encode a.edge).app _ PUnit.unit
  let d : Vertex (cocones f) := ⟨(x,u),by
    apply Prod.ext
    · change Named f = (evalAt _ 1 0).app _ u
      exact a.src_eq.symm.trans ((congrArg ((Mapping J C).δ 1) (decodePt a.edge).symm).trans
        (simplexEnd u 1))
    · change (diagonal J C).app _ x = (evalAt _ 1 1).app _ u
      exact a.tgt_eq.symm.trans ((congrArg ((Mapping J C).δ 0) (decodePt a.edge).symm).trans
        (simplexEnd u 0))⟩
  have eq : family d = e := by
    change Pointwise.flip J C 1 (simplex u) = _
    unfold u
    rw [decodePt]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨r,hr⟩ := factor c d hc
  refine ⟨r,?_⟩
  intro j y hj b v
  have hb : leg d j hj = b := by
    ext
    change simplex ((family d).app _ j) = _
    rw [eq,v,decodePt]; rfl
  exact (hr j hj).trans (congrArg homMk hb)
end Cocone

def node (i : Fin 3) (h : i ≠ 0) (j : Fin 2) : Vertex Motivic.Span.{u} :=
  Motivic.Span.δ j (SSet.yonedaEquiv (branch i h))

lemma atBranch (i : Fin 3) (h : i ≠ 0) (j : Fin 2) (f : Motivic.Span ⟶ C) :
    f.app _ (node i h j) = C.δ j (SSet.yonedaEquiv (branch i h ≫ f)) := by
  rw [node,SSet.yonedaEquiv_comp,δ_naturality_apply]

lemma center : node.{u} 2 (by decide) 1 = node 1 (by decide) 1 := by
  apply SSet.yonedaEquiv.symm.injective
  rw [node,node,← stdSimplex.δ_comp_yonedaEquiv_symm,← stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact SSet.horn₂₀.isPushout.w

lemma branchComm {f : Motivic.Span ⟶ C} (c : Vertex (cocones f))
    (i : Fin 3) (hi : i ≠ 0) (a : Edge w y)
    (ha : SSet.yonedaEquiv (branch i hi ≫ f) = a.edge)
    (s : f.app _ (node i hi 1) = w) (t : f.app _ (node i hi 0) = y) :
    homMk a ≫ homMk (leg c _ t) = homMk (leg c _ s) := by
  rw [← Category.comp_id (homMk (leg c _ s)),← homMk_id]
  symm
  apply squareComm _ _ _ _ (SSet.yonedaEquiv (branch i hi ≫ family c))
  · rw [← atBranch]; rfl
  · rw [← atBranch]; rfl
  · rw [← SSet.yonedaEquiv_comp,Category.assoc,(familyEnds c).1,ha]
  · rw [← SSet.yonedaEquiv_comp,Category.assoc,(familyEnds c).2,SSet.comp_const]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => C.map g.op (apex f c)) (Subsingleton.elim _ _)

lemma vertexRep [C.Quasicategory] (f : mk x ⟶ mk y) : ∃ e : Edge x y, homMk e = f :=
  representative f

/-- A colimit over the horn is a weak pushout in the homotopy category. -/
lemma weakPushout [C.Quasicategory] {z : Vertex C} (f : Motivic.Span ⟶ C)
    (a : Edge w y) (b : Edge w z)
    (ha : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge)
    (hb : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge)
    (c : Vertex (cocones f)) (hc : IsColimit f c)
    (l : mk y ⟶ mk x) (r : mk z ⟶ mk x) (h : homMk a ≫ l = homMk b ≫ r) :
    ∃ (j : mk y ⟶ mk (apex f c)) (k : mk z ⟶ mk (apex f c)) (g : mk (apex f c) ⟶ mk x),
      homMk a ≫ j = homMk b ≫ k ∧ j ≫ g = l ∧ k ≫ g = r := by
  have sy : f.app _ (node 2 (by decide) 0) = y := by rw [atBranch,ha]; exact a.tgt_eq
  have sz : f.app _ (node 1 (by decide) 0) = z := by rw [atBranch,hb]; exact b.tgt_eq
  have sw : f.app _ (node 2 (by decide) 1) = w := by rw [atBranch,ha]; exact a.src_eq
  have sw' : f.app _ (node 1 (by decide) 1) = w := by rw [← center]; exact sw
  have comm : homMk a ≫ homMk (leg c _ sy) = homMk b ≫ homMk (leg c _ sz) := by
    rw [branchComm c _ _ a ha sw sy,branchComm c _ _ b hb sw' sz]
    apply congrArg homMk
    apply Edge.ext
    exact congrArg (fun j => simplex ((family c).app _ j)) center
  obtain ⟨p,hp⟩ := vertexRep l
  obtain ⟨q,hq⟩ := vertexRep r
  obtain ⟨d,hd⟩ := vertexRep (homMk b ≫ r)
  obtain ⟨u,us,ut,ul,ur⟩ := square a p d (triangle a p d (by erw [hp,hd,h])).some
  obtain ⟨v,vs,vt,vl,vr⟩ := square b q d (triangle b q d (by rw [hq,hd])).some
  obtain ⟨e,eu,ev⟩ := SSet.horn₂₀.isPushout.exists_desc
    (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm v)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,us,vs])
  change branch 2 (by decide) ≫ e = _ at eu
  change branch 1 (by decide) ≫ e = _ at ev
  have es : e ≫ src C = f := by
    apply SSet.horn₂₀.isPushout.hom_ext
    · change branch 2 (by decide) ≫ _ = branch 2 (by decide) ≫ _
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc,eu,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,ul,ha]
    · change branch 1 (by decide) ≫ _ = branch 1 (by decide) ≫ _
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc,ev,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,vl,hb]
  have et : e ≫ tgt C = SSet.const x := by
    have eq : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = C.σ 0 x := by
      conv_rhs => rw [← SSet.yonedaEquiv_const x,← stdSimplex.yonedaEquiv_σ_comp,SSet.comp_const]
    apply SSet.horn₂₀.isPushout.hom_ext
    · change branch 2 (by decide) ≫ _ = branch 2 (by decide) ≫ _
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc,eu,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,ur,SSet.comp_const]; exact eq.symm
    · change branch 1 (by decide) ≫ _ = branch 1 (by decide) ≫ _
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc,ev,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,vr,SSet.comp_const]; exact eq.symm
  obtain ⟨g,hg⟩ := extend c hc e es et
  refine ⟨_,_,g,comm,(hg _ sy p ?_).trans hp,(hg _ sz q ?_).trans hq⟩
  · rw [atBranch,eu,Equiv.apply_symm_apply,ut]
  · rw [atBranch,ev,Equiv.apply_symm_apply,vt]


lemma pointedHom [C.Quasicategory] {a b : Vertex (Pointed.Under t)} (g : mk a ⟶ mk b) :
    homMk (sectionEdge a) ≫ (mapHomotopyCategory (Pointed.forget t)).map g =
      homMk (sectionEdge b) := by
  have : (Pointed.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,he⟩ := representative g
  erw [← he,mapHomotopyCategory_map_homMk]
  exact pointedEdge e

lemma corrected [C.Quasicategory] {a b : Vertex (Pointed.Under t)}
    (i : mk (U a) ⟶ mk (U b)) (g : mk b ⟶ mk a)
    (h : homMk (sectionEdge a) ≫ i = homMk (sectionEdge b))
    (s : i ≫ (mapHomotopyCategory (Pointed.forget t)).map g = 𝟙 _) :
    RetractsFrom a b := by
  have : (Pointed.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨e,he⟩ := liftPointed i h
  obtain ⟨d,hd⟩ := representative (homMk e ≫ g)
  have hmap : homMk (d.map (Pointed.forget t)) = 𝟙 _ := by
    erw [← mapHomotopyCategory_map_homMk,hd,CategoryTheory.Functor.map_comp,
      mapHomotopyCategory_map_homMk,he,s]; rfl
  have hi : IsIso (homMk (d.map (Pointed.forget t))) := by rw [hmap]; infer_instance
  have iso : IsIso (homMk e ≫ g) := by
    rw [← hd]
    exact (good_iff d).mp (pathsGood d.edge ((good_iff (d.map (Pointed.forget t))).mpr hi))
  exact ⟨homMk e,g ≫ inv (homMk e ≫ g),by rw [← Category.assoc,IsIso.hom_inv_id]⟩

lemma afterCollapse [C.Quasicategory] (ht : Pointed.Terminal t)
    {x z w P s : Vertex (Pointed.Under t)} (hz : Pointed.Initial z)
    {a : Edge w P} {b : Edge w z} (h : Collapse x z w P a b)
    (f : Motivic.Span ⟶ Pointed.Under t)
    (ha : SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge)
    (hb : SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge)
    (c : Vertex (cocones f)) (hc : IsColimit f c) (e : mk (apex f c) ≅ mk s) :
    RetractsFrom x s := by
  have : (Pointed.Under t).Quasicategory := pathsQuasi _ _
  obtain ⟨l,r,hl,i,q,v,⟨p,hp,rfl⟩,hi,hq⟩ := h
  have ep : p = sectionEdge x := by ext; exact hp
  subst p
  obtain ⟨j,k,g,comm,hg,_⟩ := weakPushout f a b ha hb c hc l r hl
  let F := mapHomotopyCategory (Pointed.forget t)
  have ret : RetractsFrom x (apex f c) := by
    apply corrected (a := x) (b := apex f c) (i ≫ F.map j) g
    · erw [← Category.assoc,hq,Category.assoc,← mapHomotopyCategory_map_homMk]
      change q ≫ F.map (homMk a) ≫ F.map j = _
      erw [← F.map_comp,comm,F.map_comp,← Category.assoc,zeroUnique ht hz (q ≫ F.map (homMk b))]
      exact pointedHom k
    · change (i ≫ F.map j) ≫ F.map g = _
      erw [Category.assoc,← F.map_comp,hg]
      exact hi
  obtain ⟨u,d,hd⟩ := ret
  exact ⟨u ≫ e.hom,e.inv ≫ d,by rw [Category.assoc,Iso.hom_inv_id_assoc,hd]⟩

theorem retract_conditional (collapse : MotSmashCollapse.Expected.collapse.{u})
    (quotient : MotSmashPointwise.Expected.quotient.{u}) : Expected.retract.{u} := by
  intro k _ M p t x
  obtain ⟨z,hz,ht,w,P,i,j,r,s,hw,hP,a,b,f,c,ha,hb,hm,h1,h2,hc,⟨e⟩⟩ :=
    quotient p x (p.free.app _ t)
  have h := collapse p x z w P a b hz ht ⟨i,j,r,s,hw,hP,ha,hb,hm⟩
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  exact afterCollapse p.reflected hz h f h1 h2 c hc e

end GeoVolumeTwo.MotSmashRetraction

universe v8_closure_a0bd0afce8898bfd_u0
theorem _root_.«GeoVolumeTwo».«MotSmashRetraction».«retract» : _root_.«GeoVolumeTwo».«MotSmashRetraction».«Expected».«retract».{v8_closure_a0bd0afce8898bfd_u0} :=
  @_root_.«GeoVolumeTwo».«MotSmashRetraction».«retract_conditional».{v8_closure_a0bd0afce8898bfd_u0} (@_root_.«GeoVolumeTwo».«MotSmashCollapse».«collapse».{v8_closure_a0bd0afce8898bfd_u0}) (@_root_.«GeoVolumeTwo».«MotSmashPointwise».«quotient».{v8_closure_a0bd0afce8898bfd_u0})
