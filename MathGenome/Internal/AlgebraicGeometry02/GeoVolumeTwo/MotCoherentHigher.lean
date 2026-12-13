import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentHigher
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentConeTools

/-!
# Higher tests for coherent Nisnevich presheaves

For a diagram f on the interval and a test object t, take squares with
left edge constant at t and right edge f. These are sections of the
family of maps from t into f. Restriction to the bottom is a trivial
fibration by composition. To prove the same for the top, a boundary
lifting problem amounts to a section over

    (∂Δ[n] × Δ[1]) ∪ (Δ[n] × {1}).

Use the comparison from the source cone to a limit over this finite
shape. On germs it is an equivalence. The simultaneous component
hypothesis therefore supplies a factorization on maps out of a point
after evaluation. The cone equations produce a triangle in the diagram
category on the partial prism. Lifting this triangle gives a section
on the full prism with the original restriction.

The point comparison in CompactPoint identifies these tests with the
action on the underlying Kan complexes, including all based groups.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotCoherentDetection
open Mot SSet MotMappingCore MotMappingCore.Pointwise
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Higher
open MotKan Mot.Kan
variable {C T U : SSet.{v}} (t : Vertex C) (f : Δ[1] ⟶ C)
abbrev I := (Δ[1] : SSet.{v})
abbrev line (T : SSet.{v}) : T ⟶ Arr I := curry (fst _ _)
abbrev wall (T : SSet.{v}) := lift (line T ≫ act (SSet.const t)) (line T ≫ act f)
abbrev sides (C : SSet.{v}) := lift (act (src C)) (act (tgt C))
/-- Parameterized squares, with both vertical sides prescribed. -/
abbrev Tubes := fiberProduct (sides C) (wall t f (𝟙_ SSet))
abbrev panel := first (sides C) (wall t f (𝟙_ SSet))

lemma linePre (a : U ⟶ T) : a ≫ line T = line U := by
  apply uncurry_injective
  rw [line,uncurry_natural_left,uncurry_curry,line,uncurry_curry]
  rfl

lemma face (a : T ⟶ Tubes t f) :
    (a ≫ panel t f) ≫ act (src C) = line T ≫ act (SSet.const t) ∧
    (a ≫ panel t f) ≫ act (tgt C) = line T ≫ act f := by
  have h := (fiberProductSquare (sides C) (wall t f (𝟙_ SSet))).w
  have e : (a ≫ panel t f) ≫ sides C = (a ≫ second _ _) ≫ wall t f (𝟙_ SSet) := by
    rw [panel,Category.assoc,h,Category.assoc]
  constructor
  · simpa only [sides,wall,Category.assoc,lift_fst,← Category.assoc _ (line _),linePre]
      using congrArg (· ≫ fst _ _) e
  · simpa only [sides,wall,Category.assoc,lift_snd,← Category.assoc _ (line _),linePre]
      using congrArg (· ≫ snd _ _) e

def tube (w : T ⟶ Arr (Arr C)) (l : w ≫ act (src C) = line T ≫ act (SSet.const t))
    (r : w ≫ act (tgt C) = line T ≫ act f) : T ⟶ Tubes t f :=
  pairOver w (toUnit _) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,Category.assoc,sides,wall,lift_fst,lift_fst,← Category.assoc,linePre,l]
    · rw [Category.assoc,Category.assoc,sides,wall,lift_snd,lift_snd,← Category.assoc,linePre,r])

lemma lineEnd (i : Fin 2) : line T ≫ atI i I = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  rw [atI,← end_uncurry,line,uncurry_curry]
  rfl

abbrev value (i : Fin 2) := f.app _ (stdSimplex.obj₀Equiv.symm i)
lemma endpoint (i : Fin 2) (p : I ⟶ C) :
    (line T ≫ act p) ≫ atI i C = SSet.const (value p i) := by
  rw [atI,ev,← atI,lineEnd,const_comp]

def tip (i : Fin 2) : Tubes t f ⟶ mappingSpace t (value f i) :=
  restrictTo (panel t f ≫ atI i _) (by
    have h := (face t f (𝟙 _)).1
    rw [Category.id_comp] at h
    rw [atI,← ev,h,← atI,endpoint]
    simp [value]) (by
    have h := (face t f (𝟙 _)).2
    rw [Category.id_comp] at h
    rw [atI,← ev,h,← atI,endpoint])

lemma panelExt {a b : T ⟶ Tubes t f} (h : a ≫ panel t f = b ≫ panel t f) : a = b :=
  over_ext h (SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma tipEq (a : T ⟶ Tubes t f) (i : Fin 2) :
    (a ≫ tip t f i) ≫ forgetEndpoints _ _ = (a ≫ panel t f) ≫ atI i _ := rfl

lemma startTrivial [C.Quasicategory] : Trivial (tip t f 0) := by
  intro U T i hi
  have : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨z,l,r,s,k⟩ := fillCol i (line T) t f (b ≫ forgetEndpoints _ _) (a ≫ panel t f)
    (by rw [(Mot.MappingUniversal.mem b).1]; rw [← show atI 0 C = src C from rfl,endpoint]; simp [value])
    (by rw [(Mot.MappingUniversal.mem b).2]; exact (endpoint 0 f).symm)
    (by rw [← tipEq, sq.w,Category.assoc])
    (by rw [(face t f a).1,← Category.assoc,linePre])
    (by rw [(face t f a).2,← Category.assoc,linePre])
  exact ⟨⟨tube t f z l r,panelExt t f k,mapExt s⟩⟩

def Extends : Prop := ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ Arr (Arr C)) (b : Δ[n] ⟶ Arr C),
    a ≫ act (src C) = line _ ≫ act (SSet.const t) →
    a ≫ act (tgt C) = line _ ≫ act f →
    b ≫ src C = SSet.const t → b ≫ tgt C = SSet.const (value f 1) →
    a ≫ tgt (Arr C) = ∂Δ[n].ι ≫ b →
    ∃ z : Δ[n] ⟶ Arr (Arr C), z ≫ act (src C) = line _ ≫ act (SSet.const t) ∧
      z ≫ act (tgt C) = line _ ≫ act f ∧ ∂Δ[n].ι ≫ z = a ∧ z ≫ tgt (Arr C) = b

lemma endTrivial (h : Extends t f) : Trivial (tip t f 1) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨z,l,r,k,s⟩ := h n (a ≫ panel t f) (b ≫ forgetEndpoints _ _)
    (face t f a).1 (face t f a).2 (Mot.MappingUniversal.mem b).1 (Mot.MappingUniversal.mem b).2
    (by rw [← tipEq,sq.w,Category.assoc])
  exact ⟨⟨tube t f z l r,panelExt t f k,mapExt s⟩⟩

/-- Adjoin a degenerate triangle to turn composition into a square. -/
lemma fromTriangle {x y : Vertex C} (a : T ⟶ mappingSpace t x) (b : T ⟶ mappingSpace t y)
    (d : T ⟶ Tri C) (l : d ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _)
    (r : d ≫ edgeRestriction C 0 = line T ≫ act f)
    (m : d ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _) :
    ∃ z : T ⟶ Tubes t f, (z ≫ tip t f 0) ≫ forgetEndpoints _ _ = a ≫ forgetEndpoints _ _ ∧
      (z ≫ tip t f 1) ≫ forgetEndpoints _ _ = b ≫ forgetEndpoints _ _ := by
  obtain ⟨w,h,k⟩ := Square.glue d (deg 0 (b ≫ forgetEndpoints _ _))
    (by rw [m,degId 0 _ 1 (by decide)])
  have s : w ≫ act (src C) = line T ≫ act (SSet.const t) := by
    rw [← Square.left,k]
    exact degConst 0 _ _ _ _ (Mot.MappingUniversal.mem b).1 (by decide)
  have p : w ≫ act (tgt C) = line T ≫ act f := by rw [← Square.right,h,r]
  refine ⟨tube t f w s p,?_,?_⟩
  · exact (Square.bottom w).symm.trans (by rw [h,l])
  · exact (Square.top w).symm.trans (by rw [k,degId 0 _ 0 (by decide)])

abbrev shell (n : ℕ) := (SSet.boundary.{v} n).unionProd (horn 1 1)

def SectionsExtend : Prop := ∀ (n : ℕ) (a : (shell n : SSet) ⟶ Arr C),
    a ≫ src C = SSet.const t → a ≫ tgt C = (shell n).ι ≫ snd _ _ ≫ f →
    ∃ z : Δ[n] ⊗ Δ[1] ⟶ Arr C, z ≫ src C = SSet.const t ∧
      z ≫ tgt C = snd _ _ ≫ f ∧ (shell n).ι ≫ z = a

def flat (w : T ⟶ Arr (Arr C)) : T ⊗ I ⟶ Arr C := (β_ _ _).hom ≫ uncurry w

lemma flatEnd (w : T ⟶ Arr (Arr C)) (i : Fin 2) (g : I ⟶ C) :
    w ≫ act (atI i C) = line T ≫ act g ↔ flat w ≫ atI i C = snd _ _ ≫ g := by
  rw [← (Equiv.injective ((ihom.adjunction Δ[1]).homEquiv T C).symm).eq_iff]
  change uncurry _ = uncurry _ ↔ _
  rw [act,act,uncurry_natural_right,uncurry_natural_right,line,uncurry_curry,flat,Category.assoc]
  exact ((cancel_epi (β_ T I).hom).symm)

lemma flatTop (w : T ⟶ Arr (Arr C)) : ι₁ ≫ flat w = w ≫ tgt _ := by
  rw [flat,tgt,← end_uncurry]; rfl

lemma flatPre (g : U ⟶ T) (w : T ⟶ Arr (Arr C)) :
    flat (g ≫ w) = (g ▷ I) ≫ flat w := by
  rw [flat,uncurry_natural_left]; rfl

lemma flatInj {w z : T ⟶ Arr (Arr C)} (h : flat w = flat z) : w = z :=
  uncurry_injective ((cancel_epi _).mp h)

/-- Glue the boundary family to the specified top along their common edge. -/
lemma tubesOfSections (h : SectionsExtend t f) : Extends t f := by
  intro n a b l r s e m
  let D := SSet.boundary.{v} n
  let V := horn.{v} 1 1
  have cut (Y : SSet.{v}) : Y ◁ V.ι = fst _ _ ≫ ι₁ := by
    ext j z <;> first | rfl | exact horn_val 1 z.2
  let P := Subcomplex.unionProd.isPushout D V
  have w : (D.ι ▷ (V : SSet)) ≫ fst _ _ ≫ b = (D : SSet) ◁ V.ι ≫ flat a := by
    rw [cut,Category.assoc,flatTop,m]; rfl
  let u := P.desc _ _ w
  have L : u ≫ src C = SSet.const t := by
    apply P.hom_ext
    · unfold u; rw [← Category.assoc,P.inl_desc,Category.assoc,s,comp_const,comp_const]
    · unfold u; rw [← Category.assoc,P.inr_desc,(flatEnd a 0 _).mp l,comp_const,comp_const]
  have R : u ≫ tgt C = (shell n).ι ≫ snd _ _ ≫ f := by
    apply P.hom_ext
    · unfold u P
      rw [← Category.assoc,IsPushout.inl_desc,Category.assoc,e,comp_const,
        Subcomplex.unionProd.ι₁_ι_assoc,cut,Category.assoc,ι₁_snd_assoc,const_comp,comp_const]
    · unfold u P
      rw [← Category.assoc,IsPushout.inr_desc,(flatEnd a 1 _).mp r,Subcomplex.unionProd.ι₂_ι_assoc]
      rfl
  obtain ⟨z,zs,zt,zu⟩ := h n u L R
  let q := curry ((β_ _ _).hom ≫ z)
  have eq : flat q = z := by rw [flat,uncurry_curry]; rfl
  refine ⟨q,(flatEnd q 0 _).mpr (by rw [eq,zs,comp_const]),(flatEnd q 1 _).mpr
    (by rw [eq,zt]),flatInj ?_,?_⟩
  · rw [flatPre,eq,← Subcomplex.unionProd.ι₂_ι D V,Category.assoc,zu]; exact P.inr_desc _ _ w
  · rw [← flatTop,eq]
    let j : Δ[n] ⟶ Δ[n] ⊗ (V : SSet) := lift (𝟙 _) (SSet.const (hornPoint 1))
    change (j ≫ Subcomplex.unionProd.ι₁ D V ≫ (shell n).ι) ≫ z = b
    rw [Category.assoc,Category.assoc,zu]
    unfold u
    rw [P.inl_desc]; rfl

open SSet.HomotopyCategory MotMappingPointwise

variable {A B J : SSet.{v}}

/-- An inner fibration lifts a prescribed composite once the short edges
are chosen and their classes compose to the required class. -/
lemma extendComposite [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    {x y z : Vertex A} (a : Edge x y) (b : Edge y z)
    (c : Edge (p.app _ x) (p.app _ z))
    (h : homMk (a.map p) ≫ homMk (b.map p) = homMk c) :
    ∃ d : Edge x z, p.app _ d.edge = c.edge := by
  obtain ⟨s⟩ := triangle _ _ _ h
  obtain ⟨u,k,l,r⟩ := lift21 p s.simplex b.edge a.edge (b.src_eq.trans a.tgt_eq.symm)
    s.d₀.symm s.d₂.symm
  refine ⟨⟨A.δ 1 u,?_,?_⟩,?_⟩
  · change A.δ 1 _ = _
    rw [← show A.δ 1 (A.δ 2 u) = A.δ 1 (A.δ 1 u) from δ_comp_δ_apply (i := 1) (j := 1) (by decide) u,l,a.src_eq]
  · change A.δ 0 _ = _
    rw [show A.δ 0 (A.δ 1 u) = A.δ 0 (A.δ 0 u) from δ_comp_δ_apply (i := 0) (j := 0) (by decide) u,k,b.tgt_eq]
  · change p.app _ (A.δ 1 u) = _
    rw [δ_naturality_apply,r,s.d₁]

lemma fullContract (n : ℕ) :
    ∃ j : Vertex (Δ[n] ⊗ I : SSet.{v}), ∃ H : (Δ[n] ⊗ I) ⊗ Δ[1] ⟶ Δ[n] ⊗ I,
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = SSet.const j := by
  let J := (Δ[n] ⊗ I : SSet.{v})
  let H : J ⊗ Δ[1] ⟶ J := lift
    (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ expand n)
    (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ expand 1)
  refine ⟨(stdSimplex.obj₀Equiv.symm (Fin.last n),stdSimplex.obj₀Equiv.symm (Fin.last 1)),H,?_,?_⟩
  · ext m z <;> apply stdSimplex.ext <;> intro <;> rfl
  · ext m z <;> apply stdSimplex.ext <;> intro <;> rfl

open Limits HomotopicalAlgebra in
lemma shellPre (n : ℕ) (Y : SSet.{v}) [Y.KanComplex] :
    Trivial ((pre (shell n).ι).app Y) := by
  let q := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom (shell n).ι
    (terminal.from Y) terminalIsTerminal
  exact (MotKan.restriction _ _ q).2 (Or.inl
    (anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι 1)))

lemma preDiag (i : U ⟶ T) : diagonal T C ≫ (pre i).app C = diagonal U C := by
  apply uncurry_injective
  rw [uncurry_pre_app,diagonal,diagonal,uncurry_curry,uncurry_curry]
  rfl

lemma shellDiagonal (n : ℕ) (Y : SSet.{v}) [Y.KanComplex]
    (h : Mot.WeakEquivalence (diagonal (Δ[n] ⊗ I) Y)) :
    Mot.WeakEquivalence (diagonal (shell n : SSet) Y) := by
  rw [← preDiag (shell n).ι]
  apply (weakIso _).mpr
  exact ((weakIso _).mp h).comp (trivialIso _ (shellPre n Y))

lemma asSection (g : T ⟶ C) (a : T ⟶ Arr C) (i : Fin 2)
    (zero : Pointwise.flip T C 0 (Named g) = g ≫ diagonal Δ[0] C) :
    (Mapping T C).δ i ((Pointwise.flip T C 1).symm a) = Named g ↔
    a ≫ evalAt C 1 i.rev = g := by
  have := diagZeroMono C
  rw [← (Pointwise.flip T C 0).injective.eq_iff,flip_ends,zero,← Category.assoc,cancel_mono]

lemma extendRaw [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    {x y z : Vertex A} {i j k : Vertex B} (a : Edge x y) (b : Edge y z)
    (l : Edge i j) (r : Edge j k) (c : Edge i k)
    (hl : p.app _ a.edge = l.edge) (hr : p.app _ b.edge = r.edge)
    (h : homMk l ≫ homMk r = homMk c) :
    ∃ d : Edge x z, p.app _ d.edge = c.edge := by
  have s : p.app _ x = i := (a.map p).src_eq.symm.trans ((congrArg (B.δ 1) hl).trans l.src_eq)
  have t : p.app _ y = j := (a.map p).tgt_eq.symm.trans ((congrArg (B.δ 0) hl).trans l.tgt_eq)
  have u : p.app _ z = k := (b.map p).tgt_eq.symm.trans ((congrArg (B.δ 0) hr).trans r.tgt_eq)
  subst i j k
  rw [← show a.map p = l from Edge.ext hl,← show b.map p = r from Edge.ext hr] at h
  exact extendComposite p a b c h

lemma coneFromEdge (g : J ⟶ C) (x : Vertex C)
    (a : Edge ((diagonal J C).app _ x) (Named g)) :
    ∃ c : Vertex (Mot.cones g), c.val.1 = x ∧ readSimplex (SSet.const (X := pt) c.val.2) = a.edge := by
  let p := name (SSet.yonedaEquiv.symm a.edge)
  have hp : readSimplex p = a.edge := by
    unfold readSimplex p name
    rw [uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have atP {Z : SSet.{v}} (r : pt ⟶ Z) : SSet.const (X := pt) (r.app _ PUnit.unit) = r := by
    rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  have side (i : Fin 2) : (Mapping J C).δ i.rev a.edge = (p ≫ evalAt _ 1 i).app _ PUnit.unit := by
    rw [← hp]; exact readEnd p _ i (atP _).symm
  refine ⟨⟨(x,p.app _ PUnit.unit),?_⟩,rfl,?_⟩
  · apply Prod.ext
    · exact a.src_eq.symm.trans (side 0)
    · change (fixedDiagram g).app _ x = _
      rw [show fixedDiagram g = SSet.const (Named g) from (constName C g).symm,constVertex]
      exact a.tgt_eq.symm.trans (side 1)
  · change readSimplex (SSet.const (X := pt) (p.app _ PUnit.unit)) = _
    rw [atP,hp]

def ray {g : J ⟶ C} (c : Vertex (Mot.cones g)) :
    Edge ((diagonal J C).app _ c.val.1) (Named g) :=
  edgeOf (SSet.const (X := pt) c.val.2)
    (by rw [const_comp]; exact congrArg SSet.const (congrArg Prod.fst c.property.symm))
    (by
      have h : (tgt _).app _ c.val.2 = (fixedDiagram g).app _ c.val.1 :=
        congrArg Prod.snd c.property.symm
      have k (z : Vertex C) : (fixedDiagram g).app _ z = Named g := by
        rw [show fixedDiagram g = SSet.const (Named g) from (constName C g).symm,constVertex]
      rw [const_comp,h,k])

lemma mappedRay {g : J ⟶ A} (c : Vertex (Mot.cones g)) (p : A ⟶ B) :
    (ray ((mapCone g p).app _ c)).edge = ((ihom J).map p).app _ (ray c).edge := by
  change readSimplex (SSet.const (X := pt) ((act ((ihom J).map p)).app _ c.val.2)) = _
  rw [← const_comp,readAct]; rfl

open MotYonedaFree.Transport
def sectionEdge {g : T ⟶ C} {x : Vertex C} (a : T ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (r : a ≫ tgt C = g) :
    Edge ((diagonal T C).app _ x) (Named g) :=
  ⟨(Pointwise.flip T C 1).symm a, by
    rw [diagonalNamed]; exact (asSection _ a 1 (flipNamed _)).mpr s,
    (asSection _ a 0 (flipNamed _)).mpr r⟩

lemma edgeSection {g : T ⟶ C} {x : Vertex C} (a : Edge ((diagonal T C).app _ x) (Named g)) :
    Pointwise.flip T C 1 a.edge ≫ src C = SSet.const x ∧
    Pointwise.flip T C 1 a.edge ≫ tgt C = g := by
  constructor
  · apply (asSection _ _ 1 (flipNamed _)).mp
    rw [Equiv.symm_apply_apply,a.src_eq,diagonalNamed]
  · apply (asSection _ _ 0 (flipNamed _)).mp
    rw [Equiv.symm_apply_apply,a.tgt_eq]

/-- The cone from the initial end of the interval extends over the whole
parameter space, even after postcomposition. -/
lemma canonical (i : U ⟶ T) (r : T ⟶ I) :
    ∃ c : Vertex (Mot.cones (i ≫ r)), ∀ f : I ⟶ C,
      ∃ b : Edge ((diagonal T C).app _ (f.app _ c.val.1)) (Named (r ≫ f)),
        ((pre i).app C).app _ b.edge = (ray ((mapCone (i ≫ r) f).app _ c)).edge := by
  obtain ⟨a,x,s,e⟩ := contract' 1 (𝟙 I)
  let d := sectionEdge (i ≫ r ≫ a) (by rw [Category.assoc,Category.assoc,s,comp_const,comp_const] :
    _ = SSet.const x) (by rw [Category.assoc,Category.assoc,e,Category.comp_id] : _ = i ≫ r)
  obtain ⟨c,h,k⟩ := coneFromEdge _ x d
  refine ⟨c,fun f => ?_⟩
  have l : (r ≫ a ≫ act f) ≫ src C = SSet.const (f.app _ c.val.1) := by
    rw [Category.assoc,src,ev,← show src I = evalAt I 1 0 from rfl,s,const_comp,comp_const,h]
  have p : (r ≫ a ≫ act f) ≫ tgt C = r ≫ f := by
    rw [Category.assoc,tgt,ev,← show tgt I = evalAt I 1 1 from rfl,e,Category.id_comp]
  refine ⟨sectionEdge _ l p,?_⟩
  rw [mappedRay,show (ray c).edge = d.edge from k]
  change ((pre i).app C).app _ ((Pointwise.flip T C 1).symm (r ≫ a ≫ act f)) =
    ((ihom U).map f).app _ ((Pointwise.flip U I 1).symm (i ≫ r ≫ a))
  rw [pre_flip,← flip_map,Category.assoc,Category.assoc]

def OnPoints {x y : Vertex C} (e : Edge x y) : Prop :=
  ∀ b : Edge t y, ∃ a : Edge t x, homMk a ≫ homMk e = homMk b

def Commutes (C : SSet.{v}) : Prop :=
  ∀ {J : SSet.{v}} {g : J ⟶ C} {c d : Vertex (Mot.cones g)} (a : Edge c d),
    homMk (ray c) = homMk ((a.map (first _ _)).map (diagonal J C)) ≫ homMk (ray d)

/-- Factor the given partial section through the limit. Lift the resulting
map of apices and use the restriction inner fibration to compose it
with the full cone while fixing the entire partial section. -/
lemma extendSection [C.Quasicategory] (comm : Commutes C) (i : U ⟶ T) [Mono i] (g : T ⟶ C)
    {c d : Vertex (Mot.cones (i ≫ g))} (a : Edge c d) (hd : IsLimit _ d)
    (ha : OnPoints t (a.map (first _ _)))
    (b : Edge ((diagonal T C).app _ c.val.1) (Named g))
    (hb : ((pre i).app C).app _ b.edge = (ray c).edge)
    (w : U ⟶ Arr C) (s : w ≫ src C = SSet.const t) (e : w ≫ tgt C = i ≫ g) :
    ∃ z : T ⟶ Arr C, z ≫ src C = SSet.const t ∧ z ≫ tgt C = g ∧ i ≫ z = w := by
  have : (Mapping T C).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Mapping U C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨v,hv,he⟩ := coneFromEdge _ t (sectionEdge w s e)
  obtain ⟨q,_⟩ := obtainArrow (hd v)
  let l := edgeOf _ (Mot.MappingUniversal.mem q).1 (Mot.MappingUniversal.mem q).2
  let j := l.map (first _ _)
  have lift : ∃ p : Edge v.val.1 c.val.1, homMk p ≫ homMk (a.map (first _ _)) = homMk j := by
    have h : OnPoints v.val.1 (a.map (first _ _)) := hv.symm ▸ ha
    exact h j
  obtain ⟨p,hp⟩ := lift
  have fac : homMk (p.map (diagonal U C)) ≫ homMk (ray c) = homMk (ray v) := by
    rw [comm a,← Category.assoc,← mapHomotopyCategory_map_homMk,
      ← mapHomotopyCategory_map_homMk,← Functor.map_comp,hp,mapHomotopyCategory_map_homMk]
    exact (comm l).symm
  obtain ⟨u,hu⟩ := extendRaw ((pre i).app C) (p.map (diagonal T C)) b _ _ _ (by
    change (diagonal T C ≫ (pre i).app C).app _ p.edge = _
    rw [preDiag]; rfl) hb fac
  refine ⟨Pointwise.flip T C 1 u.edge,?_,(edgeSection u).2,?_⟩
  · rw [(edgeSection u).1,hv]
  · rw [← flip_pre,hu,show (ray v).edge = (Pointwise.flip U C 1).symm w from he,
      Equiv.apply_symm_apply]

lemma commuteOfFaces [C.Quasicategory]
    (faces : ∀ {Z : SSet.{v}} {a b : Vertex (Arr Z)} (e : Edge a b),
      ∃ r s : Z _⦋2⦌, Z.δ 2 r = readSimplex (SSet.const (X := pt) a) ∧
        Z.δ 0 r = (tgt Z).app _ e.edge ∧ Z.δ 1 r = Z.δ 1 s ∧
        Z.δ 2 s = (src Z).app _ e.edge ∧ Z.δ 0 s = readSimplex (SSet.const (X := pt) b)) :
    Commutes C := by
  intro J g c d a
  have : (Mapping J C).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨r,s,l,k,m,u,w⟩ := faces (a.map (second _ _))
  let j := (a.map (first _ _)).map (diagonal J C)
  have h : (Mapping J C).δ 0 r = (Edge.id (Named g)).edge := by
    refine k.trans ((congrArg Prod.snd a.edge.property.symm).trans ?_)
    change (fixedDiagram g).app _ a.edge.val.1 = _
    have eq (y : C _⦋1⦌) : (fixedDiagram g).app _ y = (Edge.id (Named g)).edge := by
      rw [show fixedDiagram g = SSet.const (Named g) from (constName C g).symm]
      exact congrArg (fun i : ⦋1⦌ ⟶ ⦋0⦌ => (Mapping J C).map i.op (Named g)) (Subsingleton.elim _ _)
    exact eq _
  have q : (Mapping J C).δ 2 s = j.edge := u.trans (congrArg Prod.fst a.edge.property.symm)
  let z : Edge ((diagonal J C).app _ c.val.1) (Named g) :=
    ⟨(Mapping J C).δ 1 r,by
      erw [← δ_comp_δ_apply (i := 1) (j := 1) (by decide) r,l]
      exact (ray c).src_eq,by
      erw [δ_comp_δ_apply (i := 0) (j := 0) (by decide) r,h]
      exact (Edge.id _).tgt_eq⟩
  have p := homMk_comp_homMk (show (ray c).CompStruct (.id _) z from ⟨r,l,h,rfl⟩)
  rw [homMk_id,Category.comp_id] at p
  exact p.trans (homMk_comp_homMk (show j.CompStruct (ray d) z from ⟨s,q,w,m.symm⟩)).symm

lemma byComparison [C.Quasicategory] (comm : Commutes C)
    (compare : ∀ (n : ℕ) (c : Vertex (Mot.cones ((shell n).ι ≫ snd _ _))),
      let g := (shell n).ι ≫ snd _ _ ≫ f
      ∃ (d : Vertex (Mot.cones g)) (_ : IsLimit g d)
        (a : Edge ((mapCone _ f).app _ c) d), OnPoints t (a.map (first _ _))) :
    SectionsExtend t f := by
  intro n w s e
  obtain ⟨c,h⟩ := canonical (C := C) (shell n).ι (snd _ _)
  obtain ⟨b,hb⟩ := h f
  obtain ⟨d,hd,a,ha⟩ := compare n c
  exact extendSection t comm (shell n).ι (snd _ _ ≫ f) a hd ha b hb w s e

/-- Both endpoint projections are trivial fibrations. A family of
triangles inducing a sphere isomorphism at one end does so at the other. -/
lemma isoBySquares [C.Quasicategory] (h : SectionsExtend t f)
    (a : T ⟶ mappingSpace t (value f 0)) (b : T ⟶ mappingSpace t (value f 1))
    (d : T ⟶ Tri C) (l : d ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _)
    (r : d ≫ edgeRestriction C 0 = line T ≫ act f)
    (m : d ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _) (ha : SphereIso a) :
    SphereIso b := by
  obtain ⟨z,hz,ez⟩ := fromTriangle t f a b d l r m
  have aeq : z ≫ tip t f 0 = a := mapExt hz
  have beq : z ≫ tip t f 1 = b := mapExt ez
  have hz' : SphereIso z := by
    have hc : SphereIso (z ≫ tip t f 0) := aeq.symm ▸ ha
    have ht := trivialIso _ (startTrivial t f)
    constructor
    · have k := hc.1; rw [compZero] at k; exact (ht.1.of_comp_iff' _).mp k
    · intro n x
      have e := hc.2 n x
      rw [groupComp] at e
      exact ((ht.2 n _).of_comp_iff' _).mp e
  rw [← beq]
  exact hz'.comp (trivialIso _ (endTrivial t f (tubesOfSections t f h)))

/-- Express the action of the diagonal on mapping spaces by the
ordinary diagonal into a power of a Kan complex. -/
lemma diagonalComparison (K : SSet.{v}) (x y : Vertex C)
    (h : Mot.WeakEquivalence (diagonal K (mappingSpace x y)))
    (evaluation : ∀ {Z : SSet.{v}}
      (a : Z ⟶ mappingSpace (Named (SSet.const (X := K) x)) (Named (SSet.const (X := K) y))),
      uncurry (a ≫ (constantMaps K x y).hom) ≫ forgetEndpoints x y =
        curry (MotMappingCore.swap K Z ≫ uncurry (uncurry (a ≫ forgetEndpoints _ _)))) :
    ∃ p : mappingSpace x y ⟶ mappingSpace ((diagonal K C).app _ x) ((diagonal K C).app _ y),
      Mot.WeakEquivalence p ∧ p ≫ forgetEndpoints _ _ = forgetEndpoints x y ≫ act (diagonal K C) := by
  rw [diagonalNamed,diagonalNamed]
  have b := Mot.MappingUniversal.mem (𝟙 (mappingSpace x y))
  simp only [Category.id_comp] at b
  let p := restrictTo (forgetEndpoints x y ≫ act (diagonal K C))
    (by rw [src,ev,← show src C = evalAt C 1 0 from rfl,b.1,const_comp,diagonalNamed] :
      _ = SSet.const (Named (SSet.const (X := K) x)))
    (by rw [tgt,ev,← show tgt C = evalAt C 1 1 from rfl,b.2,const_comp,diagonalNamed] :
      _ = SSet.const (Named (SSet.const (X := K) y)))
  refine ⟨p,?_,rfl⟩
  have eq : p ≫ (constantMaps K x y).hom = diagonal K (mappingSpace x y) := by
    apply uncurry_injective
    apply mapExt
    rw [evaluation,show p ≫ forgetEndpoints _ _ = forgetEndpoints x y ≫ act (diagonal K C) from rfl]
    apply uncurry_injective
    rw [uncurry_curry,act,uncurry_natural_right,diagonal,uncurry_natural_left,
      uncurry_curry,diagonal,uncurry_curry,uncurry_natural_left]
    rfl
  rw [← eq] at h
  simpa only [Iso.symm_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id] using
    weakPostIso h (constantMaps K x y).symm

lemma mapFactor {x y : Vertex C} (e : Edge x y)
    {R : SSet.{v}} (p : R ⟶ mappingSpace t x) (q : R ⟶ mappingSpace t y)
    (d : R ⟶ Tri C) (l : d ≫ edgeRestriction C 2 = p ≫ forgetEndpoints _ _)
    (r : d ≫ edgeRestriction C 0 = line R ≫ act (SSet.yonedaEquiv.symm e.edge))
    (m : d ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _) (u : Vertex R) :
    let a := edgeOf (SSet.const (X := pt) u ≫ p ≫ forgetEndpoints _ _)
      (by rw [← Category.assoc]; exact (Mot.MappingUniversal.mem _).1)
      (by rw [← Category.assoc]; exact (Mot.MappingUniversal.mem _).2)
    let b := edgeOf (SSet.const (X := pt) u ≫ q ≫ forgetEndpoints _ _)
      (by rw [← Category.assoc]; exact (Mot.MappingUniversal.mem _).1)
      (by rw [← Category.assoc]; exact (Mot.MappingUniversal.mem _).2)
    homMk a ≫ homMk e = homMk b := by
  intro a b
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk (readSimplex (SSet.const u ≫ d)) ?_ ?_ ?_
  · rw [readFace,Category.assoc,l]; rfl
  · rw [readFace,Category.assoc,r,← Category.assoc,linePre,readSimplex,act,
      uncurry_natural_right,line,uncurry_curry]
    rw [← Category.assoc,show (ρ_ _).inv ≫ fst Δ[1] pt = 𝟙 _ from rfl]
    rw [Category.id_comp,Equiv.apply_symm_apply]
  · rw [readFace,Category.assoc,m]; rfl

lemma valueEdge {x y : Vertex C} (e : Edge x y) :
    value (SSet.yonedaEquiv.symm e.edge) 0 = x ∧ value (SSet.yonedaEquiv.symm e.edge) 1 = y := by
  have w (i : Fin 2) : value (SSet.yonedaEquiv.symm e.edge) i.rev = C.δ i e.edge := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge i
    rw [yonedaEquiv_symm_zero] at h
    have k : stdSimplex.δ.{v} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    rw [k,const_comp] at h
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    simpa only [constVertex] using q
  exact ⟨(w 1).trans e.src_eq,(w 0).trans e.tgt_eq⟩

lemma isoByTriangle [C.Quasicategory] {x y : Vertex C}
    (s : value f 0 = x) (e : value f 1 = y) (h : SectionsExtend t f)
    (a : T ⟶ mappingSpace t x) (b : T ⟶ mappingSpace t y)
    (d : T ⟶ Tri C) (l : d ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _)
    (r : uncurry (d ≫ edgeRestriction C 0) = fst _ _ ≫ f)
    (m : d ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _) (ha : SphereIso a) :
    SphereIso b := by
  subst x y
  apply isoBySquares t f h a b d l _ m ha
  apply uncurry_injective
  rw [r,act,uncurry_natural_right,line,uncurry_curry]

lemma onPointsOfTriangle {x y : Vertex C} (e : Edge x y)
    {R : SSet.{v}} (p : R ⟶ mappingSpace t x) (q : R ⟶ mappingSpace t y)
    (d : R ⟶ Tri C) (l : d ≫ edgeRestriction C 2 = p ≫ forgetEndpoints _ _)
    (r : uncurry (d ≫ edgeRestriction C 0) = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (m : d ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _)
    (surj : Function.Surjective (mapπ₀ q))
    (cls : π₀ (mappingSpace t y) → (HomotopyCategory.mk t ⟶ HomotopyCategory.mk y))
    (onto : Function.Surjective cls)
    (reads : ∀ v : Vertex (mappingSpace t y), ∃ b : Edge t y,
      b.edge = readSimplex (SSet.const (X := pt) v.val.2) ∧ cls (π₀.mk v) = homMk b) :
    OnPoints t e := by
  intro a
  obtain ⟨v,hv⟩ := onto (homMk a)
  obtain ⟨w,rfl⟩ := surj v
  obtain ⟨u,rfl⟩ := π₀.mk_surjective w
  obtain ⟨b,hb,h⟩ := reads (q.app _ u)
  have eq : d ≫ edgeRestriction C 0 = line R ≫ act (SSet.yonedaEquiv.symm e.edge) := by
    apply uncurry_injective
    rw [r,act,uncurry_natural_right,line,uncurry_curry]
  have k := mapFactor t e p q d l eq m u
  rw [← hv,show cls (mapπ₀ q (π₀.mk u)) = _ from h]
  refine ⟨_,k.trans (congrArg homMk (Edge.ext ?_))⟩
  change readSimplex (SSet.const (X := pt) u ≫ q ≫ forgetEndpoints _ _) = b.edge
  rw [const_comp,hb]; rfl

/-- Descend the component and based group bijections across the universe lift. -/
lemma reflectLift {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : SphereIso (uliftFunctor.{u+1,u}.map f))
    (lower : ∀ (Z : SSet.{u}) (n : ℕ) (x : Vertex Z),
      homotopyGroup n (C := uliftFunctor.{u+1,u}.obj Z) ⟨x⟩ → homotopyGroup n x)
    (bij : ∀ Z n x, Function.Bijective (lower Z n x))
    (nat : ∀ n x a, lower Y n (f.app _ x) (onGroup (uliftFunctor.map f) n ⟨x⟩ a) =
      onGroup f n x (lower X n x a)) :
    SphereIso f := by
  have all (n : ℕ) (x : Vertex X) : Function.Bijective (onGroup f n x) := by
    apply (Function.Bijective.of_comp_iff _ (bij X n x)).mp
    have w := (bij Y n (f.app _ x)).comp (h.all n ⟨x⟩)
    rwa [show lower Y n (f.app _ x) ∘ onGroup (uliftFunctor.map f) n ⟨x⟩ =
      onGroup f n x ∘ lower X n x from funext (nat n x)] at w
  refine ⟨⟨?_,?_⟩,fun n x => all _ x⟩
  · intro a b e
    obtain ⟨x,rfl⟩ := π₀.mk_surjective a
    obtain ⟨y,rfl⟩ := π₀.mk_surjective b
    apply (point_eq x x y).mp
    apply (all 0 x).injective
    rw [onPoint,onPoint,point_eq]; exact e
  · intro a
    obtain ⟨y,rfl⟩ := π₀.mk_surjective a
    obtain ⟨b,hb⟩ := h.1.surjective (π₀.mk ⟨y⟩)
    obtain ⟨⟨x⟩,rfl⟩ := π₀.mk_surjective b
    let down : π₀ (uliftFunctor.{u+1,u}.obj Y) → π₀ Y :=
      π₀.lift (fun z => π₀.mk z.down) (fun _ _ e => π₀.sound
        (Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
    exact ⟨π₀.mk x,congrArg down hb⟩

section Limits
variable {K Z : SSet.{v}} [Z.Quasicategory] {g : K ⟶ Z}

lemma limitByDiagonal (c : Vertex (Mot.cones g))
    (diag : ∀ x : Vertex Z,
      ∃ p : mappingSpace x c.val.1 ⟶ mappingSpace ((diagonal K Z).app _ x) ((diagonal K Z).app _ c.val.1),
        Mot.WeakEquivalence p ∧ p ≫ forgetEndpoints _ _ = forgetEndpoints x c.val.1 ≫ act (diagonal K Z))
    (post : ∀ x : Vertex (Mapping K Z),
      ∃ (p : mappingSpace x ((diagonal K Z).app _ c.val.1) ⟶ mappingSpace x (Named g))
        (t : mappingSpace x ((diagonal K Z).app _ c.val.1) ⟶ Tri (Mapping K Z)),
        Mot.WeakEquivalence p ∧ t ≫ edgeRestriction _ 0 = SSet.const c.val.2 ∧
        t ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
        t ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _) :
    IsLimit g c := by
  apply (MotMappingExistence.isLimit_iff _ _).mpr
  intro x
  obtain ⟨u,hu,eu⟩ := diag x
  obtain ⟨w,τ,hw,a,b,d⟩ := post ((diagonal K Z).app _ x)
  have : (Mapping K Z).Quasicategory := MotMappingCore.exponentials.2 _ _
  have := mappingKan x c.val.1
  have := mappingKan ((diagonal K Z).app _ x) ((diagonal K Z).app _ c.val.1)
  have := mappingKan ((diagonal K Z).app _ x) (Named g)
  exact ⟨u ≫ w,u ≫ τ,(weakIso _).mpr (((weakIso _).mp hu).comp ((weakIso _).mp hw)),
    by rw [Category.assoc,a,comp_const],by rw [Category.assoc,b,eu],by rw [Category.assoc,d,Category.assoc]⟩
end Limits

end Higher
end GeoVolumeTwo.MotCoherentDetection

namespace GeoVolumeTwo.MotCoherentDetection.Higher
open Mot SSet MotMappingCore MotMappingCore.Pointwise
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan Mot.Kan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MotSite Mot.Motivic Components

variable {k : Type u} [Field k] {M : Model k} {D : Components.Family k}

lemma evalArrow (E : TestArrow M D) (X : Site k) :
    SSet.yonedaEquiv.symm (atStage E.edge (node X)).edge =
      SSet.yonedaEquiv.symm E.edge.edge ≫ MappingCore.evaluate Spaces (node X) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

lemma goodMapCone {Z : SSet.{u+1}} [Z.Quasicategory] {K : SSet.{u+1}}
    (s : K ⟶ I) (c : Vertex (Mot.cones s)) (e : I ⟶ Z)
    (all : ∀ a, Good (e.app (op ⦋1⦌) a))
    (evMap : ∀ j : Vertex K, (ihom K).map e ≫ MappingCore.evaluate Z j =
      MappingCore.evaluate I j ≫ e) :
    Good (ray ((mapCone s e).app _ c)).edge := by
  rw [mappedRay]
  apply detect
  intro j
  rw [← NatTrans.comp_app_apply,evMap]
  exact all _

lemma evaluateComparison {K : SSet.{u+1}} (s : K ⟶ I) (c : Vertex (Mot.cones s))
    (e : I ⟶ P k) (X : Site k) (t : Vertex Spaces.{u})
    (d : Vertex (Mot.cones (s ≫ e))) (a : Edge ((mapCone s e).app _ c) d)
    (hl : IsLimit _ ((mapCone (s ≫ e) (MappingCore.evaluate Spaces (node X))).app _ d))
    (hp : OnPoints t ((a.map (first _ _)).map (MappingCore.evaluate Spaces (node X))))
    (eq : (mapCone s (e ≫ MappingCore.evaluate Spaces (node X))).app _ c =
      (mapCone (s ≫ e) (MappingCore.evaluate Spaces (node X))).app _ ((mapCone s e).app _ c)) :
    ∃ (v : Vertex (Mot.cones (s ≫ e ≫ MappingCore.evaluate Spaces (node X))))
      (_ : IsLimit _ v) (b : Edge ((mapCone s (e ≫ MappingCore.evaluate Spaces (node X))).app _ c) v),
      OnPoints t (b.map (first _ _)) := by
  rw [eq]
  exact ⟨_,hl,a.map (mapCone _ (MappingCore.evaluate Spaces (node X))),hp⟩

lemma sourceSurj {t x y : Vertex Spaces.{u}} (e : Edge x y)
    (points : ∀ z : Vertex Spaces.{u}, uliftFunctor.{u+1,u}.obj (Filtered.Obj z) ⟶ mappingSpace t z)
    (iso : ∀ z, SphereIso (points z))
    (rise : ∀ (p : Vertex (Filtered.Obj x)) (q : Vertex (Filtered.Obj y)),
      π₀.mk ((Filtered.action e).app _ p) = π₀.mk q →
      π₀.mk ((uliftFunctor.{u+1,u}.map (Filtered.action e)).app _ ⟨p⟩) =
        π₀.mk (X := uliftFunctor.{u+1,u}.obj (Filtered.Obj y)) ⟨q⟩)
    (h : Function.Surjective (push e)) :
    Function.Surjective (mapπ₀ (uliftFunctor.{u+1,u}.map (Filtered.action e) ≫ points y)) := by
  rw [compZero]
  apply (iso y).1.surjective.comp
  intro a
  obtain ⟨⟨q⟩,rfl⟩ := π₀.mk_surjective a
  obtain ⟨b,hb⟩ := h (π₀.mk q)
  obtain ⟨p,rfl⟩ := π₀.mk_surjective b
  exact ⟨π₀.mk ⟨p⟩,rise p q hb⟩

section Germ

/-- The shape is a partial prism. Its inclusion in the full prism is anodyne,
so restriction into a Kan complex preserves the weak diagonal comparison. -/
lemma shellLimit (n : ℕ) {g : (shell.{u+1} n : SSet) ⟶ Spaces.{u}}
    (c : Vertex (Mot.cones g)) (h : Good (ray c).edge) : IsLimit _ c := by
  have := MotMappingCore.spaces.{u}.1
  apply limitByDiagonal c
  · intro x
    have := mappingKan x c.val.1
    exact diagonalComparison _ _ _
      (shellDiagonal n _ (Contracted.weakDiag (fullContract n) _))
      (Contracted.constMapsEval x c.val.1)
  · intro x
    exact Contracted.post x c.val.2 h (congrArg Prod.fst c.property.symm)
      (congrArg Prod.snd c.property.symm)

lemma germShell (E : TestArrow M D) (n : ℕ) (s : (shell.{u+1} n : SSet) ⟶ I)
    (c : Vertex (Mot.cones s)) :
    ConeTest.Germwise (F := s ≫ ConeTest.arrowDiagram E) D
      ((mapCone s (ConeTest.arrowDiagram E)).app _ c) := by
  have := MotMappingCore.spaces.{u}.1
  intro X x
  rw [← composeCone]
  let e := ConeTest.arrowDiagram E ≫ Components.restrict x ≫ D X x
  have h : Good (SSet.yonedaEquiv e) := by
    unfold e ConeTest.arrowDiagram
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact E.germ X x E.edge.edge (Set.mem_singleton _)
  exact shellLimit n _ (goodMapCone s c e (Contracted.allGood e h)
    (fun j => Contracted.evalMap j e))
end Germ

section Points
open Mot.CompactPoint
variable (t : Vertex Spaces.{u}) (ht : Diagram.objectSpace t = 𝟙_ SSet)
include ht

/-- Component surjectivity gives factorizations in the homotopy category
out of the chosen terminal space, by the stage composition triangle. -/
lemma ontoPoints {x y : Vertex Spaces.{u}} (e : Edge x y) (h : Function.Surjective (push e)) :
    OnPoints t e := by
  have := MotMappingCore.spaces.{u}.1
  refine onPointsOfTriangle t e (points t x) (CompactPoint.map (Filtered.action e) ≫ points t y)
    (stageTriangle t e) (stageLeft t e) (stageRight t e) (stageDiag t e)
    (sourceSurj e (points t) (pointIso t ht) (raise_components _) h)
    MotCompact.classOf MotCompact.fullClass ?_
  intro v
  exact ⟨MotCompact.edge v,rfl,rfl⟩

lemma weakFromSections {x y : Vertex Spaces.{u}} (e : Edge x y)
    (h : SectionsExtend t (SSet.yonedaEquiv.symm e.edge)) :
    Mot.WeakEquivalence (Filtered.action e) := by
  have := MotMappingCore.spaces.{u}.1
  have : (Filtered.Obj x).KanComplex := (x.ob 0).property
  have : (Filtered.Obj y).KanComplex := (y.ob 0).property
  have a : SphereIso (CompactPoint.map (Filtered.action e) ≫ points t y) :=
    isoByTriangle t _ (valueEdge e).1 (valueEdge e).2 h (points t x) _
      (stageTriangle t e) (stageLeft t e) (stageRight t e) (stageDiag t e) (pointIso t ht x)
  apply (weakIso _).mpr
  refine reflectLift _ (MotLocal.cancelPost a (pointIso t ht y))
    (fun _ n z => lowerGroup n z) ?_ (lower_map _)
  intro Z n z
  refine ⟨lower_inj _ _,?_⟩
  intro b
  obtain ⟨d,rfl⟩ := Quot.exists_rep b
  exact ⟨raiseGroup n z (Quot.mk _ d),rfl⟩

/-- Apply the component hypothesis to the comparison of cones, for
each partial prism separately. Evaluation preserves the chosen limit. -/
lemma allSections (hd : Colimits D) (h : ComponentSurj M D) (E : TestArrow M D) (X : Site k) :
    SectionsExtend t (SSet.yonedaEquiv.symm (atStage E.edge (node X)).edge) := by
  have := MotMappingCore.spaces.{u}.1
  rw [evalArrow]
  apply byComparison _ _ (commuteOfFaces (C := Spaces.{u}) Components.faces)
  intro n c
  let s := (shell.{u+1} n).ι ≫ snd _ _
  let e := ConeTest.arrowDiagram E
  obtain ⟨d,hd'⟩ := ConeTest.limitExists (s ≫ e)
  obtain ⟨a⟩ := ConeTest.factor ((mapCone s e).app _ c) d hd'
  have surj := ConeTest.coneSurjectiveOfComponentSurj (F := s ≫ e) M D hd h
    (fun j => ConeTest.localArrow E (s.app _ j)) (germShell E n s c)
    (ConeTest.localArrow E c.val.1) hd' a X
  exact evaluateComparison s c e X t d a ((evaluationLimit _ (by infer_instance) d).mp hd' (node X))
    (ontoPoints t ht _ surj) (composeCone _ _ _ _)
end Points
end GeoVolumeTwo.MotCoherentDetection.Higher

namespace GeoVolumeTwo.MotCoherentDetection
theorem higher : Expected.higher.{u} := by
  intro k _ M D hd h E X
  obtain ⟨t,ht⟩ := MotMappingExistence.pointExists.{u}
  exact Higher.weakFromSections t ht _ (Higher.allSections t ht hd h E X)
end GeoVolumeTwo.MotCoherentDetection
