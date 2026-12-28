import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanWhitehead
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InertSquares
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operadic
open Specs.JointFoundations.FND08.WideComposition
namespace JointFoundations.FND08.InertSquares
noncomputable section
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] uliftCategory
variable {E T R : SSet.{u}} {m n : FinStar} {p : E ⟶ Base} {a : m ⟶ n}
open WideComposition WideKan
/-- The two copies A and B of Δ[2] in the square have common long edge.
On either copy the sum of the two coordinates recovers the simplex in Δ[2]. -/
abbrev Sq := (Δ[1] ⊗ Δ[1] : SSet.{u})
abbrev A := half.{u} 1 0
abbrev B := half.{u} 0 1

section
variable {i : SimplexCategoryᵒᵖ}
def sumPt (s : Sq.obj i) : (Δ[2] : SSet.{u}).obj i :=
  SSet.stdSimplex.objMk (prodStdSimplex.orderHomOfSimplex s rfl)

lemma sumA (x : (Δ[2] : SSet.{u}).obj i) : sumPt (A.app i x) = x := by
  apply SSet.stdSimplex.ext
  intro t
  have h : ∀ z : Fin 3, ((SimplexCategory.σ (1 : Fin 2)).toOrderHom z).val +
      ((SimplexCategory.σ (0 : Fin 2)).toOrderHom z).val = z.val := by decide
  exact Fin.ext (h (SSet.stdSimplex.asOrderHom x t))

lemma sumB (x : (Δ[2] : SSet.{u}).obj i) : sumPt (B.app i x) = x := by
  apply SSet.stdSimplex.ext
  intro t
  have h : ∀ z : Fin 3, ((SimplexCategory.σ (0 : Fin 2)).toOrderHom z).val +
      ((SimplexCategory.σ (1 : Fin 2)).toOrderHom z).val = z.val := by decide
  exact Fin.ext (h (SSet.stdSimplex.asOrderHom x t))

private def addCoord (x y : Fin 2) : Fin 3 := ⟨x.val + y.val, by omega⟩

lemma cover (s : Sq.obj i) : A.app i (sumPt s) = s ∨ B.app i (sumPt s) = s := by
  have h : ∀ x y : Fin 2, y ≤ x →
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom (addCoord x y) = x ∧
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom (addCoord x y) = y := by decide
  by_cases e : ∀ t, SSet.stdSimplex.asOrderHom s.2 t ≤ SSet.stdSimplex.asOrderHom s.1 t
  · left
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun t => (h _ _ (e t)).1)
      (SSet.stdSimplex.ext _ _ fun t => (h _ _ (e t)).2)
  push Not at e
  obtain ⟨j,hj⟩ := e
  have l (t) : SSet.stdSimplex.asOrderHom s.1 t ≤ SSet.stdSimplex.asOrderHom s.2 t := by
    rcases le_total t j with ht|ht
    · have := (SSet.stdSimplex.asOrderHom s.1).monotone ht
      omega
    · have := (SSet.stdSimplex.asOrderHom s.2).monotone ht
      omega
  have k : ∀ x y : Fin 2, x ≤ y →
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom (addCoord x y) = x ∧
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom (addCoord x y) = y := by decide
  right
  exact Prod.ext (SSet.stdSimplex.ext _ _ fun t => (k _ _ (l t)).1)
    (SSet.stdSimplex.ext _ _ fun t => (k _ _ (l t)).2)

lemma overlap (x : (Δ[2] : SSet.{u}).obj i) (h : A.app i x = B.app i x) :
    ∃ z, (SSet.stdSimplex.δ (1 : Fin 3)).app i z = x := by
  refine ⟨(A.app i x).1, SSet.stdSimplex.ext _ _ fun t => ?_⟩
  have k : ∀ z : Fin 3, (SimplexCategory.σ (1 : Fin 2)).toOrderHom z =
      (SimplexCategory.σ (0 : Fin 2)).toOrderHom z →
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom
        ((SimplexCategory.σ (1 : Fin 2)).toOrderHom z) = z := by decide
  exact k (SSet.stdSimplex.asOrderHom x t)
    (congrArg (fun s : Sq.obj i => SSet.stdSimplex.asOrderHom s.1 t) h)

variable (f g : T ⊗ Δ[2] ⟶ E)
open Classical in
def glued (t : T.obj i) (s : Sq.obj i) :=
  if A.app i (sumPt s) = s then f.app i (t,sumPt s) else g.app i (t,sumPt s)

lemma gluedA (t : T.obj i) (x : (Δ[2] : SSet.{u}).obj i) :
    glued f g t (A.app i x) = f.app i (t,x) := by unfold glued; rw [sumA x,ite_eq_left rfl]

variable (h : side 1 f = side 1 g)
include h in
lemma gluedB (t : T.obj i) (x : (Δ[2] : SSet.{u}).obj i) :
    glued f g t (B.app i x) = g.app i (t,x) := by
  unfold glued; rw [sumB x]
  split
  · next e =>
      obtain ⟨z,rfl⟩ := overlap x e
      exact congrArg (fun p => p.app i (t,z)) h
  · rfl

include h in
lemma glue : ∃ d : T ⊗ Sq ⟶ E, T ◁ A ≫ d = f ∧ T ◁ B ≫ d = g := by
  let d : T ⊗ Sq ⟶ E := {
    app i := TypeCat.ofHom fun x => glued f g x.1 x.2
    naturality := by
      intro i j k
      apply ConcreteCategory.hom_ext
      rintro ⟨t,s⟩
      change glued f g (T.map k t) (Sq.map k s) = E.map k (glued f g t s)
      rcases cover s with e|e
      · generalize sumPt s = x at e
        subst s
        rw [← NatTrans.naturality_apply,gluedA,gluedA]
        exact congrArg (fun a => a (t,x)) (f.naturality k)
      · generalize sumPt s = x at e
        subst s
        rw [← NatTrans.naturality_apply,gluedB f g h,gluedB f g h]
        exact congrArg (fun a => a (t,x)) (g.naturality k) }
  exact ⟨d,by ext i t; exact gluedA f g t.1 t.2,by ext i t; exact gluedB f g h t.1 t.2⟩

lemma sqExt {d e : T ⊗ Sq ⟶ E} (l : T ◁ A ≫ d = T ◁ A ≫ e)
    (r : T ◁ B ≫ d = T ◁ B ≫ e) : d = e := by
  ext i x
  rcases x with ⟨t,s⟩
  rcases cover s with h|h
  · generalize sumPt s = z at h
    subst s
    exact congrArg (fun p => p.app i (t,z)) l
  · generalize sumPt s = z at h
    subst s
    exact congrArg (fun p => p.app i (t,z)) r
end

lemma sideRes (k : Fin 3) (i : R ⟶ T) (d : T ⊗ Δ[2] ⟶ E) :
    side k (i ▷ Δ[2] ≫ d) = i ▷ Δ[1] ≫ side k d := by
  unfold side
  rw [whisker_exchange_assoc]

/-- The base is an ordinary nerve. To determine a prism from its short sides,
check its edges. A crossing over 02 factors through a triangle over 012. -/
lemma triBase {f g : T ⊗ Δ[2] ⟶ Base.{u}} (l : side 2 f = side 2 g)
    (r : side 0 f = side 0 g) : f = g := by
  apply Ordinary.extEdges
  rintro ⟨s,t⟩
  let b : Δ[1] ⟶ T := SSet.yonedaEquiv.symm s
  have shortEq (j : Fin 3) (h : side j f = side j g)
      (x : Δ[1] ⟶ T) (y : Δ[1] ⟶ Δ[1]) :
      lift x (y ≫ SSet.stdSimplex.δ j) ≫ f = lift x (y ≫ SSet.stdSimplex.δ j) ≫ g :=
    congrArg (fun z => lift x y ≫ z) h
  have diagEq : lift b (SSet.stdSimplex.δ (1 : Fin 3)) ≫ f =
      lift b (SSet.stdSimplex.δ (1 : Fin 3)) ≫ g := by
    let c := SSet.stdSimplex.σ (1 : Fin 2) ≫ b
    have h : lift c (𝟙 Δ[2]) ≫ f = lift c (𝟙 Δ[2]) ≫ g := by
      apply Recovery.horn_inj (i := (1 : Fin 3)) (by decide) (by decide)
      apply horn₂₁.isPushout.hom_ext
      · rw [horn.ι_ι_assoc,horn.ι_ι_assoc]
        exact shortEq 2 l (SSet.stdSimplex.δ 2 ≫ c) (𝟙 _)
      · rw [horn.ι_ι_assoc,horn.ι_ι_assoc]
        exact shortEq 0 r (SSet.stdSimplex.δ 0 ≫ c) (𝟙 _)
    have e : SSet.stdSimplex.δ (1 : Fin 3) ≫ c = b :=
      SSet.stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2)) b
    rw [← e]
    exact congrArg (fun z => SSet.stdSimplex.δ 1 ≫ z) h
  have w : lift b (SSet.yonedaEquiv.symm t) ≫ f = lift b (SSet.yonedaEquiv.symm t) ≫ g := by
    have h : ∀ z : ⦋1⦌ ⟶ ⦋2⦌, (∃ y : ⦋1⦌ ⟶ ⦋1⦌, z = y ≫ SimplexCategory.δ 2) ∨
        (∃ y : ⦋1⦌ ⟶ ⦋1⦌, z = y ≫ SimplexCategory.δ 0) ∨ z = SimplexCategory.δ 1 := by
      intro z
      have hz := z.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
      by_cases he : z.toOrderHom 1 ≤ (1 : Fin 3)
      · refine Or.inl ⟨z ≫ SimplexCategory.σ 1,?_⟩
        have k : ∀ i : Fin 3, i ≤ 1 → i = (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((SimplexCategory.σ (1 : Fin 2)).toOrderHom i) := by decide
        ext t : 3
        exact k _ (le_trans (z.toOrderHom.monotone (Fin.le_last t)) he)
      by_cases hl : (1 : Fin 3) ≤ z.toOrderHom 0
      · refine Or.inr (Or.inl ⟨z ≫ SimplexCategory.σ 0,?_⟩)
        have k : ∀ i : Fin 3, 1 ≤ i → i = (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((SimplexCategory.σ (0 : Fin 2)).toOrderHom i) := by decide
        ext t : 3
        exact k _ (le_trans hl (z.toOrderHom.monotone (Fin.zero_le t)))
      right; right
      ext t : 3
      fin_cases t
      · change z.toOrderHom 0 = (0 : Fin 3); exact (show ∀ i : Fin 3, ¬1 ≤ i → i = 0 by decide) _ hl
      · change z.toOrderHom 1 = (2 : Fin 3); exact (show ∀ i : Fin 3, ¬i ≤ 1 → i = 2 by decide) _ he
    change lift b (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv t)) ≫ f = _
    change _ = lift b (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv t)) ≫ g
    rcases h (SSet.stdSimplex.objEquiv t) with ⟨y,hy⟩|⟨y,hy⟩|hy
    · rw [hy,Functor.map_comp]
      exact shortEq 2 l _ _
    · rw [hy,Functor.map_comp]
      exact shortEq 0 r _ _
    · rw [hy]
      exact diagEq
  have e : lift b (SSet.yonedaEquiv.symm t) = (yonedaEquiv (X := T ⊗ Δ[2]) (n := ⦋1⦌)).symm (s,t) := by
    rfl
  rw [e,yonedaEquiv_symm_comp,yonedaEquiv_symm_comp] at w
  exact SSet.yonedaEquiv.symm.injective w

variable {x y z : E _⦋0⦌}

/-- Adjunction for the relative wide mapping space, with the whole prism over a. -/
def PathOver (f : T ⊗ Δ[1] ⟶ E) (x y : E _⦋0⦌) (p : E ⟶ Base) (a : m ⟶ n) :=
  (ι₀ ≫ f = SSet.const x ∧ ι₁ ≫ f = SSet.const y) ∧ f ≫ p = snd _ _ ≫ line a

def readM (f : T ⟶ M p x y a) := (f ≫ (relative p x y a).ι) ▷ Δ[1] ≫ ev x y

lemma readRes (i : R ⟶ T) (f : T ⟶ M p x y a) :
    readM (i ≫ f) = i ▷ Δ[1] ≫ readM f := by
  unfold readM
  rw [Category.assoc,comp_whiskerRight,Category.assoc]

lemma readS {j : SimplexCategory} (s : (M p x y a).obj (op j)) :
    readM (SSet.yonedaEquiv.symm s) = s.val.val := by
  unfold readM
  rw [yonedaEquiv_symm_comp,ev_simplex]
  rfl

lemma readInj (f g : T ⟶ M p x y a) (h : readM f = readM g) : f = g :=
  (cancel_mono (relative p x y a).ι).mp (ev_injective _ _ h)

lemma readOK (f : T ⟶ M p x y a) : PathOver (readM f) x y p a := by
  refine ⟨endpoints (fixed _),?_⟩
  ext i s
  rcases s with ⟨t,w⟩
  have h : (f.app i t).val.val ≫ p = snd _ _ ≫ line a := (f.app i t).property
  exact congrArg (fun d => d.app i (SSet.stdSimplex.objEquiv.symm (𝟙 i.unop),w)) h

lemma writeM {d : T ⊗ Δ[1] ⟶ E} (h : PathOver d x y p a) :
    ∃ f : T ⟶ M p x y a, readM f = d := by
  have ok {i : SimplexCategory} (t : T.obj (op i)) :
      PathOver (SSet.yonedaEquiv.symm t ▷ Δ[1] ≫ d) x y p a := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [ι₀_comp_assoc,h.1.1,comp_const]
    · rw [ι₁_comp_assoc,h.1.2,comp_const]
    · rw [Category.assoc,h.2]; simp
  let f : T ⟶ M p x y a := {
    app i := TypeCat.ofHom fun t => ⟨⟨_,(ok t).1⟩,(ok t).2⟩
    naturality := by
      intro i j k
      apply ConcreteCategory.hom_ext
      intro t
      apply Subtype.ext
      apply Subtype.ext
      change SSet.yonedaEquiv.symm (T.map k t) ▷ Δ[1] ≫ d =
        SSet.stdSimplex.map k.unop ▷ Δ[1] ≫ SSet.yonedaEquiv.symm t ▷ Δ[1] ≫ d
      rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_naturality_left]; rfl }
  refine ⟨f,?_⟩
  ext ⟨i⟩ s
  obtain ⟨t,w⟩ := s
  change d.app _ ((SSet.yonedaEquiv.symm t).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 i)),w) = _
  erw [yonedaEquiv_symm_app_id]
  rfl

lemma Mkan [Quasicategory E] (p : E ⟶ Base) (x y : E _⦋0⦌) (a : m ⟶ n) :
    KanComplex (M p x y a) := by
  apply KanComplex.iff.mpr
  intro d k f hf
  let j := (⊥ : (Δ[1] : SSet.{u}).Subcomplex).ι
  obtain ⟨z,hz,_,hr,he⟩ := fixedOverNerve p (line a) j (rows x y) d k (readM hf.desc)
    (SSet.const x) (by ext i s; exact False.elim s.2.property)
    (fixed _) (by intro v; exact False.elim (yonedaEquiv v).property)
    (readOK hf.desc).2 (by ext i s; exact False.elim s.2.property)
  obtain ⟨g,hg⟩ := writeM (d := z) (x := x) (y := y) (p := p) (a := a) ⟨endpoints hr,he⟩
  have h : Λ[d+1,k].ι ≫ g = hf.desc := readInj _ _ (by rw [readRes,hg,hz])
  refine ⟨g,fun i hi => ?_⟩
  rw [← horn.ι_ι_assoc k i hi,h,hf.ι_desc]

def bar (e : Edge x y) (T : SSet.{u}) := snd T Δ[1] ≫ SSet.yonedaEquiv.symm e.edge

lemma barRes (e : Edge x y) (i : R ⟶ T) : i ▷ Δ[1] ≫ bar e T = bar e R := by
  simp [bar]

lemma barEnds (e : Edge x y) (T : SSet.{u}) :
    ι₀ ≫ bar e T = SSet.const x ∧ ι₁ ≫ bar e T = SSet.const y := by
  have h := (WideComposition.pt e).property
  change ι₀ ≫ (WideComposition.pt e).val = _ ∧ ι₁ ≫ (WideComposition.pt e).val = _ at h
  rw [pt_val] at h
  exact ⟨congrArg (fun d => stdSimplex.isTerminalObj₀.from T ≫ d) h.1,
    congrArg (fun d => stdSimplex.isTerminalObj₀.from T ≫ d) h.2⟩

def plane (a : m ⟶ n) := SSet.stdSimplex.σ (1 : Fin 2) ≫ line.{u} a

lemma planeFaces (a : m ⟶ n) :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ plane.{u} a = line a ∧
    SSet.stdSimplex.δ (1 : Fin 3) ≫ plane.{u} a = line a ∧
    SSet.stdSimplex.δ (0 : Fin 3) ≫ plane.{u} a = SSet.const (Specs.JointFoundations.FND08.Operadic.pt n) := by
  refine ⟨SSet.stdSimplex.δ_comp_σ_succ_assoc (i := (1 : Fin 2)) _,
    SSet.stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2)) _,?_⟩
  have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i; fin_cases i <;> rfl
  unfold plane
  rw [← Category.assoc,h,Category.assoc]
  rw [show SSet.stdSimplex.δ (0 : Fin 2) ≫ line.{u} a = SSet.const (Specs.JointFoundations.FND08.Operadic.pt n) by
    unfold line
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,Edge.tgt_eq,yonedaEquiv_symm_zero],comp_const]

lemma sidePlane (T : SSet.{u}) (k : Fin 3) (d : Δ[2] ⟶ Base.{u}) :
    side k (snd T _ ≫ d) = snd _ _ ≫ SSet.stdSimplex.δ k ≫ d := by simp [side]

lemma overPlane (d : T ⊗ Δ[2] ⟶ E)
    (l : side 2 d ≫ p = snd _ _ ≫ line a)
    (r : side 0 d ≫ p = SSet.const (Specs.JointFoundations.FND08.Operadic.pt n)) :
    d ≫ p = snd _ _ ≫ plane a := by
  apply triBase
  · rw [sidePlane,(planeFaces a).1]
    exact l
  · rw [sidePlane,(planeFaces a).2.2,comp_const]
    exact r

abbrev star (n : FinStar) := Specs.JointFoundations.FND08.Operadic.pt.{u} n

lemma lineId (n : FinStar) : line.{u} (𝟙 n) = SSet.const (star n) := by
  unfold line
  rw [show nerve.edgeMk (x := ULift.up n) (y := ULift.up n) (𝟙 n) =
    Edge.id (star n) from nerve.edgeMk_id _]
  rfl

lemma edgeLine (p : E ⟶ Base) (e : Edge x y) :
    SSet.yonedaEquiv.symm e.edge ≫ p = line (arrow p e) := by
  rw [yonedaEquiv_symm_comp]
  have aux {v w : Base.{u} _⦋0⦌} (d : Edge v w) :
      SSet.yonedaEquiv.symm d.edge = line (m := (nerveEquiv v).down) (n := (nerveEquiv w).down) (nerve.homEquiv d) := by
    obtain ⟨v,rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨w,rfl⟩ := nerveEquiv.symm.surjective w
    obtain ⟨b,rfl⟩ := nerve.edgeMk_surjective d
    rw [nerve.homEquiv_edgeMk]
    rfl
  exact aux (e.map p)

lemma edgeTarget (p : E ⟶ Base) (e : Edge x y) (h : SSet.yonedaEquiv.symm e.edge ≫ p = line a) :
    arity p y = n := by
  have w := congrArg (fun d => SSet.stdSimplex.δ (0 : Fin 2) ≫ d) h
  rw [← Category.assoc,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,e.tgt_eq,yonedaEquiv_symm_comp] at w
  rw [show SSet.stdSimplex.δ (0 : Fin 2) ≫ line.{u} a = SSet.yonedaEquiv.symm (star n) by
    unfold line
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,Edge.tgt_eq]] at w
  exact congrArg (fun d => (nerveEquiv d).down) (SSet.yonedaEquiv.symm.injective w)

abbrev fork (T : SSet.{u}) : IsPushout (T ◁ SSet.stdSimplex.δ (1 : Fin 2))
    (T ◁ SSet.stdSimplex.δ (1 : Fin 2)) (T ◁ horn₂₀.ι₀₁) (T ◁ horn₂₀.ι₀₂) :=
  horn₂₀.isPushout.map (tensorLeft T)

def trRows (x y z : E _⦋0⦌) (v : Δ[0] ⟶ Δ[2]) : E _⦋0⦌ :=
  ![x,y,z] (SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv v))

lemma forkRows (g : T ⊗ (Λ[2,0] : SSet) ⟶ E)
    (l : ι₀ ≫ T ◁ horn₂₀.ι₀₁ ≫ g = SSet.const x)
    (r : ι₁ ≫ T ◁ horn₂₀.ι₀₁ ≫ g = SSet.const y)
    (s : ι₁ ≫ T ◁ horn₂₀.ι₀₂ ≫ g = SSet.const z) :
    FixedRows g (fun a => trRows x y z (a ≫ Λ[2,0].ι)) := by
  intro v
  let i := SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (v ≫ Λ[2,0].ι))
  have e : v ≫ Λ[2,0].ι = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := by
    simp only [i,Equiv.symm_apply_apply,← yonedaEquiv_symm_zero]
  change _ = SSet.const (![x,y,z] i)
  generalize i = k at *
  fin_cases k
  · have w : v = SSet.stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁ := by
      apply (cancel_mono Λ[2,0].ι).mp
      rw [e,Category.assoc,horn.ι_ι]; apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [w,whiskerLeft_comp,Category.assoc,SSet.stdSimplex.δ_one_eq_const]
    exact congrArg (fun d => fst T Δ[0] ≫ d) l
  · have w : v = SSet.stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ := by
      apply (cancel_mono Λ[2,0].ι).mp
      rw [e,Category.assoc,horn.ι_ι]; apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [w,whiskerLeft_comp,Category.assoc,SSet.stdSimplex.δ_zero_eq_const]
    exact congrArg (fun d => fst T Δ[0] ≫ d) r
  · have w : v = SSet.stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ := by
      apply (cancel_mono Λ[2,0].ι).mp
      rw [e,Category.assoc,horn.ι_ι]; apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
    rw [w,whiskerLeft_comp,Category.assoc,SSet.stdSimplex.δ_zero_eq_const]
    exact congrArg (fun d => fst T Δ[0] ≫ d) s

lemma fullRows (d : T ⊗ Δ[2] ⟶ E)
    (l : ι₀ ≫ side 2 d = SSet.const x)
    (r : ι₁ ≫ side 2 d = SSet.const y)
    (s : ι₁ ≫ side 1 d = SSet.const z) : FixedRows d (trRows x y z) := by
  intro v
  have h : Subcomplex.range v ≤ Λ[2,0] := by
    rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff,horn_obj_zero]
    trivial
  have w := forkRows (T ◁ Λ[2,0].ι ≫ d) (x := x) (y := y) (z := z)
    (by rw [← whiskerLeft_comp_assoc,horn.ι_ι]; exact l)
    (by rw [← whiskerLeft_comp_assoc,horn.ι_ι]; exact r)
    (by rw [← whiskerLeft_comp_assoc,horn.ι_ι]; exact s) (Subcomplex.lift v h)
  rw [← whiskerLeft_comp_assoc,Subcomplex.lift_ι] at w
  exact w

/-- For the diagonal projection, the sides 01 and 02 are prescribed.
Glue them on Λ[2,0] and use fixed vertices over the nerve to fill parameter horns. -/
lemma extendFork [Quasicategory E] (k : ℕ) (i : Fin (k+2))
    (d : (Λ[k+1,i] : SSet) ⊗ Δ[2] ⟶ E) (e : Edge x y) (q : Δ[k+1] ⊗ Δ[1] ⟶ E)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a)
    (hq : PathOver q x z p a)
    (hd : d ≫ p = snd _ _ ≫ plane a)
    (l : side 2 d = bar e _) (r : side 1 d = Λ[k+1,i].ι ▷ _ ≫ q) :
    ∃ t : Δ[k+1] ⊗ Δ[2] ⟶ E, Λ[k+1,i].ι ▷ _ ≫ t = d ∧
      side 2 t = bar e _ ∧ side 1 t = q ∧ t ≫ p = snd _ _ ≫ plane a := by
  let D := (Δ[k+1] : SSet.{u})
  let H := (Λ[k+1,i] : SSet.{u})
  have w : D ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ bar e D =
      D ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ q := by
    rw [SSet.stdSimplex.δ_one_eq_const]
    exact congrArg (fun b => fst D Δ[0] ≫ b) ((barEnds e D).1.trans hq.1.1.symm)
  let g := (fork D).desc _ _ w
  have hg : D ◁ horn₂₀.ι₀₁ ≫ g = bar e D := IsPushout.inl_desc _ _ _ _
  have hg' : D ◁ horn₂₀.ι₀₂ ≫ g = q := IsPushout.inr_desc _ _ _ _
  have W : H ◁ Λ[2,0].ι ≫ d = Λ[k+1,i].ι ▷ _ ≫ g := by
    apply (fork H).hom_ext
    · rw [whisker_exchange_assoc,hg,barRes,← whiskerLeft_comp_assoc,horn.ι_ι]
      exact l
    · rw [whisker_exchange_assoc,hg',← whiskerLeft_comp_assoc,horn.ι_ι]
      exact r
  have G : g ≫ p = snd D _ ≫ Λ[2,0].ι ≫ plane a := by
    apply (fork D).hom_ext
    · rw [← Category.assoc,hg,bar,Category.assoc,he]
      simp only [whiskerLeft_snd_assoc, horn.ι_ι_assoc,(planeFaces a).1]
    · rw [← Category.assoc,hg',hq.2]
      simp only [whiskerLeft_snd_assoc, horn.ι_ι_assoc,(planeFaces a).2.1]
      rfl
  obtain ⟨t,ht,ht',_,hp⟩ := fixedOverNerve p (plane a) Λ[2,0].ι (trRows x y z)
    k i d g W (fullRows d (by rw [l]; exact (barEnds e _).1)
      (by rw [l]; exact (barEnds e _).2) (by rw [r,ι₁_comp_assoc,hq.1.2,comp_const]))
    (forkRows g (by rw [hg]; exact (barEnds e _).1) (by rw [hg]; exact (barEnds e _).2)
      (by rw [hg',hq.1.2])) hd G
  rw [← ht',← whiskerLeft_comp_assoc,horn.ι_ι] at hg hg'
  exact ⟨t,ht,hg,hg',hp⟩

section
variable (p : E ⟶ Base) (e : Edge x y) (z : E _⦋0⦌) (n : FinStar)
abbrev G (p : E ⟶ Base) (y z : E _⦋0⦌) (n : FinStar) := M p y z (𝟙 n)
def pair : G p y z n ⟶ Pair x y z :=
  lift (SSet.const (WideComposition.pt e)) (relative p y z (𝟙 n)).ι
/-- Triangles with first side e and second side an arrow in the target fiber. -/
abbrev P := pullback (short x y z) (pair p e z n)
abbrev proj : P p e z n ⟶ G p y z n := pullback.snd _ _
abbrev tr : P p e z n ⟶ Tri x y z := pullback.fst _ _
def triangle := tr p e z n ▷ Δ[2] ≫ evalTri x y z
end

variable {e : Edge x y}
lemma leftSide (p : E ⟶ Base) (e : Edge x y) (z : E _⦋0⦌) (n : FinStar) :
    side 2 (triangle p e z n) = bar e _ := by
  change (pullback.fst (short x y z) (pair p e z n) ≫ short x y z ≫ fst _ _) ▷ Δ[1] ≫ ev x y = _
  rw [pullback.condition_assoc]; unfold pair; rw [lift_fst,comp_const]
  have h : (SSet.const (X := P p e z n) (WideComposition.pt e)) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (WideComposition.pt e) := by
    rw [yonedaEquiv_symm_zero,comp_const]
  rw [h,comp_whiskerRight,Category.assoc,ev_simplex,pt_val]
  simp [bar]; rfl

lemma rightSide (p : E ⟶ Base) (e : Edge x y) (z : E _⦋0⦌) (n : FinStar) :
    side 0 (triangle p e z n) = readM (proj p e z n) := by
  change (pullback.fst (short x y z) (pair p e z n) ≫ short x y z ≫ snd _ _) ▷ Δ[1] ≫ ev y z = _
  rw [pullback.condition_assoc]; unfold pair; rw [lift_snd]
  rfl

lemma trBase (z : E _⦋0⦌) (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a) :
    triangle p e z n ≫ p = snd _ _ ≫ plane a := by
  apply overPlane
  · rw [leftSide,bar,Category.assoc,he]
  · rw [rightSide,(readOK _).2,lineId,comp_const]

lemma diagonalExists (z : E _⦋0⦌) (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a) :
    ∃ f : P p e z n ⟶ M p x z a, readM f = side 1 (triangle p e z n) := by
  apply writeM
  constructor
  · exact fixedLong _ (by rw [leftSide]; exact (barEnds e _).1)
      (by rw [rightSide]; exact (readOK _).1.2)
  · unfold side
    rw [Category.assoc,trBase z he,whiskerLeft_snd_assoc,(planeFaces a).2.1]

lemma trInj {f g : T ⟶ P p e z n}
    (h : f ▷ Δ[2] ≫ triangle p e z n = g ▷ Δ[2] ≫ triangle p e z n) : f = g := by
  have l : f ≫ tr p e z n = g ≫ tr p e z n := by
    apply evalTri_inj
    rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc]
    exact h
  apply pullback.hom_ext l
  apply readInj
  rw [readRes,readRes,← rightSide,← sideRes,h,sideRes]

lemma pack {d : T ⊗ Δ[2] ⟶ E}
    (l : side 2 d = bar e T) (r : PathOver (side 0 d) y z p (𝟙 n)) :
    ∃ f : T ⟶ P p e z n, f ▷ Δ[2] ≫ triangle p e z n = d := by
  obtain ⟨g,hg⟩ := writeM r
  have w {i : SimplexCategory} (s : T.obj (op i)) :
      (tests x y z).holds i (SSet.yonedaEquiv.symm s ▷ Δ[2] ≫ d) := by
    let b := SSet.yonedaEquiv.symm s
    have h₁ : (wideTests x y).holds i (side 2 (b ▷ Δ[2] ≫ d)) := by
      rw [sideRes,l,barRes]
      exact barEnds e _
    have h₂ : (wideTests y z).holds i (side 0 (b ▷ Δ[2] ≫ d)) := by
      rw [sideRes,← hg,← readRes]
      exact (readOK _).1
    exact ⟨h₁,h₂,fixedLong _ h₁.1 h₂.2⟩
  let t : T ⟶ Tri x y z := {
    app i := TypeCat.ofHom fun s => ⟨_,w s⟩
    naturality := by
      intro i j k
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change SSet.yonedaEquiv.symm (T.map k s) ▷ Δ[2] ≫ d =
        SSet.stdSimplex.map k.unop ▷ Δ[2] ≫ SSet.yonedaEquiv.symm s ▷ Δ[2] ≫ d
      rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_naturality_left]; rfl }
  have ht : t ▷ Δ[2] ≫ evalTri x y z = d := by
    ext ⟨i⟩ s
    obtain ⟨s,w⟩ := s
    change d.app _ ((SSet.yonedaEquiv.symm s).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 i)),w) = _
    erw [yonedaEquiv_symm_app_id]
    rfl
  have eq : t ≫ short x y z = g ≫ pair p e z n := by
    apply CartesianMonoidalCategory.hom_ext
    · unfold pair
      rw [Category.assoc g, lift_fst,comp_const]
      apply ev_injective
      change side 2 (t ▷ Δ[2] ≫ evalTri x y z) = _
      rw [ht,l,← comp_const (SSet.stdSimplex.isTerminalObj₀.from T) (WideComposition.pt e),
        ← yonedaEquiv_symm_zero,comp_whiskerRight,Category.assoc,ev_simplex,pt_val]
      simp [bar]
    · unfold pair
      rw [Category.assoc g,lift_snd]
      apply ev_injective
      change side 0 (t ▷ Δ[2] ≫ evalTri x y z) = readM g
      rw [ht,hg]
  refine ⟨pullback.lift t g eq,?_⟩
  unfold triangle tr
  rw [← Category.assoc,← comp_whiskerRight,pullback.lift_fst,ht]

lemma forkPath {t : T ⊗ Δ[2] ⟶ E} (l : side 2 t = bar e T)
    (h : ι₁ ≫ side 1 t = SSet.const z) (b : t ≫ p = snd _ _ ≫ plane a) :
    PathOver (side 0 t) y z p (𝟙 n) := by
  refine ⟨⟨?_,h⟩,?_⟩
  · have w : ι₀ ≫ side 0 t = ι₁ ≫ side 2 t := by
      have e₀ : ι₀ ≫ T ◁ SSet.stdSimplex.δ (0 : Fin 3) =
          ι₁ ≫ T ◁ SSet.stdSimplex.δ (2 : Fin 3) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp; apply congrArg SSet.const; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
      unfold side
      rw [← Category.assoc,e₀,Category.assoc]
    rw [w,l,(barEnds e T).2]
  · unfold side
    rw [Category.assoc,b,whiskerLeft_snd_assoc,(planeFaces a).2.2,lineId,comp_const]

lemma diagFib [Quasicategory E] (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a)
    {f : P p e z n ⟶ M p x z a} (hf : readM f = side 1 (triangle p e z n)) :
    IsKanFibration f := by
  intro k i
  constructor
  intro g b sq
  have eq : g ≫ f = Λ[k+1,i].ι ≫ b := sq.w
  have r := congrArg readM eq
  rw [readRes,hf,← sideRes,readRes] at r
  obtain ⟨t,ht,l,s,hp⟩ := extendFork k i _ e _ he (readOK b)
    (by rw [Category.assoc,trBase z he]; simp)
    (by rw [sideRes,leftSide,barRes]) r
  obtain ⟨w,hw⟩ := pack l (forkPath (z := z) l (by rw [s]; exact (readOK b).1.2) hp)
  refine ⟨⟨⟨w,trInj ?_,readInj _ _ ?_⟩⟩⟩
  · change (Λ[k+1,i].ι ≫ w) ▷ _ ≫ _ = _
    rw [comp_whiskerRight,Category.assoc,hw,ht]
  · rw [readRes,hf,← sideRes,hw,s]

lemma projTriv [Quasicategory E] (p : E ⟶ Base) (e : Edge x y) (z : E _⦋0⦌) (n : FinStar) :
    IsTrivialKanFibration (proj p e z n) := by
  intro k
  have := WideComposition.trivial x y z k
  exact (IsPullback.of_hasPullback (short x y z) (pair p e z n)).hasLiftingProperty _

lemma kanOfTriv {X Y : SSet.{u}} (q : X ⟶ Y) (h : IsTrivialKanFibration q)
    [KanComplex Y] : KanComplex X := by
  apply KanComplex.iff.mpr
  intro d k f hf
  obtain ⟨g,hg⟩ := KanComplex.hornFilling (hf.desc ≫ q)
  have := liftsAllMonos q h Λ[d+1,k].ι
  let sq : CommSq hf.desc Λ[d+1,k].ι q g := ⟨hg⟩
  refine ⟨sq.lift,fun i hi => ?_⟩
  rw [← horn.ι_ι_assoc k i hi,sq.fac_left,hf.ι_desc]

lemma sectionWeak {X Y : SSet.{u}} (q : X ⟶ Y) (h : IsTrivialKanFibration q)
    (s : Y ⟶ X) (hs : s ≫ q = 𝟙 _) : WeakHomotopyEquivalence s := by
  obtain ⟨r,hr,H,h₀,h₁,_⟩ := sectionHomotopy q h
  have he : SimplicialHomotopyEquivalence q :=
    ⟨r, .rel _ _ ⟨KanProof.makeHom H h₀ h₁⟩, by rw [hr]; exact .refl _⟩
  apply (weakTwoOfThree s q).2.2 (homotopyEquivalenceWeak q he)
  rw [hs]
  exact homotopyEquivalenceWeak _ (TestProof.iso (Iso.refl _))

/-- CoCartesian precomposition for the identity base arrow gives a section
of the short-side projection whose composite with the diagonal is an equivalence. -/
lemma coSection (h : CoCartesian p e) (hz : arity p z = arity p y)
    {f : P p e z (arity p y) ⟶ M p x z (arrow p e)}
    (hf : readM f = side 1 (triangle p e z (arity p y))) :
    ∃ s : G p y z (arity p y) ⟶ P p e z (arity p y),
      s ≫ proj p e z _ = 𝟙 _ ∧ SimplicialHomotopyEquivalence (s ≫ f) := by
  have w := h z
  generalize arity p z = j at w hz
  subst j
  specialize w (𝟙 _)
  obtain ⟨b,c,⟨u,hu,rfl⟩,⟨t,ht,hl⟩,hc⟩ := w
  have eq : u = WideComposition.pt e := Subtype.ext (hu.trans (pt_val e).symm)
  subst u
  let s := pullback.lift t (𝟙 (G p y z (arity p y)))
    (show t ≫ short x y z = 𝟙 _ ≫ pair p e z (arity p y) by rw [Category.id_comp]; exact ht)
  refine ⟨s,pullback.lift_snd _ _ _,?_⟩
  have hs : s ≫ f = c := by
    apply readInj
    rw [readRes,hf,← sideRes]
    unfold triangle tr
    rw [← Category.assoc,← comp_whiskerRight,show s ≫ pullback.fst _ _ = t from
      pullback.lift_fst _ _ _]
    change (t ≫ long x y z) ▷ Δ[1] ≫ ev x z = _
    rw [hl]
    rfl
  rw [hs]
  exact hc

lemma diagTriv [Quasicategory E] (h : CoCartesian p e) (hz : arity p z = arity p y)
    {f : P p e z (arity p y) ⟶ M p x z (arrow p e)}
    (hf : readM f = side 1 (triangle p e z (arity p y))) : IsTrivialKanFibration f := by
  have := Mkan p y z (𝟙 (arity p y))
  have ht := projTriv p e z (arity p y)
  apply kanWeakBoundary f (kanOfTriv _ ht) (Mkan _ _ _ _) (diagFib (edgeLine p e) hf)
  obtain ⟨s,hs,hc⟩ := coSection h hz hf
  exact (weakTwoOfThree s f).2.1 (sectionWeak _ ht s hs) (homotopyEquivalenceWeak _ hc)

/-- Apply the trivial Kan property to the second triangle with prescribed diagonal. -/
lemma extendSecond [Quasicategory E] (h : CoCartesian p e) (hz : arity p z = arity p y)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a) (k : ℕ)
    (d : (∂Δ[k] : SSet) ⊗ Δ[2] ⟶ E) (q : Δ[k] ⊗ Δ[1] ⟶ E)
    (hq : PathOver q x z p a) (hd : d ≫ p = snd _ _ ≫ plane a)
    (l : side 2 d = bar e _) (r : side 1 d = ∂Δ[k].ι ▷ _ ≫ q) :
    ∃ t : Δ[k] ⊗ Δ[2] ⟶ E, ∂Δ[k].ι ▷ _ ≫ t = d ∧
      side 2 t = bar e _ ∧ side 1 t = q ∧ t ≫ p = snd _ _ ≫ plane a := by
  have ha := edgeTarget p e he
  subst n
  have hl := he.symm.trans (edgeLine p e)
  obtain ⟨f,hf⟩ := diagonalExists z (edgeLine p e)
  have := diagTriv h hz hf k
  obtain ⟨w,hw⟩ := pack l (forkPath (z := z) l
    (by rw [r,ι₁_comp_assoc,hq.1.2,comp_const]) hd)
  obtain ⟨b,hb⟩ := writeM (p := p) (a := arrow p e) (x := x) (y := z)
    (d := q) ⟨hq.1,by rw [hq.2,hl]⟩
  let sq : CommSq w ∂Δ[k].ι f b :=
    ⟨readInj _ _ (by rw [readRes,hf,← sideRes,hw,r,readRes,hb])⟩
  refine ⟨sq.lift ▷ Δ[2] ≫ triangle p e z _,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← comp_whiskerRight,sq.fac_left,hw]
  · rw [sideRes,leftSide,barRes]
  · rw [sideRes,← hf,← readRes,sq.fac_right,hb]
  · rw [Category.assoc,trBase z he]; simp

/-- Evaluation of a family of coCartesian lifts. -/
def evalL (p : E ⟶ Base) (a : m ⟶ n) : L p a ⊗ Δ[1] ⟶ E where
  app i := TypeCat.ofHom fun s =>
    s.1.val.app i (SSet.stdSimplex.objEquiv.symm (𝟙 i.unop),s.2)
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s,t⟩
    exact congrArg (fun g => g (SSet.stdSimplex.objEquiv.symm (𝟙 i.unop),t)) (s.val.naturality h)

def un (f : T ⟶ L p a) := f ▷ Δ[1] ≫ evalL p a

lemma unS {i : SimplexCategory} (s : (L p a).obj (op i)) :
    un (SSet.yonedaEquiv.symm s) = s.val := by
  ext j q
  rcases q with ⟨r,t⟩
  change s.val.app j (SSet.stdSimplex.objEquiv.symm (𝟙 j.unop ≫ SSet.stdSimplex.objEquiv r), t) =
    s.val.app j (r,t)
  rw [Category.id_comp,Equiv.symm_apply_apply]

lemma unRes (i : R ⟶ T) (f : T ⟶ L p a) : un (i ≫ f) = i ▷ Δ[1] ≫ un f := by
  unfold un
  rw [comp_whiskerRight,Category.assoc]

lemma unInj (f g : T ⟶ L p a) (h : un f = un g) : f = g := by
  ext ⟨i⟩ s
  apply Subtype.ext
  have w := congrArg (fun d => (SSet.yonedaEquiv (X := T) (n := i)).symm s ▷ Δ[1] ≫ d) h
  rw [← unRes,← unRes,yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,unS,unS] at w
  exact w

lemma unBase (f : T ⟶ L p a) : un f ≫ p = snd _ _ ≫ line a := by
  ext i s
  rcases s with ⟨t,w⟩
  have h : (f.app i t).val ≫ p = snd _ _ ≫ line a := (f.app i t).property.1
  exact congrArg (fun d => d.app i (SSet.stdSimplex.objEquiv.symm (𝟙 i.unop),w)) h

lemma unSource (f : T ⟶ L p a) : ι₀ ≫ un f = f ≫ sourceEval p a ≫ (fiber p m).ι := by
  ext i t
  rfl

lemma unConst (u : L p a _⦋0⦌) (h : u.val = bar e Δ[0]) :
    un (SSet.const (X := T) u) = bar e T := by
  rw [← comp_const (SSet.stdSimplex.isTerminalObj₀.from T) u,← yonedaEquiv_symm_zero,
    unRes,unS,h,barRes]

lemma curryL (d : T ⊗ Δ[1] ⟶ E) (hb : d ≫ p = snd _ _ ≫ line a)
    (hv : ∀ t : Δ[0] ⟶ T, ∃ u : L p a _⦋0⦌, t ▷ Δ[1] ≫ d = u.val) :
    ∃ f : T ⟶ L p a, un f = d := by
  have w {i : SimplexCategory} (s : T.obj (op i)) :
      (liftTests p a).holds i (SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ d) := by
    constructor
    · rw [Category.assoc,hb]; simp
    · intro t
      obtain ⟨u,hu⟩ := hv (t ≫ SSet.yonedaEquiv.symm s)
      obtain ⟨x,y,e,he,h⟩ := u.property.2 (𝟙 _)
      refine ⟨x,y,e,?_,h⟩
      rw [← Category.assoc,← comp_whiskerRight,hu]
      simpa using he
  let f : T ⟶ L p a := {
    app i := TypeCat.ofHom fun t => ⟨_,w t⟩
    naturality := by
      intro i j k
      apply ConcreteCategory.hom_ext
      intro t
      apply Subtype.ext
      change SSet.yonedaEquiv.symm (T.map k t) ▷ Δ[1] ≫ d =
        SSet.stdSimplex.map k.unop ▷ Δ[1] ≫ SSet.yonedaEquiv.symm t ▷ Δ[1] ≫ d
      rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_naturality_left]; rfl }
  refine ⟨f,?_⟩
  ext ⟨i⟩ s
  obtain ⟨t,w⟩ := s
  change d.app _ ((SSet.yonedaEquiv.symm t).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 i)),w) = _
  erw [yonedaEquiv_symm_app_id]
  rfl

lemma endpointsCover (t : Δ[0] ⟶ T ⊗ Δ[1]) :
    t = (t ≫ fst _ _) ≫ ι₀ ∨ t = (t ≫ fst _ _) ≫ ι₁ := by
  have w : t ≫ snd _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm
      (SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (t ≫ snd _ _)))) := by
    simp only [Equiv.symm_apply_apply,← yonedaEquiv_symm_zero]
  generalize SSet.stdSimplex.obj₀Equiv _ = i at w
  fin_cases i
  · left
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using w
  · right
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using w

def bottom (T : SSet.{u}) : T ⊗ Δ[1] ⟶ T ⊗ Sq := T ◁ ι₀
def top (T : SSet.{u}) : T ⊗ Δ[1] ⟶ T ⊗ Sq := T ◁ ι₁
def left (T : SSet.{u}) : T ⊗ Δ[1] ⟶ T ⊗ Sq := T ◁ col 1
def right (T : SSet.{u}) : T ⊗ Δ[1] ⟶ T ⊗ Sq := T ◁ col 0

def toSq (f : T ⊗ Δ[1] ⟶ L p a) := (α_ T Δ[1] Δ[1]).inv ≫ un f

lemma toSqRes (i : R ⟶ T) (f : T ⊗ Δ[1] ⟶ L p a) :
    toSq (i ▷ Δ[1] ≫ f) = i ▷ Sq ≫ toSq f := by
  unfold toSq
  rw [unRes]
  rfl

lemma toSqInj (f g : T ⊗ Δ[1] ⟶ L p a) (h : toSq f = toSq g) : f = g :=
  unInj _ _ ((cancel_epi (α_ T Δ[1] Δ[1]).inv).mp h)

lemma toSqZero (f : T ⊗ Δ[1] ⟶ L p a) : left T ≫ toSq f = un (ι₀ ≫ f) := by
  rw [unRes]
  rfl

lemma toSqOne (f : T ⊗ Δ[1] ⟶ L p a) : right T ≫ toSq f = un (ι₁ ≫ f) := by
  rw [unRes]
  rfl

lemma toSqSource (f : T ⊗ Δ[1] ⟶ L p a) :
    bottom T ≫ toSq f = f ≫ sourceEval p a ≫ (fiber p m).ι := by
  rw [← unSource]
  rfl

def baseSq (a : m ⟶ n) := snd (Δ[1] : SSet.{u}) Δ[1] ≫ line a
lemma toSqBase (f : T ⊗ Δ[1] ⟶ L p a) : toSq f ≫ p = snd _ _ ≫ baseSq a := by
  unfold toSq
  rw [Category.assoc,unBase]
  rfl

/-- The two fixed columns already control every vertex of the arrow family. -/
lemma currySq (d : T ⊗ Sq ⟶ E) (hb : d ≫ p = snd _ _ ≫ baseSq a)
    {u v : L p a _⦋0⦌} (hl : left T ≫ d = un (SSet.const u))
    (hr : right T ≫ d = un (SSet.const v)) :
    ∃ f : T ⊗ Δ[1] ⟶ L p a, toSq f = d ∧ ι₀ ≫ f = SSet.const u ∧ ι₁ ≫ f = SSet.const v := by
  let b := (α_ T Δ[1] Δ[1]).hom ≫ d
  have h : b ≫ p = snd _ _ ≫ line a := by
    unfold b
    rw [Category.assoc,hb]
    rfl
  have hv (t : Δ[0] ⟶ T ⊗ Δ[1]) : ∃ w : L p a _⦋0⦌, t ▷ Δ[1] ≫ b = w.val := by
    rcases endpointsCover t with ht|ht
    · refine ⟨u,?_⟩
      have h₀ : (ι₀ : T ⟶ _) ▷ Δ[1] ≫ b = un (SSet.const u) := hl
      conv => lhs; rw [ht,comp_whiskerRight,Category.assoc,h₀,← unRes,comp_const,
        ← yonedaEquiv_symm_zero,unS]
    · refine ⟨v,?_⟩
      have h₁ : (ι₁ : T ⟶ _) ▷ Δ[1] ≫ b = un (SSet.const v) := hr
      conv => lhs; rw [ht,comp_whiskerRight,Category.assoc,h₁,← unRes,comp_const,
        ← yonedaEquiv_symm_zero,unS]
  obtain ⟨f,hf⟩ := curryL b h hv
  have eq : toSq f = d := by rw [toSq,hf]; simp [b]
  exact ⟨f,eq,unInj _ _ (by rw [← toSqZero,eq,hl]),unInj _ _ (by rw [← toSqOne,eq,hr])⟩

lemma faceA (d : T ⊗ Sq ⟶ E) :
    side 2 (T ◁ A ≫ d) = bottom T ≫ d ∧ side 0 (T ◁ A ≫ d) = right T ≫ d ∧
    side 1 (T ◁ A ≫ d) = T ◁ WideComposition.diag ≫ d := by
  simp only [side,A,← whiskerLeft_comp_assoc,halves.1,halves.2.1,halves.2.2.1,bottom,right,and_self]

lemma faceB (d : T ⊗ Sq ⟶ E) :
    side 2 (T ◁ B ≫ d) = left T ≫ d ∧ side 0 (T ◁ B ≫ d) = top T ≫ d ∧
    side 1 (T ◁ B ≫ d) = T ◁ WideComposition.diag ≫ d := by
  simp only [side,B,← whiskerLeft_comp_assoc,halves.2.2.2.1,halves.2.2.2.2.1,
    halves.2.2.2.2.2,left,top,and_self]

lemma baseA (T : SSet.{u}) (a : m ⟶ n) :
    side 2 (T ◁ A ≫ snd _ _ ≫ baseSq a) = SSet.const (star m) ∧
    side 0 (T ◁ A ≫ snd _ _ ≫ baseSq a) = snd _ _ ≫ line a ∧
    side 1 (T ◁ A ≫ snd _ _ ≫ baseSq a) = snd _ _ ≫ line a := by
  rw [(faceA _).1,(faceA _).2.1,(faceA _).2.2]
  refine ⟨?_,rfl,rfl⟩
  have w : ι₀ ≫ baseSq.{u} a = SSet.const (star m) := by
    unfold baseSq
    rw [← Category.assoc,ι₀_snd]
    rfl
  unfold bottom
  rw [whiskerLeft_snd_assoc,w,comp_const]

lemma baseB (T : SSet.{u}) (a : m ⟶ n) :
    T ◁ B ≫ snd _ _ ≫ baseSq a = snd _ _ ≫ plane a := rfl

variable {x' : E _⦋0⦌} {v : Edge x' z}

/-- First extend A using its two short sides. Use its diagonal to extend B,
then glue and check all restrictions on the two halves. -/
lemma liftSq [Quasicategory E] (h : CoCartesian p e)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a)
    (hv : SSet.yonedaEquiv.symm v.edge ≫ p = line a) (k : ℕ)
    (d : (∂Δ[k] : SSet) ⊗ Sq ⟶ E) (f : Δ[k] ⊗ Δ[1] ⟶ E)
    (hd : d ≫ p = snd _ _ ≫ baseSq a)
    (hl : left _ ≫ d = bar e _) (hr : right _ ≫ d = bar v _)
    (hf : bottom _ ≫ d = ∂Δ[k].ι ▷ _ ≫ f)
    (fb : f ≫ p = SSet.const (star m)) (fl : ι₀ ≫ f = SSet.const x)
    (fr : ι₁ ≫ f = SSet.const x') :
    ∃ w : Δ[k] ⊗ Sq ⟶ E, ∂Δ[k].ι ▷ Sq ≫ w = d ∧ w ≫ p = snd _ _ ≫ baseSq a ∧
      left _ ≫ w = bar e _ ∧ right _ ≫ w = bar v _ ∧ bottom _ ≫ w = f := by
  let H := (∂Δ[k] : SSet.{u})
  let D := (Δ[k] : SSet.{u})
  obtain ⟨t,ht,t₂,t₀⟩ := WideComposition.extend k (H ◁ A ≫ d) f (bar v D)
    ((faceA d).1.trans hf) (by rw [(faceA d).2.1,hr,barRes])
    (fr.trans (barEnds v _).1.symm)
  have tb : t ≫ p = D ◁ A ≫ snd _ _ ≫ baseSq a := by
    apply triBase
    · rw [(baseA D a).1]
      change side 2 t ≫ p = _
      rw [t₂,fb]
    · rw [(baseA D a).2.1]
      change side 0 t ≫ p = _
      rw [t₀,bar,Category.assoc,hv]
  have q : PathOver (side 1 t) x z p a := by
    refine ⟨fixedLong t (by rw [t₂,fl]) (by rw [t₀]; exact (barEnds v _).2),?_⟩
    change side 1 (t ≫ p) = _
    rw [tb,(baseA D a).2.2]
  obtain ⟨s,hs,s₂,s₁,sb⟩ := extendSecond h ((edgeTarget p v hv).trans (edgeTarget p e he).symm)
    he k (H ◁ B ≫ d) _ q (by rw [Category.assoc,hd,baseB])
    ((faceB d).1.trans hl) (by rw [← sideRes,ht,(faceA d).2.2,(faceB d).2.2])
  obtain ⟨w,wa,wb⟩ := glue t s s₁.symm
  refine ⟨w,sqExt ?_ ?_,sqExt ?_ ?_,?_,?_,?_⟩
  · rw [whisker_exchange_assoc,wa,ht]
  · rw [whisker_exchange_assoc,wb,hs]
  · rw [← Category.assoc,wa,tb]
  · rw [← Category.assoc,wb,sb,baseB]
  · rw [← (faceB w).1,wb,s₂]
  · rw [← (faceA w).2.1,wa,t₀]
  · rw [← (faceA w).1,wa,t₂]

lemma vertexData (u : L p a _⦋0⦌) :
    ∃ (x y : E _⦋0⦌) (e : Edge x y), u.val = bar e Δ[0] ∧
      SSet.yonedaEquiv.symm e.edge ≫ p = line a ∧ CoCartesian p e ∧
      (fiber p m).ι.app _ ((sourceEval p a).app _ u) = x := by
  obtain ⟨x,y,e,h,hc⟩ := u.property.2 (𝟙 _)
  have eq : u.val = bar e Δ[0] := by simpa [bar] using h
  refine ⟨x,y,e,eq,?_,hc,?_⟩
  · have w : u.val ≫ p = snd _ _ ≫ line a := u.property.1
    rw [eq,bar,Category.assoc] at w
    have b := congrArg (fun f => WideComposition.insert Δ[1] ≫ f) w
    simpa only [← Category.assoc,insert_snd,Category.id_comp] using b
  · change SSet.yonedaEquiv (ι₀ ≫ u.val) = x
    rw [eq,(barEnds e _).1,yonedaEquiv_const]

lemma fiberBase (p : E ⟶ Base) (m : FinStar) :
    (fiber p m).ι ≫ p = SSet.const (star m) := by
  ext i s
  obtain ⟨b,hb⟩ := (Subcomplex.mem_ofSimplex_obj_iff (star m) (p.app _ s.val)).mp s.property
  rw [Subsingleton.elim b (SimplexCategory.const _ _ 0)] at hb
  exact hb.symm

lemma readPost {X Y : SSet.{u}} {u v : X _⦋0⦌} (q : X ⟶ Y) (g : T ⟶ WideMap u v) :
    (g ≫ WideMapPost u v q) ▷ Δ[1] ≫ ev _ _ = g ▷ Δ[1] ≫ ev u v ≫ q := by
  ext i s
  rcases s with ⟨t,w⟩
  change q.app i ((𝟙 _ ≫ (g.app i t).val).app i (SSet.stdSimplex.objEquiv.symm (𝟙 i.unop),w)) = _
  rw [Category.id_comp]
  rfl

/-- Source evaluation on wide mapping spaces lifts every boundary.
Only the first lift needs to be coCartesian for the square extension itself. -/
theorem trivial : Specs.JointFoundations.FND08.Operadic.inertSquares.{u} := by
  intro E _ p m n a _ u v k
  constructor
  intro g b sq
  obtain ⟨x,y,e,hu,he,hc,hx⟩ := vertexData u
  obtain ⟨x',z,v',hv,he',_,hx'⟩ := vertexData v
  let H := (∂Δ[k] : SSet.{u})
  let D := (Δ[k] : SSet.{u})
  let d := g ▷ Δ[1] ≫ ev u v
  let q := sourceEval p a
  let f := b ▷ Δ[1] ≫ ev (q.app _ u) (q.app _ v) ≫ (fiber p m).ι
  have ends : ι₀ ≫ d = SSet.const u ∧ ι₁ ≫ d = SSet.const v := endpoints (fixed g)
  have w : g ≫ WideMapPost u v q = ∂Δ[k].ι ≫ b := sq.w
  have hf : bottom H ≫ toSq d = ∂Δ[k].ι ▷ Δ[1] ≫ f := by
    rw [toSqSource]
    change (g ▷ Δ[1] ≫ ev u v) ≫ q ≫ _ = _
    rw [Category.assoc,← Category.assoc (ev u v),← Category.assoc,← readPost,w,
      comp_whiskerRight,Category.assoc,Category.assoc]
  obtain ⟨s,hs,hp,hl,hr,hsf⟩ := liftSq hc he he' k (toSq d) f (toSqBase _)
    (by rw [toSqZero,ends.1]; exact unConst u hu)
    (by rw [toSqOne,ends.2]; exact unConst v hv) hf
    (by unfold f; rw [Category.assoc,Category.assoc,fiberBase,comp_const,comp_const])
    (by unfold f; rw [ι₀_comp_assoc,← Category.assoc ι₀,ev_zero,const_comp,comp_const]; exact congrArg SSet.const hx)
    (by unfold f; rw [ι₁_comp_assoc,← Category.assoc ι₁,ev_one,const_comp,comp_const]; exact congrArg SSet.const hx')
  obtain ⟨t,ht,l,r⟩ := currySq s hp (u := u) (v := v)
    (hl.trans (unConst u hu).symm) (hr.trans (unConst v hv).symm)
  let c : (WideMap u v) _⦋k⦌ := ⟨t,l,r⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm c,ev_injective _ _ ?_,ev_injective _ _ ?_⟩⟩⟩
  · change (∂Δ[k].ι ≫ _) ▷ Δ[1] ≫ _ = _
    rw [comp_whiskerRight,Category.assoc,ev_simplex]
    apply toSqInj
    rw [toSqRes]
    change ∂Δ[k].ι ▷ Sq ≫ toSq t = toSq d
    rw [ht,hs]
  · rw [readPost,← Category.assoc,ev_simplex]
    apply (cancel_mono (fiber p m).ι).mp
    change (t ≫ q) ≫ _ = _
    rw [Category.assoc,← toSqSource,ht,hsf,Category.assoc]

end
end JointFoundations.FND08.InertSquares
