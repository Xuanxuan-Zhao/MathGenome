import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.TupleTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.InertComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_05

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operadic
open Specs.JointFoundations.FND08.WideComposition
namespace JointFoundations.FND08.TupleTest
noncomputable section
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] uliftCategory
open InertSquares InertComparison WideComposition WideKan
variable {E T X Y Z : SSet.{u}} {m n : FinStar} {p : E ⟶ Base} {a : m ⟶ n}
  {x y z : E _⦋0⦌}

lemma move {f g : X ⟶ Y} (e : SimpliciallyHomotopic f g)
    (h : SimplicialHomotopyEquivalence f) : SimplicialHomotopyEquivalence g := by
  apply (TestProof.criterion _).2
  intro D
  rw [← funext (TestProof.onComponents (KanProof.powerHom D e))]
  exact (TestProof.criterion _).1 h D

lemma pre {f g : X ⟶ Y} (i : T ⟶ X) (e : SimpliciallyHomotopic f g) :
    SimpliciallyHomotopic (i ≫ f) (i ≫ g) := by
  induction e with
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel f g h =>
    obtain ⟨H⟩ := h
    exact .rel _ _ ⟨KanProof.makeHom (i ▷ Δ[1] ≫ H.h)
      (by rw [ι₀_comp_assoc,H.h₀]) (by rw [ι₁_comp_assoc,H.h₁])⟩

section
variable {I : Type} [Fintype I] {B C : I → SSet.{u}}

/-- Combine finite zigzags one coordinate at a time, starting with the empty set. -/
lemma piHom (f g : T ⟶ ∏ᶜ B)
    (h : ∀ j, SimpliciallyHomotopic (f ≫ Pi.π B j) (g ≫ Pi.π B j)) :
    SimpliciallyHomotopic f g := by
  classical
  let w (s : Finset I) := Pi.lift (fun j => if j ∈ s then g ≫ Pi.π B j else f ≫ Pi.π B j)
  have aux (s : Finset I) : SimpliciallyHomotopic f (w s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show w ∅ = f by apply Pi.hom_ext; intro j; simp [w]]
      exact .refl _
    | @insert i s hi ih =>
      let v (b : T ⟶ B i) := Pi.lift (fun j => if e : i = j then e ▸ b else w s ≫ Pi.π B j)
      have step {b c : T ⟶ B i} (k : SimpliciallyHomotopic b c) :
          SimpliciallyHomotopic (v b) (v c) := by
        induction k with
        | refl => exact .refl _
        | symm _ _ _ r => exact .symm _ _ r
        | trans _ _ _ _ _ r t => exact .trans _ _ _ r t
        | rel b c k =>
          obtain ⟨H⟩ := k
          let d : T ⊗ Δ[1] ⟶ ∏ᶜ B := Pi.lift (fun j =>
            if e : i = j then e ▸ H.h else fst _ _ ≫ w s ≫ Pi.π B j)
          refine .rel _ _ ⟨KanProof.makeHom d ?_ ?_⟩ <;>
            apply Pi.hom_ext <;> intro j <;> by_cases e : i = j
          · subst j; simp [d,v]
          · simp [d,v,e]
          · subst j; simp [d,v]
          · simp [d,v,e]
      have q := step (h i)
      rw [show v (f ≫ Pi.π B i) = w s by
            apply Pi.hom_ext; intro j; by_cases e : i = j
            · subst j; simp [v,w,hi]
            · simp [v,e],
          show v (g ≫ Pi.π B i) = w (insert i s) by
            apply Pi.hom_ext; intro j; by_cases e : i = j
            · subst j; simp [v,w]
            · simp [v,w,e,Ne.symm e]] at q
      exact .trans _ _ _ ih q
  simpa only [show w Finset.univ = g by apply Pi.hom_ext; intro j; simp [w]] using aux Finset.univ

lemma piEquiv (f : ∀ i, B i ⟶ C i) (h : ∀ i, SimplicialHomotopyEquivalence (f i)) :
    SimplicialHomotopyEquivalence (Pi.lift (fun j => Pi.π B j ≫ f j)) := by
  choose g l r using h
  refine ⟨Pi.lift (fun j => Pi.π C j ≫ g j),piHom _ _ fun j => ?_,piHom _ _ fun j => ?_⟩
  · simpa using pre (Pi.π B j) (l j)
  · simpa using pre (Pi.π C j) (r j)
end

open private pairEnds ends_mono from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
lemma joinLift (q : X ⟶ Y) (hq : IsTrivialKanFibration q) (f g : T ⟶ X)
    (h : f ≫ q = g ≫ q) : ∃ d : T ⊗ Δ[1] ⟶ X, ι₀ ≫ d = f ∧ ι₁ ≫ d = g ∧
      d ≫ q = fst _ _ ≫ f ≫ q := by
  have := ends_mono T
  have := liftsAllMonos q hq (pairEnds (ι₀ : T ⟶ _) ι₁)
  have sq : CommSq (pairEnds f g) (pairEnds ι₀ ι₁) q (fst _ _ ≫ f ≫ q) := by
    constructor
    ext i t
    cases t with
    | inl t => rfl
    | inr t => exact congr($(h.symm).app i t)
  refine ⟨sq.lift,?_,?_,sq.fac_right⟩
  · ext i t; exact congr($(sq.fac_left).app i (Sum.inl t))
  · ext i t; exact congr($(sq.fac_left).app i (Sum.inr t))

lemma longBase {d e : T ⟶ Tri x y z} (h : d ≫ short x y z = e ≫ short x y z)
    (p : E ⟶ Base) {i : SimplexCategoryᵒᵖ} (s : T.obj i) :
    (d.app i s).val ≫ p = (e.app i s).val ≫ p := by
  have w := congr($(h).app i s)
  apply triBase
  · exact congrArg (fun b => b.1.val ≫ p) w
  · exact congrArg (fun b => b.2.val ≫ p) w

/-- Two triangles with the same short sides are homotopic over the short sides.
Strictness of the base keeps the long side over the specified arrow. -/
lemma compare [Quasicategory E] {f : T ⟶ WideMap x y} {g : T ⟶ WideMap y z}
    {b : T ⟶ M p x z a} {k : T ⟶ WideMap x z}
    (u : composite f g (b ≫ (relative p x z a).ι)) (v : composite f g k) :
    ∃ c : T ⟶ M p x z a, c ≫ (relative p x z a).ι = k ∧ SimpliciallyHomotopic b c := by
  obtain ⟨d,hd,ld⟩ := u
  obtain ⟨e,he,le⟩ := v
  obtain ⟨H,h₀,h₁,hs⟩ := joinLift _ (WideComposition.trivial x y z) d e (hd.trans he.symm)
  have hr : Subcomplex.range (H ≫ long x y z) ≤ relative p x z a := by
    rintro i _ ⟨s,rfl⟩
    change side 1 (H.app i s).val ≫ p = snd _ _ ≫ line a
    have w := longBase (d := H) (e := fst _ _ ≫ d) (by rw [hs,Category.assoc]) p s
    change (H.app i s).val ≫ p = (d.app i s.1).val ≫ p at w
    have r : side 1 (d.app i s.1).val = (b.app i s.1).val.val :=
      congrArg Subtype.val (congr($(ld).app i s.1))
    unfold side
    rw [Category.assoc,w,← Category.assoc]
    change side 1 (d.app i s.1).val ≫ p = _
    rw [r]
    exact (b.app i s.1).property
  let D := Subcomplex.lift _ hr
  have hD : D ≫ (relative p x z a).ι = H ≫ long x y z := rfl
  refine ⟨ι₁ ≫ D,by rw [Category.assoc,hD,← Category.assoc,h₁,le],
    .rel _ _ ⟨KanProof.makeHom D ?_ rfl⟩⟩
  apply (cancel_mono (relative p x z a).ι).mp
  rw [Category.assoc,hD,← Category.assoc,h₀,ld]

lemma restrictComp {f : T ⟶ WideMap x y} {g : T ⟶ WideMap y z} {h : T ⟶ WideMap x z}
    (i : X ⟶ T) (u : composite f g h) : composite (i ≫ f) (i ≫ g) (i ≫ h) := by
  obtain ⟨d,hd,hl⟩ := u
  exact ⟨i ≫ d,by rw [Category.assoc,hd,comp_lift],by rw [Category.assoc,hl]⟩

lemma fixEq {f : T ⟶ WideMap x y} {g : X ⟶ WideMap x y} {e : Edge x y}
    (hf : fixes e f) (hg : fixes e g) (i : T ⟶ X) : f = i ≫ g := by
  obtain ⟨v,hv,rfl⟩ := hf
  obtain ⟨w,hw,rfl⟩ := hg
  rw [comp_const,show v = w from Subtype.ext (hv.trans hw.symm)]

lemma postComp (x y : X _⦋0⦌) (f : X ⟶ Y) (g : Y ⟶ Z) :
    WideMapPost x y (f ≫ g) = WideMapPost x y f ≫ WideMapPost _ _ g := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro t
  apply Subtype.ext
  rfl

lemma curryWide {d : T ⊗ Δ[1] ⟶ E} (h : ι₀ ≫ d = SSet.const x) (k : ι₁ ≫ d = SSet.const y) :
    ∃ f : T ⟶ WideMap x y, f ▷ Δ[1] ≫ ev x y = d := by
  let f : T ⟶ WideMap x y := {
    app i := TypeCat.ofHom fun t => ⟨SSet.yonedaEquiv.symm t ▷ Δ[1] ≫ d,
      by rw [ι₀_comp_assoc,h,comp_const],by rw [ι₁_comp_assoc,k,comp_const]⟩
    naturality := by
      intro i j u
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      change SSet.yonedaEquiv.symm (T.map u s) ▷ Δ[1] ≫ d =
        SSet.stdSimplex.map u.unop ▷ Δ[1] ≫ SSet.yonedaEquiv.symm s ▷ Δ[1] ≫ d
      rw [← Category.assoc,← comp_whiskerRight,yonedaEquiv_symm_naturality_left]; rfl }
  refine ⟨f,?_⟩
  ext ⟨i⟩ s
  obtain ⟨s,w⟩ := s
  change d.app _ ((SSet.yonedaEquiv.symm s).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 i)),w) = _
  erw [yonedaEquiv_symm_app_id]
  rfl

lemma isoOfHom (q : X ⟶ Y) (h : ∀ T : SSet.{u}, Function.Bijective (fun i : T ⟶ X => i ≫ q)) :
    SimplicialHomotopyEquivalence q := by
  obtain ⟨r,hr⟩ := (h Y).2 (𝟙 _)
  change r ≫ q = 𝟙 _ at hr
  have l : q ≫ r = 𝟙 _ := (h X).1 (by simp [hr])
  exact TestProof.iso (⟨q,r,l,hr⟩ : X ≅ Y)

lemma fiberMap (p : E ⟶ Base) (n : FinStar) (x y : (fiber p n).toSSet _⦋0⦌) :
    ∃ q : WideMap x y ⟶ M p x.val y.val (𝟙 n),
      q ≫ (relative p x.val y.val (𝟙 n)).ι = WideMapPost x y (fiber p n).ι ∧
      SimplicialHomotopyEquivalence q := by
  let i := (fiber p n).ι
  let w := WideMapPost x y i
  have hr : Subcomplex.range w ≤ relative p x.val y.val (𝟙 n) := by
    rintro j _ ⟨s,rfl⟩
    change (𝟙 _ ≫ s.val ≫ i) ≫ p = snd _ _ ≫ line (𝟙 n)
    simp [i,fiberBase,lineId]
  let q := Subcomplex.lift w hr
  have eq : q ≫ (relative p x.val y.val (𝟙 n)).ι = w := rfl
  have read {T : SSet.{u}} (f : T ⟶ WideMap x y) :
      readM (f ≫ q) = (f ▷ Δ[1] ≫ ev x y) ≫ i := by
    unfold readM
    rw [Category.assoc,eq,Category.assoc]
    exact readPost i f
  refine ⟨q,eq,isoOfHom q fun T => ⟨?_,?_⟩⟩
  · intro f g e
    apply ev_injective
    apply (cancel_mono i).mp
    rw [← read,← read]
    exact congrArg readM e
  · intro b
    obtain ⟨⟨l,r⟩,hb⟩ := readOK b
    rw [lineId,comp_const] at hb
    obtain ⟨d,hd⟩ := factor p n _ hb
    obtain ⟨f,hf⟩ := curryWide (x := x) (y := y) (d := d)
      ((cancel_mono i).mp (by rw [Category.assoc,hd,l,const_comp]; rfl))
      ((cancel_mono i).mp (by rw [Category.assoc,hd,r,const_comp]; rfl))
    exact ⟨f,readInj (f ≫ q) b (by rw [read,hf,hd])⟩

section
variable {I : Type} (B : I → SSet.{u})
lemma piQuasi (h : ∀ i, Quasicategory (B i)) : Quasicategory (∏ᶜ B) := by
  constructor
  intro k i f hi hj
  choose d hd using fun j => Quasicategory.hornFilling hi hj (f ≫ Pi.π B j)
  refine ⟨Pi.lift d,?_⟩
  apply Pi.hom_ext
  intro j
  simpa using hd j

lemma piWide (x y : (∏ᶜ B) _⦋0⦌) :
    SimplicialHomotopyEquivalence (Pi.lift (fun j => WideMapPost x y (Pi.π B j))) := by
  let q := Pi.lift (fun j => WideMapPost x y (Pi.π B j))
  let C := fun j => WideMap ((Pi.π B j).app _ x) ((Pi.π B j).app _ y)
  refine isoOfHom q fun T => ⟨?_,?_⟩
  · intro f g e
    apply ev_injective
    apply Pi.hom_ext
    intro j
    have w : f ≫ WideMapPost x y (Pi.π B j) = g ≫ WideMapPost x y (Pi.π B j) := by
      simpa [q,C] using congrArg (fun t => t ≫ Pi.π C j) e
    rw [Category.assoc,Category.assoc,← readPost,← readPost,w]
  · intro b
    let d := Pi.lift (fun j => (b ≫ Pi.π C j) ▷ Δ[1] ≫ ev _ _)
    obtain ⟨f,hf⟩ := curryWide (x := x) (y := y) (d := d)
      (by apply Pi.hom_ext; intro j; simp [d,ι₀_comp_assoc,ev_zero])
      (by apply Pi.hom_ext; intro j; simp [d,ι₁_comp_assoc,ev_one])
    refine ⟨f,?_⟩
    apply Pi.hom_ext
    intro j
    change (f ≫ q) ≫ Pi.π C j = _
    unfold q
    rw [Category.assoc,Pi.lift_comp_π]
    apply ev_injective
    rw [readPost,← Category.assoc,hf]
    exact Pi.lift_comp_π _ _
end

lemma ar (p : E ⟶ Base) (n : FinStar) (x : (fiber p n).toSSet _⦋0⦌) :
    arity p x.val = n := by
  have w : p.app _ x.val = star n := by
    simpa [SSet.const,show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
      using congr($(fiberBase p n).app (op ⦋0⦌) x)
  unfold arity
  rw [w]; rfl

lemma preEdge (e : Edge x y) (he : SSet.yonedaEquiv.symm e.edge ≫ p = line a)
    (hc : CoCartesian p e) (hz : arity p z = n) (hx : arity p x = m) :
    ∃ (f : M p y z (𝟙 n) ⟶ WideMap x y) (h : M p y z (𝟙 n) ⟶ M p x z a),
      fixes e f ∧ composite f (relative p y z (𝟙 n)).ι (h ≫ (relative p x z a).ι) ∧
        SimplicialHomotopyEquivalence h := by
  have hy := edgeTarget p e he
  subst hx hy
  rw [edgeLine] at he
  have w : arrow p e = a := by
    have l := SSet.yonedaEquiv.symm.injective he
    have u := congrArg (fun d => nerve.homEquiv d)
      (show nerve.edgeMk (x := ULift.up (arity p x)) (y := ULift.up (arity p y)) (arrow p e) =
        nerve.edgeMk (x := ULift.up (arity p x)) (y := ULift.up (arity p y)) a from
          by ext; exact l)
    simpa using u
  subst a
  have r := hc z
  generalize arity p z = k at r hz
  subst k
  exact r (𝟙 _)

lemma postEdges (hs : MappingSegal p) (hx : arity p x = n) (hy : arity p y = n)
    (ys : Fin n.size → E _⦋0⦌) (e : ∀ j, Edge y (ys j))
    (he : ∀ j, SSet.yonedaEquiv.symm (e j).edge ≫ p = line (rho j) ∧ CoCartesian p (e j)) :
    let B := fun j : Fin n.size => M p x (ys j) (rho j)
    ∃ h : M p x y (𝟙 n) ⟶ ∏ᶜ B, SimplicialHomotopyEquivalence h ∧
      ∀ j, ∃ g : M p x y (𝟙 n) ⟶ WideMap y (ys j), fixes (e j) g ∧
        composite (relative p x y (𝟙 n)).ι g
          (h ≫ Pi.π B j ≫ (relative p x (ys j) (rho j)).ι) := by
  subst hy
  let R (m : FinStar) := ∀ a : m ⟶ arity p y,
    let B := fun j : Fin (arity p y).size => M p x (ys j) (a ≫ rho j)
    ∃ h : M p x y a ⟶ ∏ᶜ B, SimplicialHomotopyEquivalence h ∧
      ∀ j, ∃ g : M p x y a ⟶ WideMap y (ys j), fixes (e j) g ∧
        composite (relative p x y a).ι g
          (h ≫ Pi.π B j ≫ (relative p x (ys j) (a ≫ rho j)).ι)
  have r : R (arity p x) := hs y ys e he x
  rw [hx] at r
  exact r (𝟙 _)

lemma coordinateHom [Quasicategory E] {s t : X _⦋0⦌} (i j : X ⟶ E)
    (H : X ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = i) (h₁ : ι₁ ≫ H = j)
    (e : Edge (i.app _ s) (j.app _ s)) (d : Edge (i.app _ t) (j.app _ t))
    (he : SSet.yonedaEquiv.symm e.edge = lift (SSet.const s) (𝟙 Δ[1]) ≫ H)
    (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H)
    {b c : WideMap s t ⟶ M p (i.app _ s) (j.app _ t) a}
    {f : WideMap s t ⟶ WideMap (i.app _ t) (j.app _ t)}
    {g : WideMap s t ⟶ WideMap (i.app _ s) (j.app _ s)}
    (hf : fixes d f) (hg : fixes e g)
    (hb : composite (WideMapPost s t i) f (b ≫ (relative p _ _ a).ι))
    (hc : composite g (WideMapPost s t j) (c ≫ (relative p _ _ a).ι)) :
    SimpliciallyHomotopic b c := by
  obtain ⟨l,r,k,hl,hr,u,v⟩ := wideNaturality i j H h₀ h₁ s t e d he hd
  rw [show f = r by simpa using fixEq hf hr (𝟙 _)] at hb
  rw [show g = l by simpa using fixEq hg hl (𝟙 _)] at hc
  obtain ⟨b',eb,ub⟩ := compare hb u
  obtain ⟨c',ec,uc⟩ := compare hc v
  have eq := (cancel_mono (relative p _ _ a).ι).mp (eb.trans ec.symm)
  subst c'
  exact .trans _ _ _ ub (.symm _ _ uc)

/-- Compare postcomposition at the target with precomposition at the source.
The two routes share the diagonal of the naturality square in each coordinate. -/
lemma full [Quasicategory E] (hs : MappingSegal p)
    (F : (fiber p n).toSSet ⟶ powers p n) (hF : IsComparison p n F)
    (s t : (fiber p n).toSSet _⦋0⦌) :
    SimplicialHomotopyEquivalence (WideMapPost s t F) := by
  let B := fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet
  let i := (fiber p n).ι
  let u := (fiber p ⟨1⟩).ι
  let G := fun j => F ≫ Pi.π B j ≫ u
  let S := fun j => (Pi.π B j).app _ (F.app _ s)
  let T := fun j => (Pi.π B j).app _ (F.app _ t)
  have data (j : Fin n.size) :
      ∃ (H : (fiber p n).toSSet ⊗ Δ[1] ⟶ E)
        (e : Edge s.val (S j).val) (d : Edge t.val (T j).val),
        ι₀ ≫ H = i ∧ ι₁ ≫ H = G j ∧
        SSet.yonedaEquiv.symm e.edge = lift (SSet.const s) (𝟙 Δ[1]) ≫ H ∧
        SSet.yonedaEquiv.symm d.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧
        (SSet.yonedaEquiv.symm e.edge ≫ p = line (rho j) ∧ CoCartesian p e) ∧
        (SSet.yonedaEquiv.symm d.edge ≫ p = line (rho j) ∧ CoCartesian p d) := by
    obtain ⟨H,l,r,b,h⟩ := hF j
    obtain ⟨e,he,ce⟩ := h s
    obtain ⟨d,hd,cd⟩ := h t
    exact ⟨H,e,d,l,r,he,hd,⟨by rw [he,Category.assoc,b]; simp,ce⟩,
      ⟨by rw [hd,Category.assoc,b]; simp,cd⟩⟩
  choose H e d l r he hd ce cd using data
  obtain ⟨q,hq,eq⟩ := fiberMap p n s t
  obtain ⟨w,ew,hw⟩ := postEdges hs (ar p n s) (ar p n t) (fun j => (T j).val) d cd
  choose v hv evv using fun j => fiberMap p ⟨1⟩ (S j) (T j)
  choose f k hf hk ek using fun j =>
    preEdge (e j) (ce j).1 (ce j).2 (ar p ⟨1⟩ (T j)) (ar p n s)
  let C := fun j => WideMap (S j) (T j)
  let R := Pi.lift (fun j => Pi.π C j ≫ (v j ≫ k j))
  have er : SimplicialHomotopyEquivalence R :=
    piEquiv (fun j => v j ≫ k j) (fun j => TestProof.compose (evv j) (ek j))
  apply TestProof.left (TestProof.compose (piWide B (F.app _ s) (F.app _ t)) er)
  apply move _ (TestProof.compose eq ew)
  apply piHom
  intro j
  obtain ⟨g,hg,cg⟩ := hw j
  let a := WideMapPost s t F ≫ WideMapPost (F.app _ s) (F.app _ t) (Pi.π B j) ≫ v j
  have L := restrictComp q cg
  rw [hq,← Category.assoc w,← Category.assoc q (w ≫ _)] at L
  have U := restrictComp a (hk j)
  rw [← Category.assoc a (k j)] at U
  have ha : a ≫ (relative p (S j).val (T j).val (𝟙 (FinStar.mk 1))).ι =
      WideMapPost s t (G j) := by
    unfold a G
    rw [Category.assoc,Category.assoc,hv,postComp,postComp]
  rw [ha] at U
  have h := coordinateHom i (G j) (H j) (l j) (r j) (e j) (d j) (he j) (hd j)
    (show fixes (d j) (q ≫ g) by obtain ⟨x,hx,hg⟩ := hg; exact ⟨x,hx,by rw [hg,comp_const]⟩)
    (show fixes (e j) (a ≫ f j) by
      obtain ⟨x,hx,hf'⟩ := hf j
      exact ⟨x,hx,by rw [hf',comp_const]⟩) L U
  simp only [R,a,C,S,T,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π_assoc] at h ⊢
  exact h

open Specs.JointFoundations.FND08.MappingSpan in
lemma toRight [Quasicategory X] [Quasicategory Y] (q : X ⟶ Y)
    (x y : X _⦋0⦌) (h : WeakHomotopyEquivalence (WideMapPost x y q)) :
    WeakHomotopyEquivalence (MapRPost x y q) := by
  obtain ⟨l,r⟩ := MappingSpan.total.1 x y
  obtain ⟨l',r'⟩ := MappingSpan.total.1 (q.app _ x) (q.app _ y)
  obtain ⟨a,b⟩ := MappingSpan.total.2 x y q
  have w := (weakTwoOfThree (post x y q) (wide _ _)).2.2 l'.2
    (a.symm ▸ (weakTwoOfThree _ _).1 l.2 h)
  apply (weakTwoOfThree _ _).2.1 r.2
  rw [← b]
  exact (weakTwoOfThree _ _).1 w r'.2

theorem tupleTest : Specs.JointFoundations.FND08.Operadic.tupleTest.{u} := by
  intro E _ p hp hs n
  have hx := fiberQuasi p n
  have hy : Quasicategory (powers p n) := piQuasi _ (fun _ => fiberQuasi p ⟨1⟩)
  refine ⟨hx,hy,comparison p hp n,?_⟩
  intro F hF
  have w := fun x y => homotopyEquivalenceWeak _ (full hs F hF x y)
  refine ⟨w,?_⟩
  rw [JointFoundations.FND08.D01_05 F]
  exact ⟨And.left, fun h => ⟨h,fun x y => toRight F x y (w x y)⟩⟩

theorem fiberTupleTest : Specs.JointFoundations.FND08.Operadic.fiberTupleTest.{u} := by
  intro E _ p hp hs
  constructor
  · intro h n
    obtain ⟨hx,hy,F,eq,hF⟩ := h n
    obtain ⟨_,_,_,test⟩ := tupleTest p hp hs n
    exact ⟨hy,F,hF,(test F hF).2.mp eq⟩
  · intro h n
    obtain ⟨hy,F,hF,o⟩ := h n
    obtain ⟨hx,_,_,test⟩ := tupleTest p hp hs n
    exact ⟨hx,hy,F,(test F hF).2.mpr o,hF⟩

end
end JointFoundations.FND08.TupleTest
