import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_04
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.WideComposition
namespace JointFoundations.FND08.WideComposition
noncomputable section
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {X Y T : SSet.{u}} {a b c : X _⦋0⦌}

def evalTri (a b c : X _⦋0⦌) : Tri a b c ⊗ Δ[2] ⟶ X where
  app i := TypeCat.ofHom fun p =>
    p.1.val.app i (stdSimplex.objEquiv.symm (𝟙 i.unop), p.2)
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s,t⟩
    exact congrArg (fun g => g (stdSimplex.objEquiv.symm (𝟙 i.unop), t)) (s.val.naturality h)

lemma evalTri_simplex {i : SimplexCategory} (s : (Tri a b c).obj (op i)) :
    yonedaEquiv.symm s ▷ Δ[2] ≫ evalTri a b c = s.val := by
  ext j p
  rcases p with ⟨r,t⟩
  change s.val.app j (stdSimplex.objEquiv.symm (𝟙 j.unop ≫ stdSimplex.objEquiv r), t) = s.val.app j (r,t)
  rw [Category.id_comp, Equiv.symm_apply_apply]

lemma evalTri_inj (f g : T ⟶ Tri a b c)
    (h : f ▷ Δ[2] ≫ evalTri a b c = g ▷ Δ[2] ≫ evalTri a b c) : f = g := by
  ext ⟨i⟩ s
  apply Subtype.ext
  have e := congrArg (fun p => (SSet.yonedaEquiv (X := T) (n := i)).symm s ▷ Δ[2] ≫ p) h
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, evalTri_simplex, evalTri_simplex] at e
  exact e

lemma fixedLong (d : T ⊗ Δ[2] ⟶ X)
    (h : ι₀ ≫ side 2 d = SSet.const a) (k : ι₁ ≫ side 0 d = SSet.const c) :
    ι₀ ≫ side 1 d = SSet.const a ∧ ι₁ ≫ side 1 d = SSet.const c := ⟨h,k⟩

lemma spine (T : SSet.{u}) : IsPushout (T ◁ stdSimplex.δ (0 : Fin 2))
    (T ◁ stdSimplex.δ (1 : Fin 2)) (T ◁ horn₂₁.ι₀₁) (T ◁ horn₂₁.ι₁₂) :=
  horn₂₁.isPushout.map (tensorLeft T)

open Subcomplex.unionProd in
lemma extend [Quasicategory X] (n : ℕ)
    (d : (∂Δ[n] : SSet) ⊗ Δ[2] ⟶ X) (x y : Δ[n] ⊗ Δ[1] ⟶ X)
    (hx : side 2 d = ∂Δ[n].ι ▷ Δ[1] ≫ x) (hy : side 0 d = ∂Δ[n].ι ▷ Δ[1] ≫ y)
    (h : ι₁ ≫ x = ι₀ ≫ y) :
    ∃ z : Δ[n] ⊗ Δ[2] ⟶ X, ∂Δ[n].ι ▷ Δ[2] ≫ z = d ∧ side 2 z = x ∧ side 0 z = y := by
  have w : Δ[n] ◁ stdSimplex.δ (0 : Fin 2) ≫ x =
      Δ[n] ◁ stdSimplex.δ (1 : Fin 2) ≫ y := by
    rw [stdSimplex.δ_zero_eq_const,stdSimplex.δ_one_eq_const]
    exact congrArg (fun p => fst Δ[n] Δ[0] ≫ p) h
  let g := (spine _).desc x y w
  have hg : Δ[n] ◁ horn₂₁.ι₀₁ ≫ g = x := IsPushout.inl_desc _ _ _ _
  have hg' : Δ[n] ◁ horn₂₁.ι₁₂ ≫ g = y := IsPushout.inr_desc _ _ _ _
  have e : ∂Δ[n].ι ▷ (Λ[2,1] : SSet) ≫ g = (∂Δ[n] : SSet) ◁ Λ[2,1].ι ≫ d := by
    apply (spine _).hom_ext
    · rw [whisker_exchange_assoc, hg, ← hx, ← whiskerLeft_comp_assoc, horn.ι_ι]
      rfl
    · rw [whisker_exchange_assoc, hg', ← hy, ← whiskerLeft_comp_assoc, horn.ι_ι]
      rfl
  let q := Subcomplex.unionProd.isPushout ∂Δ[n] Λ[2,1]
  have hp : InnerFibration (terminal.from X) := inferInstance
  have hl := innerAnodyneExtensions_unionProd_ι ∂Δ[n] Λ[2,1]
    (.horn_ι (by decide) (by decide)) _ hp.mem
  let sq : CommSq (q.desc g d e) (∂Δ[n].unionProd Λ[2,1]).ι (terminal.from X)
      (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  have r : Δ[n] ◁ Λ[2,1].ι ≫ sq.lift = g := by
    rw [← ι₁_ι, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  refine ⟨sq.lift,by rw [← ι₂_ι,Category.assoc,sq.fac_left,IsPushout.inr_desc],?_,?_⟩
  · rw [← r, ← whiskerLeft_comp_assoc, horn.ι_ι] at hg
    exact hg
  · rw [← r, ← whiskerLeft_comp_assoc, horn.ι_ι] at hg'
    exact hg'

open WideKan in
theorem trivial [Quasicategory X] (a b c : X _⦋0⦌) :
    IsTrivialKanFibration (short a b c) := by
  intro n
  constructor
  intro f g sq
  let p := yonedaEquiv g
  have w : f ≫ short a b c = ∂Δ[n].ι ≫ g := sq.w
  have l : side 2 (f ▷ Δ[2] ≫ evalTri a b c) = ∂Δ[n].ι ▷ Δ[1] ≫ p.1.val := by
    change ((f ≫ short a b c) ≫ fst _ _) ▷ Δ[1] ≫ ev a b = _
    rw [w,Category.assoc,comp_whiskerRight,Category.assoc]
    have eq : g ≫ fst _ _ = yonedaEquiv.symm p.1 := by
      rw [← show yonedaEquiv.symm p = g from Equiv.symm_apply_apply _ _,yonedaEquiv_symm_comp]
      rfl
    rw [eq, ev_simplex]
  have r : side 0 (f ▷ Δ[2] ≫ evalTri a b c) = ∂Δ[n].ι ▷ Δ[1] ≫ p.2.val := by
    change ((f ≫ short a b c) ≫ snd _ _) ▷ Δ[1] ≫ ev b c = _
    rw [w,Category.assoc,comp_whiskerRight,Category.assoc]
    have eq : g ≫ snd _ _ = yonedaEquiv.symm p.2 := by
      rw [← show yonedaEquiv.symm p = g from Equiv.symm_apply_apply _ _,yonedaEquiv_symm_comp]
      rfl
    rw [eq, ev_simplex]
  obtain ⟨z,hz,hx,hy⟩ := extend n _ _ _ l r (p.1.property.2.trans p.2.property.1.symm)
  have x : (wideTests a b).holds _ (side 2 z) := hx.symm ▸ p.1.property
  have y : (wideTests b c).holds _ (side 0 z) := hy.symm ▸ p.2.property
  let t : (Tri a b c) _⦋n⦌ := ⟨z,x,y,fixedLong z x.1 y.2⟩
  refine ⟨⟨⟨yonedaEquiv.symm t,evalTri_inj _ _ ?_,?_⟩⟩⟩
  · change (∂Δ[n].ι ≫ _) ▷ _ ≫ _ = _
    rw [comp_whiskerRight,Category.assoc,evalTri_simplex]
    exact hz
  · rw [yonedaEquiv_symm_comp]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

def insert (T : SSet.{u}) : T ⟶ Δ[0] ⊗ T :=
  CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T)

lemma insert_snd (T : SSet.{u}) : insert T ≫ snd _ _ = 𝟙 T := rfl

lemma snd_insert (T : SSet.{u}) : snd Δ[0] T ≫ insert T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rfl

lemma pinch_zero : Pinch.{u} ⦋0⦌ = snd Δ[0] Δ[1] := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  apply stdSimplex.objEquiv.injective
  ext t : 3
  change (pinchOrder ⦋0⦌ ((stdSimplex.objEquiv z.1).toOrderHom t)
    ((stdSimplex.objEquiv z.2).toOrderHom t)) = ((stdSimplex.objEquiv z.2).toOrderHom t)
  generalize (stdSimplex.objEquiv z.2).toOrderHom t = k
  generalize (stdSimplex.objEquiv z.1).toOrderHom t = j
  fin_cases j; fin_cases k <;> rfl

def pt (e : Edge a b) := (RightPinch a b).app _ (EdgeProof.points a b e)

lemma pt_val (e : Edge a b) : (pt e).val = snd _ _ ≫ yonedaEquiv.symm e.edge := by
  change Pinch ⦋0⦌ ≫ yonedaEquiv.symm e.edge ≫ 𝟙 X = _
  rw [pinch_zero, Category.comp_id]
  rfl

lemma edgeOf (m : Δ[1] ⟶ X) (l : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.const a)
    (r : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const b) :
    ∃ e : Edge a b, yonedaEquiv.symm e.edge = m := by
  refine ⟨Edge.mk (yonedaEquiv m) ?_ ?_,Equiv.symm_apply_apply _ _⟩
  all_goals
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  · simpa using l
  · simpa using r

def point (a b : X _⦋0⦌) : Edge a b ≃ (WideMap a b) _⦋0⦌ :=
  Equiv.ofBijective pt (by
    constructor
    · intro e f h
      have eq := congrArg (fun p : (WideMap a b) _⦋0⦌ => insert Δ[1] ≫ p.val) h
      dsimp only at eq
      rw [pt_val,pt_val,← Category.assoc,insert_snd,Category.id_comp,
        ← Category.assoc,insert_snd,Category.id_comp] at eq
      exact Edge.ext (yonedaEquiv.symm.injective eq)
    · intro z
      have l : stdSimplex.δ (1 : Fin 2) ≫ insert Δ[1] = (ι₀ : Δ[0] ⟶ _) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.δ_one_eq_const
      have r : stdSimplex.δ (0 : Fin 2) ≫ insert Δ[1] = (ι₁ : Δ[0] ⟶ _) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · exact stdSimplex.δ_zero_eq_const
      obtain ⟨e,he⟩ := edgeOf (a := a) (b := b) (insert Δ[1] ≫ z.val)
        (by rw [← Category.assoc,l]; exact z.property.1)
        (by rw [← Category.assoc,r]; exact z.property.2)
      refine ⟨e,Subtype.ext ?_⟩
      rw [pt_val,he,← Category.assoc,snd_insert,Category.id_comp])

lemma triEq [Quasicategory X] (f : Edge a b) (g : Edge b c) (h : Edge a c)
    (d : Δ[2] ⟶ X)
    (l : stdSimplex.δ (2 : Fin 3) ≫ d = yonedaEquiv.symm f.edge)
    (r : stdSimplex.δ (0 : Fin 3) ≫ d = yonedaEquiv.symm g.edge)
    (m : stdSimplex.δ (1 : Fin 3) ≫ d = yonedaEquiv.symm h.edge) :
    edgeClass f ≫ edgeClass g = edgeClass h := by
  apply (EdgeProof.triangle f g h).mp
  refine ⟨Edge.CompStruct.mk (yonedaEquiv d) ?_ ?_ ?_⟩
  all_goals
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply]
    assumption

def diag : Δ[1] ⟶ Δ[1] ⊗ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)

def half (i j : Fin 2) : Δ[2] ⟶ Δ[1] ⊗ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (stdSimplex.σ i) (stdSimplex.σ j)

def col (i : Fin 2) : Δ[1] ⟶ Δ[1] ⊗ (Δ[1] : SSet.{u}) :=
  insert Δ[1] ≫ stdSimplex.δ i ▷ Δ[1]

lemma halves :
    stdSimplex.δ (2 : Fin 3) ≫ half.{u} 1 0 = ι₀ ∧
    stdSimplex.δ (0 : Fin 3) ≫ half.{u} 1 0 = col 0 ∧
    stdSimplex.δ (1 : Fin 3) ≫ half.{u} 1 0 = diag ∧
    stdSimplex.δ (2 : Fin 3) ≫ half.{u} 0 1 = col 1 ∧
    stdSimplex.δ (0 : Fin 3) ≫ half.{u} 0 1 = ι₁ ∧
    stdSimplex.δ (1 : Fin 3) ≫ half.{u} 0 1 = diag := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext t : 3 <;> fin_cases t <;> rfl

lemma col_eq (p : (WideMap a b) _⦋1⦌) (i : Fin 2) (e : Edge a b)
    (h : (WideMap a b).δ i p = point a b e) :
    col i ≫ p.val = yonedaEquiv.symm e.edge := by
  have w : stdSimplex.δ i ▷ Δ[1] ≫ p.val = (pt e).val :=
    congrArg (fun q : (WideMap a b) _⦋0⦌ => q.val) h
  rw [col,Category.assoc,w,pt_val,← Category.assoc,insert_snd,Category.id_comp]

lemma square [Quasicategory X] (f g : Edge a b)
    (e : Edge (point a b f) (point a b g)) : edgeClass f = edgeClass g := by
  let p := e.edge
  have l : ι₀ ≫ p.val = SSet.const a := p.property.1
  have r : ι₁ ≫ p.val = SSet.const b := p.property.2
  have d₀ : stdSimplex.δ (1 : Fin 2) ≫ diag.{u} = stdSimplex.δ (1 : Fin 2) ≫ ι₀ := by
    rw [stdSimplex.δ_one_eq_const]; rfl
  have d₁ : stdSimplex.δ (0 : Fin 2) ≫ diag.{u} = stdSimplex.δ (0 : Fin 2) ≫ ι₁ := by
    rw [stdSimplex.δ_zero_eq_const]; rfl
  obtain ⟨h,hh⟩ := edgeOf (a := a) (b := b) (diag ≫ p.val)
    (by rw [← Category.assoc,d₀,Category.assoc,l,comp_const])
    (by rw [← Category.assoc,d₁,Category.assoc,r,comp_const])
  obtain ⟨a₀,a₁,a₂,b₀,b₁,b₂⟩ := halves.{u}
  have u₁ := triEq (.id a) g h (half 1 0 ≫ p.val)
    (by rw [← Category.assoc,a₀,l,Edge.id_edge,← stdSimplex.σ_comp_yonedaEquiv_symm];simp)
    (by rw [← Category.assoc,a₁];exact col_eq p 0 g e.tgt_eq)
    (by rw [← Category.assoc,a₂,hh])
  have u₂ := triEq f (.id b) h (half 0 1 ≫ p.val)
    (by rw [← Category.assoc,b₀];exact col_eq p 1 f e.src_eq)
    (by rw [← Category.assoc,b₁,r,Edge.id_edge,← stdSimplex.σ_comp_yonedaEquiv_symm];simp)
    (by rw [← Category.assoc,b₂,hh])
  rw [edgeTheory.unit, Category.id_comp] at u₁
  rw [edgeTheory.unit, Category.comp_id] at u₂
  exact u₂.trans u₁.symm

section
variable [Quasicategory X]

lemma rel (f g : Edge a b) :
    π₀Rel (point a b f) (point a b g) ↔ edgeClass f = edgeClass g := by
  constructor
  · rintro ⟨e⟩
    exact square f g e
  · intro h
    obtain ⟨e⟩ := (EdgeProof.path_eq f g).mpr h
    exact ⟨e.map (RightPinch a b)⟩

def desc (a b : X _⦋0⦌) : π₀ (WideMap a b) → (vertex a ⟶ vertex b) :=
  π₀.lift (fun x => edgeClass ((point a b).symm x)) (by
    intro x y e
    apply (rel _ _).mp
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ⟨e⟩)

lemma rep (e : Edge a b) : desc a b (π₀.mk (point a b e)) = edgeClass e := by
  simp [desc]

def classes (a b : X _⦋0⦌) : π₀ (WideMap a b) ≃ (vertex a ⟶ vertex b) :=
  Equiv.ofBijective (desc a b) (by
    constructor
    · intro x y
      have h : Function.Surjective (fun f : Edge a b => π₀.mk (point a b f)) :=
        π₀.mk_surjective.comp (point a b).surjective
      obtain ⟨f,rfl⟩ := h x
      obtain ⟨g,rfl⟩ := h y
      dsimp only
      rw [rep,rep]
      intro e
      exact π₀.sound ((rel f g).mpr e).some
    · intro x
      obtain ⟨e,rfl⟩ := EdgeProof.surj x
      exact ⟨_,rep e⟩)

omit [Quasicategory X] in
lemma readSide (d : Δ[0] ⊗ Δ[2] ⟶ X) (i : Fin 3) (e : Edge a b)
    (he : (point a b e).val = side i d) :
    stdSimplex.δ i ≫ insert Δ[2] ≫ d = yonedaEquiv.symm e.edge := by
  have eq : stdSimplex.δ i ≫ insert.{u} Δ[2] = insert Δ[1] ≫ Δ[0] ◁ stdSimplex.δ i := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rfl
  rw [← Category.assoc,eq,Category.assoc]
  change insert Δ[1] ≫ side i d = _
  rw [← he,show (point a b e).val = _ from pt_val e,← Category.assoc,insert_snd,Category.id_comp]

lemma triangle (d : (Tri a b c) _⦋0⦌) :
    classes a c (π₀.mk ((long a b c).app _ d)) =
      classes a b (π₀.mk ((short a b c).app _ d).1) ≫
      classes b c (π₀.mk ((short a b c).app _ d).2) := by
  obtain ⟨f,hf⟩ := (point a b).surjective ((short a b c).app _ d).1
  obtain ⟨g,hg⟩ := (point b c).surjective ((short a b c).app _ d).2
  obtain ⟨h,hh⟩ := (point a c).surjective ((long a b c).app _ d)
  rw [← hf,← hg,← hh]
  change desc a c (π₀.mk (point a c h)) = desc a b (π₀.mk (point a b f)) ≫ desc b c (π₀.mk (point b c g))
  rw [rep,rep,rep]
  exact (triEq f g h (insert Δ[2] ≫ d.val)
    (readSide _ 2 _ (congrArg Subtype.val hf))
    (readSide _ 0 _ (congrArg Subtype.val hg))
    (readSide _ 1 _ (congrArg Subtype.val hh))).symm
end

def theory : Theory.{u} where
  edges := edgeTheory
  trivial := trivial
  sectionMap a b c := (sectionHomotopy _ (trivial a b c)).choose
  rightInv a b c := (sectionHomotopy _ (trivial a b c)).choose_spec.1
  leftInv a b c := (sectionHomotopy _ (trivial a b c)).choose_spec.2
  point := point
  value := pt_val
  classes := classes
  represents := rep
  triangle := triangle

lemma postRows (p : X ⟶ Y) (d : T ⊗ Δ[1] ⟶ X)
    (h : ι₀ ≫ d = SSet.const a ∧ ι₁ ≫ d = SSet.const b) :
    ι₀ ≫ d ≫ p = SSet.const (p.app _ a) ∧ ι₁ ≫ d ≫ p = SSet.const (p.app _ b) := by
  rw [← Category.assoc,h.1,const_comp,← Category.assoc,h.2,const_comp]
  exact ⟨rfl,rfl⟩

def post (a b c : X _⦋0⦌) (p : X ⟶ Y) :
    Tri a b c ⟶ Tri (p.app _ a) (p.app _ b) (p.app _ c) where
  app _ := TypeCat.ofHom fun d => ⟨d.val ≫ p,
    postRows p _ d.property.1,postRows p _ d.property.2.1,postRows p _ d.property.2.2⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro d
    apply Subtype.ext
    rfl

lemma postShort (a b c : X _⦋0⦌) (p : X ⟶ Y) :
    post a b c p ≫ short _ _ _ = short a b c ≫ (WideMapPost a b p ⊗ₘ WideMapPost b c p) := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro d
  apply Prod.ext <;> apply Subtype.ext <;> rfl

lemma postLong (a b c : X _⦋0⦌) (p : X ⟶ Y) :
    post a b c p ≫ long _ _ _ = long a b c ≫ WideMapPost a c p := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro d
  apply Subtype.ext
  rfl

lemma postClass (W : Theory.{u}) [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (x : (WideMap a b) _⦋0⦌) :
    W.classes _ _ (π₀.mk ((WideMapPost a b p).app _ x)) =
      W.edges.push p (W.classes a b (π₀.mk x)) := by
  obtain ⟨e,rfl⟩ := (W.point a b).surjective x
  have h : (WideMapPost a b p).app _ (W.point a b e) = W.point _ _ (e.map p) := by
    apply Subtype.ext
    change (W.point a b e).val ≫ p = _
    rw [W.value,W.value,Category.assoc,yonedaEquiv_symm_comp]
    rfl
  rw [h,W.represents,W.represents,W.edges.push_class]

lemma natural (W : Theory.{u}) : Natural W := by
  intro X Y _ _ p a b c s hs
  obtain ⟨H,h₀,h₁,h⟩ := W.leftInv (p.app _ a) (p.app _ b) (p.app _ c)
  let v := s ≫ post a b c p
  have hv : v ≫ short _ _ _ = (WideMapPost a b p ⊗ₘ WideMapPost b c p) := by
    unfold v
    rw [Category.assoc,postShort,← Category.assoc,hs,Category.id_comp]
  refine ⟨v ▷ Δ[1] ≫ H ≫ long _ _ _,?_,?_,?_⟩
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.assoc (short _ _ _),← Category.assoc v,hv]
    rfl
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁,Category.id_comp]
    unfold v
    rw [Category.assoc,postLong]
  · intro Z _ q x y t
    let d := H.app _ (v.app _ (x,y),t)
    have hd : (short _ _ _).app _ d =
        ((WideMapPost a b p).app _ x, (WideMapPost b c p).app _ y) :=
      (congrArg (fun f => f.app _ (v.app _ (x,y),t)) h).trans
        (congrArg (fun f => f.app _ (x,y)) hv)
    change W.edges.push q (W.classes _ _ (π₀.mk ((long _ _ _).app _ d))) = _
    rw [W.triangle,hd,W.edges.push_comp]
    dsimp only
    rw [postClass,postClass,W.edges.composite,W.edges.composite]

theorem theory_exists : result.{u} := by
  refine ⟨theory,natural theory,?_⟩
  intro X _ a b c x y
  have h := theory.triangle ((theory.sectionMap a b c).app _ (x,y))
  have w : (short a b c).app _ ((theory.sectionMap a b c).app _ (x,y)) = (x,y) :=
    congrArg (fun f => f.app _ (x,y)) (theory.rightInv a b c)
  rw [w] at h
  exact h

end
end JointFoundations.FND08.WideComposition
