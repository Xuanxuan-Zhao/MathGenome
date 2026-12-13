import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongSegal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongCompactPowers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStrongOuterHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStrongCompactPowers
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotExtensionStrongRestriction
open Mot Mot.StrongSegal MotYonedaFree MotYonedaFree.Transport
section Composition
open MotMappingCore Pointwise MonoidalClosed

lemma corePath {A D : SSet.{v}} [D.Quasicategory] (H : Family ⦋1⦌ A D)
    (h : CoreFamily H) :
    NaturallyEquivalent (lift (SSet.const (stdSimplex.const 1 0 _)) (𝟙 A) ≫ H)
      (lift (SSet.const (stdSimplex.const 1 1 _)) (𝟙 A) ≫ H) := by
  let z := SSet.yonedaEquiv (curry ((β_ A Δ[1]).hom ≫ H))
  have hz : Prism.un z = (β_ A Δ[1]).hom ≫ H := by
    rw [Prism.un,show z = _ from rfl,Equiv.symm_apply_apply,uncurry_curry]
  have good : Good z := by
    apply detect
    intro x
    have e : (MappingCore.evaluate D x).app _ z =
        H.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), A.σ 0 x) := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((MappingCore.evaluate D x).app _ z),
        Prism.evaluate_un,hz]
      have a : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by decide
      change H.app _ (_, A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = _
      rw [a]; rfl
    rw [e]
    exact h _ _
  have face (i : Fin 2) : (Mapping A D).δ i z =
      Named (lift (SSet.const (stdSimplex.const 1 i.rev _)) (𝟙 A) ≫ H) := by
    apply Prism.un_inj
    rw [Prism.un_face,hz,Prism.un,SSet.yonedaEquiv_symm_zero,Named,← const_comp,
      name,uncurry_natural_left,uncurry_curry]
    fin_cases i
    · erw [stdSimplex.δ_zero_eq_const]; rfl
    · erw [stdSimplex.δ_one_eq_const]; rfl
  unfold NaturallyEquivalent
  rw [show (0 : Fin 2) = (1 : Fin 2).rev from rfl,← face]
  have a := face 0
  change (Mapping A D).δ 0 z = Named (lift (SSet.const (stdSimplex.const 1 1 _)) (𝟙 A) ≫ H) at a
  rw [← a]
  unfold Good at good
  exact ⟨asIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' z))⟩


abbrev Tri := CoherentSimplex SSet.Quasicategory.{v} true ⦋2⦌
private def sideSet (j : Fin 3) : Set (Index ⦋2⦌) :=
  (SimplexCategory.δ j).toOrderHom '' Set.univ
private lemma sideOK (j : Fin 3) (m : SimplexCategory) :
    Admissible (m := m) ((SimplexCategory.δ j).toOrderHom 0)
      ((SimplexCategory.δ j).toOrderHom 1) (fun _ => sideSet j) :=
  admissible_image (SimplexCategory.δ j)
    (show Admissible (n := ⦋1⦌) (m := m) 0 1 (fun _ => Set.univ) from
    ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,
      fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩)

private def pathFlag : Flag ⦋2⦌ ⦋1⦌ :=
  fun i => if i = 0 then sideSet 1 else sideSet 2 ∪ sideSet 0

private lemma pathOK : Admissible 0 2 pathFlag := by
  have a := (sideOK 1 ⦋0⦌).2 0
  have b := (sideOK 2 ⦋0⦌).2 0
  have c := (sideOK 0 ⦋0⦌).2 0
  change 0 ∈ sideSet 1 ∧ 2 ∈ sideSet 1 ∧ _ at a
  change 0 ∈ sideSet 2 ∧ 1 ∈ sideSet 2 ∧ _ at b
  change 1 ∈ sideSet 0 ∧ 2 ∈ sideSet 0 ∧ _ at c
  constructor
  · intro i j h
    unfold pathFlag
    split_ifs with hi hj
    · exact le_rfl
    · intro t _
      change Fin 3 at t
      fin_cases t
      · exact Or.inl b.1
      · exact Or.inl b.2.1
      · exact Or.inr c.2.1
    · rename_i hj; exact (hi (le_antisymm (hj ▸ h) (Fin.zero_le _))).elim
    · exact le_rfl
  · intro i
    refine ⟨?_,?_,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩
    · unfold pathFlag; split
      · exact a.1
      · exact Or.inl b.1
    · unfold pathFlag; split
      · exact a.2.1
      · exact Or.inr c.2.1

private lemma actionAt (t : Tri.{v}) {i j : Index ⦋2⦌} {s : Flag ⦋2⦌ ⦋1⦌}
    (h : Admissible i j s) (k : Fin 2) {m : SimplexCategory}
    (r : Flag ⦋2⦌ m) (hr : Admissible i j r) (e : r = fun _ => s k)
    (x : (t.ob i).val.obj (op m)) :
    (lift (SSet.const (stdSimplex.const 1 k _)) (𝟙 _) ≫ t.act i j _ s h).app _ x =
      run (t.act i j m r hr) x := by
  subst r
  have p := t.natural i j _ s h m (SimplexCategory.const m ⦋1⦌ k) hr
  erw [p]
  rfl

private lemma sideAt (t : Tri.{v}) (j : Fin 3) {m : SimplexCategory}
    (x : (t.ob ((SimplexCategory.δ j).toOrderHom 0)).val.obj (op m)) :
    (edgeFunctor (Categories.δ j t)).app _ x =
    run (t.act _ _ m _ (sideOK j m)) x := by
  have p := t.natural _ _ _ _ (sideOK j ⦋0⦌) m
    (SimplexCategory.const m ⦋0⦌ 0) (sideOK j m)
  erw [p]
  rfl

theorem triangleComposition (t : Tri.{v}) :
    NaturallyEquivalent (edgeFunctor (Categories.δ 1 t))
      (edgeFunctor (Categories.δ 2 t) ≫ edgeFunctor (Categories.δ 0 t)) := by
  have : (t.ob 2).val.Quasicategory := (t.ob 2).property
  let H := t.act 0 2 _ _ pathOK
  have e := corePath H (t.inv _ _ _ _ pathOK rfl)
  have l : lift (SSet.const (stdSimplex.const 1 0 _)) (𝟙 _) ≫ H =
      edgeFunctor (Categories.δ 1 t) := by
    ext m x
    exact (actionAt t pathOK 0 _ (sideOK 1 _) rfl x).trans (sideAt t 1 x).symm
  have r : lift (SSet.const (stdSimplex.const 1 1 _)) (𝟙 _) ≫ H =
      edgeFunctor (Categories.δ 2 t) ≫ edgeFunctor (Categories.δ 0 t) := by
    ext m x
    have h : Admissible (m := m.unop) (n := ⦋2⦌) 0 2 (fun _ => pathFlag 1) :=
      ⟨monotone_const,fun _ => pathOK.2 1⟩
    refine (actionAt t pathOK 1 _ h rfl x).trans ?_
    refine (t.comp 0 1 2 _ _ _ _ (sideOK 2 _) (sideOK 0 _) h (fun _ => rfl) x).trans ?_
    exact ((sideAt t 0 _).trans (congrArg (fun y => run (t.act _ _ _ _ (sideOK 0 _)) y) (sideAt t 2 x))).symm
  rw [l,r] at e
  exact e


def Displays {A D : SSet.{v}} (z : CoherentSimplex SSet.Quasicategory true ⦋1⦌)
    (f : A ⟶ D) : Prop :=
  ∃ (a : (z.ob 0).val = A) (b : (z.ob 1).val = D),
    eqToHom a.symm ≫ edgeFunctor z ≫ eqToHom b = f

private lemma transportComposition {A B C X Y Z : SSet.{v}}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (e : NaturallyEquivalent h (f ≫ g)) (a : A = X) (b : B = Y) (c : C = Z) :
    NaturallyEquivalent (eqToHom a.symm ≫ h ≫ eqToHom c)
      ((eqToHom a.symm ≫ f ≫ eqToHom b) ≫ (eqToHom b.symm ≫ g ≫ eqToHom c)) := by
  subst X Y Z
  simpa using e

lemma displayedComposition {A B C : SSet.{v}} (t : Tri.{v})
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (p : Displays (Categories.δ 2 t) f) (q : Displays (Categories.δ 0 t) g)
    (r : Displays (Categories.δ 1 t) h) : NaturallyEquivalent h (f ≫ g) := by
  obtain ⟨a,b,rfl⟩ := p
  obtain ⟨_,c,rfl⟩ := q
  obtain ⟨_,_,rfl⟩ := r
  exact transportComposition _ _ _ (triangleComposition t) a b c

end Composition

section Paths
open MotMappingCore Pointwise Comparison MonoidalClosed

lemma degenerateDisplays (x : Vertex Categories.{v}) :
    Displays (Categories.σ 0 x) (𝟙 (underlying x)) := by
  refine ⟨rfl,rfl,?_⟩
  erw [eqToHom_refl,Category.id_comp,Category.comp_id]
  ext m a
  let z := Categories.σ 0 x
  have h : Admissible (n := ⦋1⦌) (m := m.unop) 0 1 (fun _ => Set.univ) :=
    ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
      ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  have k : Admissible (n := ⦋1⦌) (m := ⦋0⦌) 0 1 (fun _ => Set.univ) :=
    ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
      ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  have e : (edgeFunctor z).app _ a = run (z.act _ _ _ _ h) a := by
    have w := z.natural _ _ _ _ k m.unop (SimplexCategory.const _ ⦋0⦌ 0) h
    erw [w]
    rfl
  refine e.trans (x.unit 0 _ _ (admissible_image (SimplexCategory.σ 0) h) ?_ a)
  intro t
  ext i
  constructor
  · intro _
    exact Subsingleton.elim (α := Fin 1) _ _
  · intro _
    exact ⟨0,Set.mem_univ _,Subsingleton.elim (α := Fin 1) _ _⟩

lemma displayedSquare {A B C D : SSet.{v}} {f : A ⟶ B} {g : B ⟶ D}
    {p : A ⟶ C} {q : C ⟶ D} (l r : Tri.{v})
    (s : Categories.δ 1 l = Categories.δ 1 r)
    (hf : Displays (Categories.δ 2 l) f) (hg : Displays (Categories.δ 0 l) g)
    (hp : Displays (Categories.δ 2 r) p) (hq : Displays (Categories.δ 0 r) q) :
    NaturallyEquivalent (f ≫ g) (p ≫ q) := by
  have ex : ∃ d : A ⟶ D, Displays (Categories.δ 1 l) d := by
    obtain ⟨a,_,_⟩ := hf
    obtain ⟨_,b,_⟩ := hg
    exact ⟨_,a,b,rfl⟩
  obtain ⟨d,hd⟩ := ex
  have a := displayedComposition l hf hg hd
  rw [s] at hd
  have b := displayedComposition r hp hq hd
  exact ⟨a.some.symm ≪≫ b.some⟩


end Paths
end GeoVolumeTwo.MotExtensionStrongRestriction

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction SeveralVariables
open MotYonedaFree MotYonedaFree.Transport MonoidalClosed

section Powers
variable {X Y Z : SSet.{v}} {n : ℕ}

def tuple (f : Fin n → (X ⟶ Y)) : X ⟶ power Y n where
  app m := ↾fun x i => (f i).app m x
  naturality := by
    intro m l a
    ext x
    funext i
    exact NatTrans.naturality_apply (f i) a x

def replaceAt (f : Fin n → (X ⟶ Y)) (i : Fin n) :
    Mapping X Y ⟶ Mapping X (power Y n) :=
  curry (tuple (fun j => if j = i then uncurry (𝟙 (Mapping X Y))
    else fst X (Mapping X Y) ≫ f j))

lemma replaceAt_named (f : Fin n → (X ⟶ Y)) (i : Fin n) (a : X ⟶ Y) :
    (replaceAt f i).app _ (Named a) =
      Named (tuple (fun j => if j = i then a else f j)) := by
  have e : name a ≫ replaceAt f i = name (tuple (fun j => if j = i then a else f j)) := by
    apply uncurry_injective
    rw [replaceAt,uncurry_natural_left,uncurry_curry,name, name, uncurry_curry]
    have h : (X ◁ curry ((ρ_ X).hom ≫ a)) ≫ uncurry (𝟙 (Mapping X Y)) =
        (ρ_ X).hom ≫ a := by
      rw [← uncurry_natural_left,Category.comp_id,uncurry_curry]
    ext m x
    funext j
    change ((if j = i then uncurry (𝟙 (Mapping X Y)) else fst X _ ≫ f j) :
      X ⊗ Mapping X Y ⟶ Y).app _ _ = (if j = i then a else f j).app _ _
    split
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x
    · rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit

lemma tuple_congr (f g : Fin n → (X ⟶ Y)) (h : ∀ i, NaturallyEquivalent (f i) (g i)) :
    NaturallyEquivalent (tuple f) (tuple g) := by
  let t (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then g j else f j
  suffices ∀ s, NaturallyEquivalent (tuple f) (tuple (t s)) by
    simpa [t] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [t, Finset.notMem_empty, ite_false]
    exact ⟨Iso.refl _⟩
  | @insert i s hi ih =>
    have e := transportIso (replaceAt (t s) i) (x := Named (f i)) (y := Named (g i)) (h i)
    rw [replaceAt_named,replaceAt_named] at e
    have l : (fun j => if j = i then f i else t s j) = t s := by
      funext j
      by_cases a : j = i <;> simp [a,t,hi]
    have r : (fun j => if j = i then g i else t s j) = t (insert i s) := by
      funext j
      by_cases a : j = i <;> simp [a,t]
    rw [l,r] at e
    exact ⟨ih.some ≪≫ e.some⟩

lemma coordinate_congr {f g : X ⟶ power Y n}
    (h : ∀ i, NaturallyEquivalent (f ≫ coord Y i) (g ≫ coord Y i)) :
    NaturallyEquivalent f g :=
  by
    have eta (a : X ⟶ power Y n) : tuple (fun i => a ≫ coord Y i) = a := by
      ext m x; funext i; rfl
    have e := tuple_congr (fun i => f ≫ coord Y i) (fun i => g ≫ coord Y i) h
    rwa [eta,eta] at e

lemma powEquiv {f : X ⟶ Y} (h : CategoricalEquivalence f) (n : ℕ) :
    CategoricalEquivalence (powMap f n) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨powMap g n,coordinate_congr fun i => ?_,coordinate_congr fun i => ?_⟩
  · have e := whisker l (coord X i) (𝟙 X)
    rw [Category.comp_id, Category.comp_id] at e
    exact e
  · have e := whisker r (coord Y i) (𝟙 Y)
    rw [Category.comp_id, Category.comp_id] at e
    exact e
end Powers
end GeoVolumeTwo.MotStrongSegal
namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction
open MotYonedaFree MotYonedaFree.Transport MonoidalClosed MotMappingCore
open DiagramHorns (J D prism unitEdge family)
variable {F G B : SM.{u}}

lemma prismEnds (a : Vertex (strong F G)) :
    (J ◁ atVertex 1 0) ≫ prism a = (ρ_ J).hom ≫ F.val ∧
    (J ◁ atVertex 1 1) ≫ prism a = (ρ_ J).hom ≫ G.val := by
  have h := MappingUniversal.mem (SSet.const (X := 𝟙_ SSet) a)
  rw [const_comp] at h
  have e (j : Fin 2) : atVertex 1 j ≫ unname a.val.2 =
      SSet.const (X := 𝟙_ SSet) a.val.2 ≫ evalAt _ 1 j := by
    rw [← end_uncurry]
    rfl
  constructor
  · erw [prism,← uncurry_natural_left,e,h.1,Named,← const_comp]
    change uncurry (SSet.const (X := 𝟙_ SSet) PUnit.unit ≫ name F.val) = _
    rw [uncurry_natural_left,name,uncurry_curry]
    rfl
  · erw [prism,← uncurry_natural_left,e,h.2,Named,← const_comp]
    change uncurry (SSet.const (X := 𝟙_ SSet) PUnit.unit ≫ name G.val) = _
    rw [uncurry_natural_left,name,uncurry_curry]
    rfl

abbrev obj (n : ℕ) : Vertex J.{u} := nerveEquiv.symm ⟨n⟩
abbrev vertical (a : Vertex (strong F G)) (n : ℕ) :=
  (prism a).app _ (J.σ 0 (obj n),unitEdge)

lemma vertical_eval (a : Vertex (strong F G)) (n : ℕ) :
    vertical a n = SSet.yonedaEquiv (unname a.val.2 ≫ Diagram.evaluate Categories (obj n)) := by
  rw [SSet.yonedaEquiv_comp]
  let z := SSet.yonedaEquiv (unname a.val.2)
  change _ = (MappingCore.evaluate Categories (obj n)).app _ z
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((MappingCore.evaluate Categories (obj n)).app _ z),
    Pointwise.Prism.evaluate_un,Pointwise.Prism.un,show z = _ from rfl,Equiv.symm_apply_apply]
  rfl

lemma vertEnds (a : Vertex (strong F G)) (n : ℕ) :
    ((vertical a n).ob 0).val = value F.val n ∧
    ((vertical a n).ob 1).val = value G.val n := by
  have side (j : Fin 2) : Categories.δ j (vertical a n) =
      (prism a).app _ (obj n, Δ[1].δ j unitEdge) := by
    erw [vertical,← δ_naturality_apply (prism a)]
    change (prism a).app _ (J.δ j (J.σ 0 (obj n)),_) = _
    have e : J.δ j (J.σ 0 (obj n)) = obj n := by
      fin_cases j
      · exact δ_comp_σ_self_apply 0 _
      · exact δ_comp_σ_succ_apply 0 _
    rw [e]
    rfl
  constructor
  · apply congrArg underlying (side 1 |>.trans ?_)
    refine Eq.trans ?_ (congrArg (fun f : J ⊗ 𝟙_ SSet ⟶ D => f.app (op ⦋0⦌) (obj n,PUnit.unit)) (prismEnds a).1)
    apply congrArg ((prism a).app _)
    apply Prod.ext
    · rfl
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
  · apply congrArg underlying (side 0 |>.trans ?_)
    refine Eq.trans ?_ (congrArg (fun f : J ⊗ 𝟙_ SSet ⟶ D => f.app (op ⦋0⦌) (obj n,PUnit.unit)) (prismEnds a).2)
    apply congrArg ((prism a).app _)
    apply Prod.ext
    · rfl
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl

def atArity (a : Vertex (strong F G)) (n : ℕ) : value F.val n ⟶ value G.val n :=
  eqToHom (vertEnds a n).1.symm ≫ edgeFunctor (vertical a n) ≫ eqToHom (vertEnds a n).2

lemma vertRep (a : Vertex (strong F G)) (n : ℕ) :
    Represents (vertical a n) (atArity a n) :=
  ⟨(vertEnds a n).1,(vertEnds a n).2,rfl⟩

lemma underlying_iff (a : Vertex (strong F G)) (f : base F ⟶ base G) :
    Underlying a f ↔ atArity a 1 = f := by
  change Represents (SSet.yonedaEquiv (unname a.val.2 ≫ Diagram.evaluate Categories (obj 1))) f ↔ _
  rw [← vertical_eval]
  exact ⟨fun ⟨_,_,e⟩ => e,fun e => e ▸ vertRep a 1⟩

lemma splitEdge {X Y Z : SSet.{v}} (p : X ⊗ Y ⟶ Z) (x : X _⦋1⦌) (y : Y _⦋1⦌) :
    ∃ t : Z _⦋2⦌, Z.δ 2 t = p.app _ (x,Y.σ 0 (Y.δ 1 y)) ∧
      Z.δ 1 t = p.app _ (x,y) ∧ Z.δ 0 t = p.app _ (X.σ 0 (X.δ 0 x),y) := by
  refine ⟨p.app _ (X.σ 1 x,Y.σ 0 y),?_,?_,?_⟩
  · exact (δ_naturality_apply p 2 _).symm.trans (congrArg (p.app _) (Prod.ext
      (δ_comp_σ_succ_apply 1 x) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y)))
  · exact (δ_naturality_apply p 1 _).symm.trans (congrArg (p.app _) (Prod.ext
      (δ_comp_σ_self_apply 1 x) (δ_comp_σ_succ_apply 0 y)))
  · exact (δ_naturality_apply p 0 _).symm.trans (congrArg (p.app _) (Prod.ext
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) x) (δ_comp_σ_self_apply 0 y)))

lemma prismTriangles (a : Vertex (strong F G)) (α : J _⦋1⦌) :
    ∃ l r : Tri.{u+1}, Categories.δ 1 l = (prism a).app _ (α,unitEdge) ∧
      Categories.δ 1 r = (prism a).app _ (α,unitEdge) ∧
      Categories.δ 2 l = (prism a).app _ (J.σ 0 (J.δ 1 α),unitEdge) ∧
      Categories.δ 0 l = G.val.app _ α ∧
      Categories.δ 2 r = F.val.app _ α ∧
      Categories.δ 0 r = (prism a).app _ (J.σ 0 (J.δ 0 α),unitEdge) := by
  obtain ⟨l,ll,ld,lr⟩ := splitEdge ((β_ Δ[1] J).hom ≫ prism a) unitEdge α
  obtain ⟨r,rl,rd,rr⟩ := splitEdge (prism a) α unitEdge
  refine ⟨l,r,ld,rd,ll,lr.trans ?_,rl.trans ?_,rr⟩
  · refine Eq.trans ?_ (congrArg (fun f : J ⊗ 𝟙_ SSet ⟶ D => f.app (op ⦋1⦌) (α,PUnit.unit)) (prismEnds a).2)
    apply congrArg ((prism a).app _)
    apply Prod.ext
    · rfl
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  · refine Eq.trans ?_ (congrArg (fun f : J ⊗ 𝟙_ SSet ⟶ D => f.app (op ⦋1⦌) (α,PUnit.unit)) (prismEnds a).1)
    apply congrArg ((prism a).app _)
    apply Prod.ext
    · rfl
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl

lemma inert_naturality (a : Vertex (strong F G)) (n : ℕ) (i : Fin n) :
    NaturallyEquivalent (atArity a n ≫ Mot.projection G.val n i)
      (Mot.projection F.val n i ≫ atArity a 1) := by
  let e := nerve.edgeMk (inert.{u+2} n i)
  obtain ⟨l,r,d,d',p,q,s,t⟩ := prismTriangles a e.edge
  apply displayedSquare l r (d.trans d'.symm)
  · rw [p,e.src_eq]; exact vertRep a n
  · rw [q]; exact ⟨congrArg Mot.underlying (e.map G.val).src_eq,
      congrArg Mot.underlying (e.map G.val).tgt_eq,rfl⟩
  · rw [s]; exact ⟨congrArg Mot.underlying (e.map F.val).src_eq,
      congrArg Mot.underlying (e.map F.val).tgt_eq,rfl⟩
  · rw [t,e.tgt_eq]; exact vertRep a 1

lemma mixedTriangle {T : SSet.{u+2}} (g : T ⟶ strong B G)
    (α : J _⦋1⦌) (τ : T _⦋1⦌) :
    ∃ t : Tri.{u+1}, Categories.δ 2 t = (prism (B := B) (F := G) (g.app _ (T.δ 1 τ))).app _ (α,unitEdge) ∧
      Categories.δ 1 t = (family g).app _ (α,unitEdge,τ) ∧
      Categories.δ 0 t = Categories.σ 0 (G.val.app _ (J.δ 0 α)) := by
  obtain ⟨t,l,d,r⟩ := splitEdge ((α_ J Δ[1] T).hom ≫ family g) (α,unitEdge) τ
  refine ⟨t,l.trans ?_,d,r.trans ?_⟩
  · let x := T.δ 1 τ
    have h : (α_ J Δ[1] (𝟙_ SSet)).hom ≫
        J ◁ (Δ[1] ◁ SSet.const (X := 𝟙_ SSet) x) ≫ family g =
        (ρ_ (J ⊗ Δ[1])).hom ≫ prism (B := B) (F := G) (g.app _ x) := by
      rw [family,← uncurry_natural_left,← uncurry_natural_left,
        ← Category.assoc (SSet.const x),const_comp,const_comp,prism,unname,uncurry_natural_left]
      rfl
    refine Eq.trans ?_ (congrArg (fun f : (J ⊗ Δ[1]) ⊗ 𝟙_ SSet ⟶ D =>
      f.app (op ⦋1⦌) ((α,unitEdge),PUnit.unit)) h)
    apply congrArg ((family g).app _)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change T.σ 0 x = T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    rfl
  · have h : J ◁ MappingCore.atEnd 1 T ≫ family g = fst _ _ ≫ G.val := by
      rw [family,← uncurry_natural_left,end_uncurry]
      erw [(MappingUniversal.mem g).2,Named,← const_comp,uncurry_natural_left,name,uncurry_curry]
      rfl
    refine Eq.trans ?_ ((congrArg (fun f : J ⊗ T ⟶ D =>
      f.app (op ⦋1⦌) (J.σ 0 (J.δ 0 α),τ)) h).trans (σ_naturality_apply G.val 0 _))
    apply congrArg ((family g).app _)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

open SeveralVariables (powMap)
lemma powerSquare {C E : SSet.{u+1}} (i : Vertex (strong B F))
    (e : base F ⟶ C) (b : base B ⟶ E) (j : E ⟶ C)
    (h : NaturallyEquivalent (atArity i 1 ≫ e) (b ≫ j)) (n : ℕ) :
    NaturallyEquivalent (atArity i n ≫ segalMap F.val n ≫ powMap e n)
      ((segalMap B.val n ≫ powMap b n) ≫ powMap j n) := by
  apply coordinate_congr
  intro k
  have l := whisker (inert_naturality i n k) (𝟙 _) e
  have r := whisker h (Mot.projection B.val n k) (𝟙 _)
  rw [Category.id_comp,Category.id_comp,Category.assoc,Category.assoc] at l
  rw [Category.comp_id,Category.comp_id] at r
  exact ⟨l.some ≪≫ r.some⟩

lemma quasi (F : SM.{u}) (n : ℕ) : (value F.val n).Quasicategory :=
  ((F.val.app _ (obj n)).ob 0).property

theorem componentLift (localLift : SeveralVariables.Expected.localLift.{u})
    {C : SSet.{u+1}} [C.Quasicategory]
    (hr : StrongSegal.FilteredRestriction C) (e : base F ⟶ C)
    (he : CategoricalEquivalence e)
    (i : Vertex (strong B F)) (a : base B ⟶ base F)
    (b : base B ⟶ (StrongSegal.compacts C : SSet))
    (hi : CompactInclusion.Realizes (F := F) (B := B) e i a b)
    (hg : Target G) (n m : ℕ)
    (r : power C n ⟶ value F.val n)
    (l : NaturallyEquivalent ((segalMap F.val n ≫ powMap e n) ≫ r) (𝟙 _))
    (s : NaturallyEquivalent (r ≫ segalMap F.val n ≫ powMap e n) (𝟙 _)) :
    CoreLiftUpTo (atArity i n) (value G.val m) (SeveralVariables.P r (segalMap G.val m)) := by
  have := quasi B n
  have := quasi F n
  have := quasi G m
  have := quasi G 1
  obtain ⟨ha,hb,h⟩ := hi
  rw [← (underlying_iff i a).mp ha] at h
  intro U V
  exact localLift hr hg.1 n m (segalMap B.val n ≫ powMap b n)
    (segalMap F.val n ≫ powMap e n) (segalMap G.val m)
    (catComp (B.property n) (powEquiv hb n)) (catComp (F.property n) (powEquiv he n))
    (G.property m) r l s _ (powerSquare i e b _ h n)

end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport

lemma makeTriangle {X Y Z : SSet.{v}} (j : X ⟶ Y) (q : X ⟶ Z) (f : Y ⟶ Z)
    (x y : Categories.{v} _⦋1⦌) (s : Categories.δ 1 x = Categories.δ 1 y)
    (hx : Represents x j) (hy : Represents y q) (e : NaturallyEquivalent q (j ≫ f)) :
    ∃ t : Tri.{v}, Categories.δ 2 t = x ∧ Categories.δ 1 t = y ∧ Represents (Categories.δ 0 t) f := by
  obtain ⟨H,l,r⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm x)
    (SSet.yonedaEquiv.symm y) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm,s])
  have a := congrArg SSet.yonedaEquiv l
  have b := congrArg SSet.yonedaEquiv r
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] at a b
  obtain ⟨t,h,w⟩ := CategoryHorn.triangle j q f H (by rw [← a] at hx; exact hx)
    (by rw [← b] at hy; exact hy) e
  refine ⟨SSet.yonedaEquiv t,?_,?_,w⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp,← Equiv.apply_symm_apply SSet.yonedaEquiv x,← l,h]
    simp
  · rw [← stdSimplex.yonedaEquiv_δ_comp,← Equiv.apply_symm_apply SSet.yonedaEquiv y,← r,h]
    simp
open Limits
lemma ontoVertex {X Y : SSet.{v}} {p : X ⟶ Y} (h : Kan.Trivial p) (y : Vertex Y) :
    ∃ x : Vertex X, p.app _ x = y := by
  have : HasLiftingProperty (initial.to Y) p :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨by simp⟩
  exact ⟨sq.lift.app _ y, ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right _) y⟩

lemma ordinaryExtension {C E A : SSet.{u+1}} (hr : FilteredRestriction C)
    (he : Presentable.{u+1,u} E) (b : A ⟶ (compacts C : SSet))
    (hb : CategoricalEquivalence b) (g : A ⟶ E) :
    ∃ f : C ⟶ E, CompactGeneration.PreservesFiltered f ∧
      NaturallyEquivalent (b ≫ (compacts C).ι ≫ f) g := by
  obtain ⟨d,l,_⟩ := hb
  obtain ⟨x,hx⟩ := ontoVertex (hr E he) (Named (d ≫ g))
  refine ⟨unname x.val,onPart x,?_⟩
  have e : (compacts C).ι ≫ unname x.val = d ≫ g := by
    apply_fun Named
    · rw [← namedPre,namedUnname]
      exact hx
    · exact Function.LeftInverse.injective (g := unname) unnameNamed
  rw [e,← Category.assoc]
  have w := whisker l (𝟙 _) g
  rwa [Category.id_comp,Category.id_comp,Category.id_comp] at w

lemma comparePost {A C D : SSet.{v}} {p q : A ⟶ C}
    (w : NaturallyEquivalent p q) (f : C ⟶ D) :
    NaturallyEquivalent (p ≫ f) (q ≫ f) := by
  simpa only [Category.id_comp] using whisker w (𝟙 A) f

lemma comparePre {A C D : SSet.{v}} {p q : C ⟶ D}
    (f : A ⟶ C) (w : NaturallyEquivalent p q) :
    NaturallyEquivalent (f ≫ p) (f ≫ q) := by
  simpa only [Category.comp_id] using whisker w f (𝟙 D)

lemma cancelEquiv {A C D : SSet.{v}} {p q : A ⟶ C} (f : C ⟶ D)
    (hf : CategoricalEquivalence f) (w : NaturallyEquivalent (p ≫ f) (q ≫ f)) :
    NaturallyEquivalent p q := by
  obtain ⟨g,l,_⟩ := hf
  have a := comparePre p l
  have b := comparePre q l
  rw [Category.comp_id] at a b
  have c := comparePost w g
  rw [Category.assoc,Category.assoc] at c
  exact ⟨a.some.symm ≪≫ c.some ≪≫ b.some⟩
end GeoVolumeTwo.MotStrongSegal
namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open DiagramHorns (J D prism family unitEdge)
open SeveralVariables (powMap)
variable {B F G : SM.{u}} {C : SSet.{u+1}}

lemma verticalComparison (i : Vertex (strong B F)) (g : Vertex (strong B G))
    (e : base F ⟶ C) (f : C ⟶ base G)
    (w : NaturallyEquivalent (atArity i 1 ≫ e ≫ f) (atArity g 1)) (n : ℕ)
    (r : power (base G) n ⟶ value G.val n)
    (hr : NaturallyEquivalent (r ≫ segalMap G.val n) (𝟙 _)) :
    NaturallyEquivalent (atArity g n)
      (atArity i n ≫ segalMap F.val n ≫ powMap (e ≫ f) n ≫ r) := by
  apply cancelEquiv _ (G.property n)
  have a := powerSquare i (e ≫ f) (atArity g 1) (𝟙 _) (by rwa [Category.comp_id]) n
  have b := powerSquare g (𝟙 _) (atArity g 1) (𝟙 _) (by
    exact ⟨Iso.refl _⟩) n
  have d := comparePre (atArity i n ≫ segalMap F.val n ≫ powMap (e ≫ f) n) hr
  rw [Category.comp_id] at d
  simp only [Category.assoc]
  exact ⟨b.some ≪≫ a.some.symm ≪≫ d.some.symm⟩

lemma extendComponent (hr : FilteredRestriction C) (hg : Target G)
    (e : base F ⟶ C) (i : Vertex (strong B F)) (a : base B ⟶ base F)
    (b : base B ⟶ (compacts C : SSet))
    (hi : CompactInclusion.Realizes (F := F) (B := B) e i a b)
    (g : Vertex (strong B G)) :
    ∃ f : C ⟶ base G, CompactGeneration.PreservesFiltered f ∧
      NaturallyEquivalent (atArity i 1 ≫ e ≫ f) (atArity g 1) := by
  obtain ⟨ha,hb,h⟩ := hi
  obtain ⟨f,hf,w⟩ := ordinaryExtension hr hg.1 b hb (atArity g 1)
  rw [← (underlying_iff i a).mp ha] at h
  have k := comparePost h f
  rw [Category.assoc,Category.assoc] at k
  exact ⟨f,hf,⟨k.some ≪≫ w.some⟩⟩

lemma triangleRep {X Y Z : SSet.{v}} (t : Tri.{v}) {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : Represents (Categories.δ 2 t) f) (b : Represents (Categories.δ 0 t) g) :
    ∃ q : X ⟶ Z, Represents (Categories.δ 1 t) q ∧ NaturallyEquivalent q (f ≫ g) := by
  have ⟨l,_,_⟩ := a
  have ⟨_,r,_⟩ := b
  exact ⟨_,⟨l,r,rfl⟩,displayedComposition t a b ⟨l,r,rfl⟩⟩

lemma mixedRep {T : SSet.{u+2}} (g : T ⟶ strong B G)
    (α : J _⦋1⦌) (τ : T _⦋1⦌) (n m : ℕ)
    (s : J.δ 1 α = obj n) (t : J.δ 0 α = obj m)
    (p : value G.val n ⟶ value G.val m) (hp : Represents (G.val.app _ α) p) :
    ∃ q : value B.val n ⟶ value G.val m,
      Represents ((family g).app _ (α,unitEdge,τ)) q ∧
      NaturallyEquivalent q (atArity (F := B) (G := G) (g.app _ (T.δ 1 τ)) n ≫ p) := by
  let v : Vertex (strong B G) := g.app _ (T.δ 1 τ)
  obtain ⟨l,_,d,_,a,b,_⟩ := prismTriangles v α
  rw [s] at a
  obtain ⟨u,hu,w⟩ := triangleRep l (f := atArity v n) (g := p)
    (by rw [a]; exact vertRep v n) (by rw [b]; exact hp)
  rw [d] at hu
  obtain ⟨z,x,y,j⟩ := mixedTriangle g α τ
  rw [t] at j
  obtain ⟨q,hq,e⟩ := triangleRep z (f := u) (g := 𝟙 (value G.val m))
    (by rw [x]; exact hu) (by rw [j]; exact degenerateDisplays _)
  rw [Category.comp_id] at e
  rw [y] at hq
  exact ⟨q,hq,⟨e.some ≪≫ w.some⟩⟩

lemma commonStart {T : SSet.{u+2}} (i : Vertex (strong B F)) (g : T ⟶ strong B G)
    (α : J _⦋1⦌) (τ : T _⦋1⦌) :
    Categories.δ 1 ((prism i).app _ (J.σ 0 (J.δ 1 α),unitEdge)) =
    Categories.δ 1 ((family g).app _ (α,unitEdge,τ)) := by
  have start (d : Tri.{u+1}) : Categories.δ 1 (Categories.δ 2 d) =
      Categories.δ 1 (Categories.δ 1 d) :=
    δ_comp_δ_apply (S := Categories.{u+1}) (n := 0) (i := (1 : Fin 2)) (j := 1) le_rfl d
  obtain ⟨l,r,dl,dr,x,_,y,_⟩ := prismTriangles i α
  obtain ⟨_,r',_,dr',_,_,y',_⟩ :=
    prismTriangles (F := B) (G := G) (g.app _ (T.δ 1 τ)) α
  obtain ⟨z,a,b,_⟩ := mixedTriangle g α τ
  rw [← x,start,dl,← dr,← start r,y,← y',start,dr',← a,start,b]

lemma arity_exists (x : Vertex J.{u}) : ∃ n, x = obj n := by
  obtain ⟨⟨n⟩,e⟩ := nerveEquiv.symm.surjective x
  exact ⟨n,e.symm⟩

lemma operation (G : SM.{u}) (α : J _⦋1⦌) (n m : ℕ)
    (s : J.δ 1 α = obj n) (t : J.δ 0 α = obj m) :
    ∃ p : value G.val n ⟶ value G.val m, Represents (G.val.app _ α) p := by
  have a : Categories.δ 1 (G.val.app _ α) = G.val.app _ (obj n) :=
    (δ_naturality_apply G.val 1 α).symm.trans (congrArg (G.val.app _) s)
  have b : Categories.δ 0 (G.val.app _ α) = G.val.app _ (obj m) :=
    (δ_naturality_apply G.val 0 α).symm.trans (congrArg (G.val.app _) t)
  exact ⟨_,congrArg Mot.underlying a,congrArg Mot.underlying b,rfl⟩

/-- The row-crossing arrows supplied by extending a single unary functor,
then applying one operation in the target. -/
def Basic (F G : SM.{u}) (e : base F ⟶ C) : DiagramHorns.Marking.{u} :=
  fun α z => ∃ (n m : ℕ), J.δ 1 α = obj n ∧ J.δ 0 α = obj m ∧
    ∃ (p : value G.val n ⟶ value G.val m) (f : C ⟶ base G)
      (r : power (base G) n ⟶ value G.val n),
      Represents (G.val.app _ α) p ∧ CompactGeneration.PreservesFiltered f ∧
      NaturallyEquivalent (segalMap G.val n ≫ r) (𝟙 _) ∧
      NaturallyEquivalent (r ≫ segalMap G.val n) (𝟙 _) ∧
      Represents z (segalMap F.val n ≫ powMap (e ≫ f) n ≫ r ≫ p)

theorem basicTriangle (hr : FilteredRestriction C) (hg : Target G)
    (e : base F ⟶ C) (i : Vertex (strong B F)) (a : base B ⟶ base F)
    (b : base B ⟶ (compacts C : SSet))
    (hi : CompactInclusion.Realizes (F := F) (B := B) e i a b)
    {T : SSet.{u+2}} (g : T ⟶ strong B G) (α : J _⦋1⦌) (τ : T _⦋1⦌) :
    ∃ d : D _⦋2⦌,
      D.δ 2 d = (prism i).app _ (J.σ 0 (J.δ 1 α), unitEdge) ∧
      D.δ 1 d = (family g).app _ (α, unitEdge, τ) ∧ Basic F G e α (D.δ 0 d) := by
  obtain ⟨n,s⟩ := arity_exists (J.δ 1 α)
  obtain ⟨m,t⟩ := arity_exists (J.δ 0 α)
  obtain ⟨p,hp⟩ := operation G α n m s t
  let v : Vertex (strong B G) := g.app _ (T.δ 1 τ)
  obtain ⟨f,hf,w⟩ := extendComponent hr hg e i a b hi v
  obtain ⟨r,l,k⟩ := G.property n
  obtain ⟨q,hq,u⟩ := mixedRep g α τ n m s t p hp
  have c := comparePost (verticalComparison i v e f w n r k) p
  simp only [Category.assoc] at c
  obtain ⟨d,d₂,d₁,d₀⟩ := makeTriangle (atArity i n) q
    (segalMap F.val n ≫ powMap (e ≫ f) n ≫ r ≫ p) _ _ (commonStart i g α τ)
    (by rw [s]; exact vertRep i n) hq ⟨u.some ≪≫ c.some⟩
  exact ⟨d,d₂,d₁,n,m,s,t,p,f,r,hp,hf,l,k,d₀⟩


/-- Use only crossing arrows required by detection or the two-horn lifts. -/
def marked (F G : SM.{u}) (e : base F ⟶ C) : DiagramHorns.Marking.{u} :=
  fun α z => Basic F G e α z ∨
    ∃ v : Vertex (strong F G), filtered F G v ∧ (prism v).app _ (α,unitEdge) = z

lemma detect (e : base F ⟶ C)
    (h : ∀ v : Vertex (strong F G),
      Basic F G e (J.σ 0 (obj 1)) (vertical v 1) →
        CompactGeneration.PreservesFiltered (atArity v 1))
    (v : Vertex (strong F G)) :
    filtered F G v ↔ ∀ α, marked F G e α ((prism v).app _ (α,unitEdge)) := by
  refine ⟨fun hv _ => Or.inr ⟨v,hv,rfl⟩,fun hv => ?_⟩
  rcases hv (J.σ 0 (obj 1)) with hv | ⟨w,⟨f,hf,p⟩,hw⟩
  · exact ⟨_,(underlying_iff v _).mpr rfl,h v hv⟩
  · refine ⟨f,?_,p⟩
    have a : Represents (vertical w 1) f := by
      rw [vertical_eval]
      exact hf
    change vertical w 1 = vertical v 1 at hw
    rw [hw,vertical_eval] at a
    exact a

end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open DiagramHorns (J D prism family unitEdge Compatible Marking)
open CategoryHorn (Ix Outer side Path)
variable {B F G : SM.{u}} {C : SSet.{u+1}} {k : ℕ}

/-- An operation in one row or a single marked crossing. -/
def Step (F G : SM.{u}) (R : Marking.{u}) (a b : Fin 3)
    (x y : Vertex J.{u}) {X Y : SSet.{u+1}} (f : X ⟶ Y) : Prop :=
  ∃ α : J _⦋1⦌, J.δ 1 α = x ∧ J.δ 0 α = y ∧
  ((a = 1 ∧ b = 1 ∧ Represents (F.val.app _ α) f) ∨
   (a = 2 ∧ b = 2 ∧ Represents (G.val.app _ α) f) ∨
   (a = 1 ∧ b = 2 ∧ ∃ z, R α z ∧ Represents z f))

inductive Run (F G : SM.{u}) (R : Marking.{u}) :
    Fin 3 → Fin 3 → Vertex J.{u} → Vertex J.{u} → {X Y : SSet.{u+1}} → (X ⟶ Y) → Prop
  | single {a b x y X Y} {f : X ⟶ Y} (h : Step F G R a b x y f) : Run F G R a b x y f
  | cons {a b c x y z X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}
      (h : Step F G R a b x y f) (t : Run F G R b c y z g) : Run F G R a c x z (f ≫ g)

def lab (s : Δ[k+3] ⟶ J.{u}) (a : Ix k) : Vertex J :=
  s.app _ (stdSimplex.const _ a _)

def line {a b : Ix k} (p : a < b) : (Λ[k+3,0] : SSet.{v}) _⦋1⦌ :=
  ⟨stdSimplex.edge _ a b p.le,by rw [horn_obj_eq_univ _ 1 (by omega)]; trivial⟩

lemma rowEdge (r : Δ[k+3] ⟶ (Δ[2] : SSet.{v})) {a b : Ix k} (p : a < b)
    (i : Fin 2) : r.app _ (line.{v} p).val i =
      SSet.yonedaEquiv r ((line.{v} p).val i) := by
  conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv r]
  rfl

lemma endsLab (s : Δ[k+3] ⟶ J.{u}) {a b : Ix k} (p : a < b) :
    J.δ 1 (s.app _ (line p).val) = lab s a ∧ J.δ 0 (s.app _ (line p).val) = lab s b := by
  constructor
  · refine (δ_naturality_apply s 1 _).symm.trans (congrArg (s.app _) ?_)
    ext i
    fin_cases i
    rfl
  · refine (δ_naturality_apply s 0 _).symm.trans (congrArg (s.app _) ?_)
    ext i
    fin_cases i
    rfl

variable {s : Δ[k+3] ⟶ J.{u}} {r : Δ[k+3] ⟶ (Δ[2] : SSet.{u+2})}
  {H : Outer.{u+1} k} {i : Vertex (strong B F)} {R : Marking.{u}}

lemma stepOfSide (h : Compatible i G R (Λ[k+3,0].ι ≫ s) (Λ[k+3,0].ι ≫ r) H)
    (one : SSet.yonedaEquiv r 1 = 1) {a b : Ix k} (p : a < b) (ha : 1 ≤ a)
    {X Y : SSet.{u+1}} {f : X ⟶ Y} (w : Represents (side H p) f) :
    Step F G R (SSet.yonedaEquiv r a) (SSet.yonedaEquiv r b) (lab s a) (lab s b) f := by
  let α := s.app _ (line p).val
  refine ⟨α,(endsLab s p).1,(endsLab s p).2,?_⟩
  have le : 1 ≤ SSet.yonedaEquiv r a := le_trans one.ge (stdSimplex.monotone_apply _ ha)
  have ab : SSet.yonedaEquiv r a ≤ SSet.yonedaEquiv r b := stdSimplex.monotone_apply (SSet.yonedaEquiv r) p.le
  have dich : ∀ z : Fin 3, 1 ≤ z → z = 1 ∨ z = 2 := by decide
  change Represents (H.app _ (line p)) f at w
  rcases dich _ (le.trans ab) with l|l
  · have m : SSet.yonedaEquiv r a = 1 := le_antisymm (ab.trans l.le) le
    refine Or.inl ⟨m,l,?_⟩
    have d := h.1 _ (line p) ((atVertex 1 1).app (op ⦋1⦌) PUnit.unit) (by
      change r.app _ (line p).val = _
      apply stdSimplex.ext; intro j
      rw [rowEdge]
      fin_cases j
      · exact m
      · exact l)
    have e : H.app _ (line p) = F.val.app _ α := d.trans
      (congrArg (fun t : J ⊗ 𝟙_ SSet ⟶ D => t.app (op ⦋1⦌) (α,PUnit.unit)) (prismEnds i).2)
    rwa [e] at w
  rcases dich _ le with m|m
  · refine Or.inr (Or.inr ⟨m,l,_,h.2.2 (line p) ?_,w⟩)
    change r.app _ (line p).val = _
    apply stdSimplex.ext; intro j
    rw [rowEdge]
    fin_cases j
    · exact m
    · exact l
  · refine Or.inr (Or.inl ⟨m,l,?_⟩)
    have d := h.2.1 _ (line p) (by
      change r.app _ (line p).val = _
      apply stdSimplex.ext; intro j
      rw [rowEdge]
      fin_cases j
      · exact m
      · exact l)
    rw [d] at w
    exact w

lemma runOfPath (h : Compatible i G R (Λ[k+3,0].ι ≫ s) (Λ[k+3,0].ι ≫ r) H)
    (one : SSet.yonedaEquiv r 1 = 1) {a b : Ix k} (ha : 1 ≤ a)
    {X Y : SSet.{u+1}} {f : X ⟶ Y} (w : Path H a b f) :
    Run F G R (SSet.yonedaEquiv r a) (SSet.yonedaEquiv r b) (lab s a) (lab s b) f := by
  induction w with
  | single p w => exact .single (stepOfSide h one p ha w)
  | cons p w _ ih => exact .cons (stepOfSide h one p ha w) (ih (ha.trans p.le))

lemma finalValue (h : Compatible i G R (Λ[k+3,0].ι ≫ s) (Λ[k+3,0].ι ≫ r) H)
    (last : SSet.yonedaEquiv r (Fin.last (k+3)) = 2)
    (m : ℕ) (hm : lab s (Fin.last (k+3)) = obj m) :
    ((side H (show (0 : Ix k) < Fin.last (k+3) from Fin.last_pos)).ob 1).val =
      value G.val m := by
  let z := line.{u+2} (k := k) (show (0 : Ix k) < Fin.last (k+3) from Fin.last_pos)
  have b := h.2.1 _ ((Λ[k+3,0] : SSet).δ 0 z) (by
    change r.app _ (Δ[k+3].δ 0 z.val) = _
    rw [δ_naturality_apply]
    apply stdSimplex.ext
    intro j
    fin_cases j
    rw [stdSimplex.δ_apply,rowEdge]
    exact last)
  have e : Categories.δ 0 (H.app _ z) = G.val.app _ (obj m) := by
    rw [← δ_naturality_apply,b]
    change G.val.app _ (s.app _ (Δ[k+3].δ 0 z.val)) = _
    rw [δ_naturality_apply]
    exact congrArg (G.val.app _) ((endsLab s Fin.last_pos).2.trans hm)
  exact congrArg Mot.underlying e

lemma firstValue (h : Compatible i G R (Λ[k+3,0].ι ≫ s) (Λ[k+3,0].ι ≫ r) H)
    (zero : SSet.yonedaEquiv r 0 = 0) (one : SSet.yonedaEquiv r 1 = 1)
    (deg : ∃ x : Vertex J, s.app _ (line (k := k) Fin.zero_lt_one).val = J.σ 0 x)
    (n : ℕ) (hn : lab s 1 = obj n) :
    Represents (side H (show (0 : Ix k) < 1 from Fin.zero_lt_one)) (atArity i n) := by
  obtain ⟨x,hx⟩ := deg
  have a := (endsLab s (show (0 : Ix k) < 1 from Fin.zero_lt_one)).2.trans hn
  rw [hx] at a
  have e : x = obj n := (δ_comp_σ_self_apply 0 x).symm.trans a
  rw [e] at hx
  have d := h.1 _ (line (k := k) Fin.zero_lt_one) unitEdge (by
    change r.app _ (line (k := k) Fin.zero_lt_one).val = _
    apply stdSimplex.ext; intro j
    rw [rowEdge]
    fin_cases j
    · exact zero
    · exact one)
  change Represents (H.app _ (line (k := k) Fin.zero_lt_one)) _
  rw [d]
  change Represents ((prism i).app _ (s.app _ (line (k := k) Fin.zero_lt_one).val,unitEdge)) _
  rw [hx]
  exact vertRep i n

open SeveralVariables (powMap)
def StableRuns (F G : SM.{u}) (e : base F ⟶ C) : Prop :=
  ∀ (n m : ℕ) (r : power C n ⟶ value F.val n),
    NaturallyEquivalent ((segalMap F.val n ≫ powMap e n) ≫ r) (𝟙 _) →
    NaturallyEquivalent (r ≫ segalMap F.val n ≫ powMap e n) (𝟙 _) →
    ∀ f : value F.val n ⟶ value G.val m,
      Run F G (marked F G e) 1 2 (obj n) (obj m) f →
      SeveralVariables.P r (segalMap G.val m) f

lemma localOfTests (localLift : SeveralVariables.Expected.localLift.{u})
    [C.Quasicategory] (hr : FilteredRestriction C) (hg : Target G)
    (e : base F ⟶ C) (he : CategoricalEquivalence e)
    (i : Vertex (strong B F)) (a : base B ⟶ base F)
    (b : base B ⟶ (compacts C : SSet))
    (hi : CompactInclusion.Realizes (F := F) (B := B) e i a b)
    (unary : ∀ v : Vertex (strong F G),
      Basic F G e (J.σ 0 (obj 1)) (vertical v 1) →
        CompactGeneration.PreservesFiltered (atArity v 1))
    (stable : StableRuns F G e) :
    DiagramHorns.Local i G (filtered F G) (marked F G e) := by
  refine ⟨detect e unary,?_,?_⟩
  · intro n g α τ
    obtain ⟨d,l,r,w⟩ := basicTriangle hr hg e i a b hi g α τ
    exact ⟨d,l,r,Or.inl w⟩
  intro k hk
  obtain ⟨l,rfl⟩ : ∃ l, k = l+3 := ⟨k-3,by omega⟩
  intro s r zero one last deg H h
  change SSet.yonedaEquiv r 1 = 1 at one
  have d : ∃ x : Vertex J, s.app _ (line (k := l) Fin.zero_lt_one).val = J.σ 0 x := by
    obtain ⟨x,hx⟩ := deg
    refine ⟨x,Eq.trans (congrArg (s.app _) ?_) hx⟩
    apply stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  obtain ⟨n,hn⟩ := arity_exists (lab s 1)
  obtain ⟨m,hm⟩ := arity_exists (lab s (Fin.last (l+3)))
  obtain ⟨q,u,w⟩ := catComp (F.property n) (powEquiv he n)
  have := quasi G m
  have test : ∀ f : value F.val n ⟶ value G.val m,
      Path H 1 (Fin.last (l+3)) f → SeveralVariables.P q (segalMap G.val m) f := by
    intro f p
    have t := runOfPath h one le_rfl p
    rw [one,last,hn,hm] at t
    exact stable n m q u w f t
  obtain ⟨t,ht⟩ := CategoryHorn.higher (atArity i n) _ H (firstValue h zero one d n hn)
    (finalValue h last m hm) (fun {_ _} => componentLift localLift hr e he i a b hi hg n m q u w) test
  exact ⟨t,ht.symm⟩

end GeoVolumeTwo.MotStrongSegal
namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open DiagramHorns (J)
open SeveralVariables (powMap coord)
variable {F G : SM.{u}} {C : SSet.{u+1}}

lemma uniqueRep {X Y : SSet.{v}} {p q : X ⟶ Y} {z : Categories _⦋1⦌}
    (a : Represents z p) (b : Represents z q) : p = q :=
  eq_of_heq (CategoryHorn.LeftHorn.repUnique a b).2.2

lemma identityOp (G : SM.{u}) :
    Represents (G.val.app _ (J.σ 0 (obj 1))) (𝟙 (base G)) := by
  rw [σ_naturality_apply]
  exact degenerateDisplays _

lemma proj_one (F : SM.{u}) : Mot.projection F.val 1 0 = 𝟙 (base F) := by
  let x : PointedArity.{u+2} := ⟨1⟩
  have h : inert 1 (0 : Fin 1) = 𝟙 x := by
    funext j
    fin_cases j
    rfl
  let e := nerve.edgeMk (inert.{u+2} 1 0)
  have p : Represents (F.val.app _ e.edge) (Mot.projection F.val 1 0) :=
    ⟨congrArg Mot.underlying (e.map F.val).src_eq,
      congrArg Mot.underlying (e.map F.val).tgt_eq,rfl⟩
  unfold e at p
  rw [h,nerve.edgeMk_id] at p
  exact uniqueRep p (identityOp F)

lemma basicUnary (e : base F ⟶ C) (v : Vertex (strong F G))
    (h : Basic F G e (J.σ 0 (obj 1)) (vertical v 1)) :
    ∃ f : C ⟶ base G, CompactGeneration.PreservesFiltered f ∧
      NaturallyEquivalent (atArity v 1) (e ≫ f) := by
  obtain ⟨n,m,s,t,p,f,r,hp,hf,_,k,w⟩ := h
  have arity {j : ℕ} (a : obj.{u} 1 = obj j) : 1 = j :=
    congrArg PointedArity.size (nerveEquiv.symm.injective a)
  have hn := arity ((δ_comp_σ_succ_apply 0 (obj.{u} 1)).symm.trans s)
  have hm := arity ((δ_comp_σ_self_apply 0 (obj.{u} 1)).symm.trans t)
  subst n m
  have ep := uniqueRep hp (identityOp G)
  subst p
  rw [Category.comp_id] at w
  refine ⟨f,hf,?_⟩
  rw [uniqueRep (vertRep v 1) w]
  have d := comparePost k (coord (base G) (0 : Fin 1))
  rw [Category.assoc,Category.id_comp] at d
  change NaturallyEquivalent (r ≫ Mot.projection G.val 1 0) _ at d
  rw [proj_one,Category.comp_id] at d
  have a := comparePre (segalMap F.val 1 ≫ powMap (e ≫ f) 1) d
  rw [Category.assoc] at a
  change NaturallyEquivalent _ (Mot.projection F.val 1 0 ≫ e ≫ f) at a
  rwa [proj_one,Category.id_comp] at a

end GeoVolumeTwo.MotStrongSegal
namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotYonedaFree MotYonedaFree.Transport
-- Adapted from the parent handoff for transport of the slice tests.
namespace SliceTransport
open MotMappingCore Pointwise Comparison MotMappingPointwise MotMappingExistence
open Mot.MappingUniversal MotKan MonoidalClosed

variable {A B C D J : SSet.{v}}

lemma postNat (J : SSet.{v}) {f g : A ⟶ B} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent ((ihom J).map f) ((ihom J).map g) := by
  let F := Family.turn (preFamily J A B)
  have atName (p : A ⟶ B) : F.app _ (Named p) = Named ((ihom J).map p) := by
    rw [show F = _ from rfl,Family.turnAt,Contraction.evaluatePre]
  unfold NaturallyEquivalent
  rw [← atName,← atName g]
  exact transportIso F h

lemma postCat (J : SSet.{v}) {f : A ⟶ B} (h : CategoricalEquivalence f) :
    CategoricalEquivalence ((ihom J).map f) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨(ihom J).map g,?_,?_⟩
  · simpa only [(ihom J).map_comp,(ihom J).map_id] using postNat J l
  · simpa only [(ihom J).map_comp,(ihom J).map_id] using postNat J r

lemma cancelFirst [A.KanComplex] [B.KanComplex] [C.KanComplex] {a : A ⟶ B} {b : B ⟶ C}
    (ha : Mot.WeakEquivalence a) (h : Mot.WeakEquivalence (a ≫ b)) :
    Mot.WeakEquivalence b := by
  obtain ⟨g,k,l⟩ := MotMappingCopowers.inverse a ha
  have hg := MotMappingCopowers.isoOfInverse g a (.symm _ _ (.rel _ _ k)) (.symm _ _ (.rel _ _ l))
  have w := ((weakIso _).mp hg).comp ((weakIso _).mp h)
  have s := MotMappingCopowers.moveIso (MotMappingCopowers.post (.rel _ _ k) b)
  rw [Category.id_comp,Category.assoc] at s
  exact (weakIso _).mpr (s.mpr w)

def Test (f : J ⟶ C) (c : Vertex (cocones f)) (x : Vertex C) : Prop :=
  ∃ (a : mappingSpace (apex f c) x ⟶ mappingSpace (Named f) ((diagonal J C).app _ x))
    (t : mappingSpace (apex f c) x ⟶ Mapping Δ[2] (Mapping J C)),
    Mot.WeakEquivalence a ∧ t ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
    t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
    t ≫ edgeRestriction _ 1 = a ≫ forgetEndpoints _ _

lemma testComparison [C.Quasicategory] {f : J ⟶ C} {c : Vertex (cocones f)} {x : Vertex C}
    (a : mappingSpace (apex f c) x ⟶ mappingSpace (Named f) ((diagonal J C).app _ x))
    (t : mappingSpace (apex f c) x ⟶ Mapping Δ[2] (Mapping J C))
    (l : t ≫ edgeRestriction _ 2 = SSet.const c.val.2)
    (r : t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C))
    (d : t ≫ edgeRestriction _ 1 = a ≫ forgetEndpoints _ _) :
    Test f c x ↔ Mot.WeakEquivalence a := by
  have := mappingKan (apex f c) x
  refine ⟨?_,fun ha => ⟨a,t,ha,l,r,d⟩⟩
  rintro ⟨b,s,hb,k,p,q⟩
  exact comparisonWeak hb s t q d (k.trans l.symm) (p.trans r.symm)


private lemma weakSquare [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    {p : A ⟶ B} {q : C ⟶ D} {a : A ⟶ C} {b : B ⟶ D}
    (hp : Mot.WeakEquivalence p) (hq : Mot.WeakEquivalence q)
    (h : Mot.WeakEquivalence (a ≫ q) ↔ Mot.WeakEquivalence (p ≫ b)) :
    Mot.WeakEquivalence a ↔ Mot.WeakEquivalence b := by
  refine ⟨fun ha => cancelFirst hp (h.mp ?_),fun hb => cancelWeak hq (h.mpr ?_)⟩
  · exact (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp hq))
  · exact (weakIso _).mpr (((weakIso _).mp hp).comp ((weakIso _).mp hb))

lemma changeTarget [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : CategoricalEquivalence p) (f : J ⟶ C) (c : Vertex (cocones f))
    (d : Vertex (cocones (f ≫ p))) (hd : Diagram.imageCocone p f c d) (x : Vertex C) :
    Test f c x ↔ Test (f ≫ p) d (p.app _ x) := by
  obtain ⟨a,t,l,r,k⟩ := compositeCocone f c x
  obtain ⟨b,s,m,n,o⟩ := compositeCocone (f ≫ p) d (p.app _ x)
  rw [testComparison a t l r k,testComparison b s m n o]
  let P := (ihom J).map p
  have e : apex (f ≫ p) d = p.app _ (apex f c) := hd.1
  have z : (diagonal J D).app _ (p.app _ x) = P.app _ ((diagonal J C).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat J p) _) x
  rw [hd.2] at m
  revert b s m n o
  rw [e,← namedPost f p,z]
  intro b s m n o
  have := mappingKan (apex f c) x
  have := mappingKan (p.app _ (apex f c)) (p.app _ x)
  have := mappingKan (Named f) ((diagonal J C).app _ x)
  have := mappingKan (P.app _ (Named f)) (P.app _ ((diagonal J C).app _ x))
  let v := onMaps p (apex f c) x
  let u := onMaps P (Named f) ((diagonal J C).app _ x)
  apply weakSquare (faithful hp (apex f c) x) (faithful (postCat J hp) (Named f) ((diagonal J C).app _ x))
  let T := t ≫ (ihom Δ[2]).map P
  let S := v ≫ s
  have h₁ : T ≫ edgeRestriction _ 1 = (a ≫ u) ≫ forgetEndpoints _ _ := by
    rw [show T = _ from rfl,postFace,k,Category.assoc,Category.assoc]
    rfl
  have h₂ : S ≫ edgeRestriction _ 1 = (v ≫ b) ≫ forgetEndpoints _ _ := by
    rw [show S = _ from rfl,Category.assoc,o,Category.assoc]
  have left : T ≫ edgeRestriction _ 2 = S ≫ edgeRestriction _ 2 := by
    unfold T S
    rw [postFace,l,const_comp,Category.assoc,m,comp_const]
  have right : T ≫ edgeRestriction _ 0 = S ≫ edgeRestriction _ 0 := by
    unfold T S
    rw [postFace,r,Category.assoc,Category.assoc v,n,← Category.assoc v]
    unfold v
    rw [onMaps_eq,Category.assoc,act,act,act,act,← Functor.map_comp,← Functor.map_comp,
      diagNat]
  exact ⟨fun w => comparisonWeak w T S h₁ h₂ left right,
    fun w => comparisonWeak w S T h₂ h₁ left.symm right.symm⟩



lemma reflects [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : CategoricalEquivalence p) {f : J ⟶ C} {c : Vertex (cocones f)}
    {d : Vertex (cocones (f ≫ p))} (hd : Diagram.imageCocone p f c d) (h : IsColimit _ d) :
    IsColimit f c := by
  apply (isColimit_iff _ _).mpr
  exact fun x => (changeTarget hp f c d hd x).mpr ((isColimit_iff _ _).mp h _)

lemma surjectiveChange [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : CategoricalEquivalence p) (hs : Function.Surjective (p.app (op ⦋0⦌)))
    {f : J ⟶ C} {c : Vertex (cocones f)} {d : Vertex (cocones (f ≫ p))}
    (hd : Diagram.imageCocone p f c d) : IsColimit _ d ↔ IsColimit f c := by
  refine ⟨reflects hp hd, fun h => (isColimit_iff _ _).mpr ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact (changeTarget hp f c d hd x).mp ((isColimit_iff _ _).mp h x)

open MotMappingPointwise.Border MappingUniversal.Square

abbrev IsEquivArrow (x : Vertex (Arr D)) :=
  Good (SSet.yonedaEquiv (unname x))

abbrev equivalences (D : SSet.{v}) := fullPart (Arr D) IsEquivArrow

lemma constantGood [D.Quasicategory] (x : Vertex (Arr D)) (h : IsEquivArrow x) (T : SSet.{v}) :
    Good ((Pointwise.flip T D 1).symm (SSet.const x)) := by
  have k := readGood (SSet.const (X := 𝟙_ SSet) x) h T
  rwa [comp_const] at k

/-- Relative lifting on the endpoint fibers. Fill the half of the square
with both short sides prescribed, then use invertibility on the other half. -/
lemma endpointLocal [D.Quasicategory] (i : Fin 2) (x y : Vertex (Arr D))
    (hx : IsEquivArrow x) (hy : IsEquivArrow y) : Local (evalAt D 1 i) x y := by
  intro T U a b s t l r w
  fin_cases i
  · obtain ⟨upper,h₂,h₀,k⟩ := liftSpine U.ι b (SSet.const y) (tri a 1)
      (by rw [const_comp]; exact r) ((left a).trans w) (by rw [top,t,comp_const])
    obtain ⟨lower,g₂,g₁,m⟩ := liftLeft U.ι (SSet.const x) (upper ≫ edgeRestriction D 1)
      (tri a 0) (by rw [(faceEnds upper).1,h₂,const_comp]; exact l.symm)
      (constantGood x hx T) (by rw [bottom,s,comp_const]) (by rw [← Category.assoc,k,seam])
    obtain ⟨z,p,q⟩ := Square.glue lower upper g₁
    refine ⟨z,by rw [← bottom,p,g₂],by rw [← top,q,h₀],?_,?_⟩
    · apply Square.ext <;> rw [triPre]
      · rw [p,m]
      · rw [q,k]
    · exact (left z).symm.trans (by rw [q,h₂])
  · obtain ⟨lower,h₂,h₀,k⟩ := liftSpine U.ι (SSet.const x) b (tri a 0)
      (by rw [const_comp]; exact l.symm) (by rw [bottom,s,comp_const]) ((right a).trans w)
    obtain ⟨upper,g₀,g₁,m⟩ := liftRight U.ι (SSet.const y) (lower ≫ edgeRestriction D 1)
      (tri a 1) (by rw [(faceEnds lower).2.1,h₀,const_comp]; exact r.symm)
      (constantGood y hy T) (by rw [top,t,comp_const]) (by rw [← Category.assoc,k,seam])
    obtain ⟨z,p,q⟩ := Square.glue lower upper g₁.symm
    refine ⟨z,by rw [← bottom,p,h₂],by rw [← top,q,g₀],?_,?_⟩
    · apply Square.ext <;> rw [triPre]
      · rw [p,k]
      · rw [q,m]
    · exact (right z).symm.trans (by rw [p,h₀])

lemma innerEnd [D.Quasicategory] (i : Fin 2) : InnerFibration (evalAt D 1 i) := by
  have := endsInner D
  constructor
  rintro _ _ _ ⟨j,l,r⟩
  refine ⟨fun {a b} w => ?_⟩
  have : HasLiftingProperty Λ[_,j].ι (ends (src D) (tgt D)) :=
    mem_innerFibrations _ _ ⟨j,l,r⟩
  fin_cases i
  · obtain ⟨d,h⟩ := Quasicategory.hornFilling l r (a ≫ tgt D)
    have q : CommSq a Λ[_,j].ι (ends (src D) (tgt D)) (lift b d) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _ w.w h⟩
    exact ⟨⟨q.lift,q.fac_left,congrArg (· ≫ fst D D) q.fac_right⟩⟩
  · obtain ⟨d,h⟩ := Quasicategory.hornFilling l r (a ≫ src D)
    have q : CommSq a Λ[_,j].ι (ends (src D) (tgt D)) (lift d b) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _ h w.w⟩
    exact ⟨⟨q.lift,q.fac_left,congrArg (· ≫ snd D D) q.fac_right⟩⟩



abbrev evEnd (D : SSet.{v}) (i : Fin 2) : (equivalences D : SSet) ⟶ D :=
  (equivalences D).ι ≫ evalAt D 1 i

lemma diagonalGood (x : Vertex D) : IsEquivArrow (frozen Δ[1] x) := by
  unfold IsEquivArrow unname
  rw [frozenEq,comp_const]
  have e : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = D.σ 0 x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  rw [e]
  exact goodConstant _ _

lemma evDiagonal (i : Fin 2) (x : Vertex D) :
    (evalAt D 1 i).app _ (frozen Δ[1] x) = x := by
  have e : diagonal Δ[1] D ≫ evalAt D 1 i = 𝟙 D := by
    rw [← end_uncurry,diagonal,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x

lemma evTrivial (D : SSet.{v}) [D.Quasicategory] (i : Fin 2) : Kan.Trivial (evEnd D i) := by
  have := innerEnd (D := D) i
  exact localTrivial _ _ (frozen Δ[1]) (evDiagonal i) diagonalGood (endpointLocal i)

lemma liftEquivalence [D.Quasicategory] {f g : C ⟶ D} (h : NaturallyEquivalent f g) :
    ∃ w : C ⟶ (equivalences D : SSet), w ≫ evEnd D 0 = f ∧ w ≫ evEnd D 1 = g := by
  obtain ⟨e,he⟩ := Pointwise.representative h.some.hom
  let w := Pointwise.flip C D 1 e.edge
  have good : Good e.edge := by
    rw [good_iff e,he]
    exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩
  have hw (x : Vertex C) : IsEquivArrow (w.app _ x) := by
    have k := eval_flip w x
    rw [show (Pointwise.flip C D 1).symm w = e.edge from Equiv.symm_apply_apply _ _] at k
    unfold IsEquivArrow unname
    rw [← k]
    exact good_map (Diagram.evaluate D x) good
  have endpoint (i : Fin 2) (a : C ⟶ D) (ha : (Mapping C D).δ i e.edge = Named a) :
      w ≫ evalAt D 1 i.rev = a := by
    have := diagZeroMono D
    apply (cancel_mono (diagonal Δ[0] D)).mp
    rw [Category.assoc,← flip_ends,show (Pointwise.flip C D 1).symm w = e.edge from
      Equiv.symm_apply_apply _ _,ha,flipNamed]
  exact ⟨intoPart w hw,endpoint 1 f e.src_eq,endpoint 0 g e.tgt_eq⟩

def Sends (F : C ⟶ D) (f : J ⟶ C) (c : Vertex (cocones f)) : Prop :=
  ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

lemma imageComp {F : A ⟶ C} {G : C ⟶ D} {f : J ⟶ A} {c : Vertex (cocones f)}
    {b : Vertex (cocones (f ≫ F))} (hb : Diagram.imageCocone F f c b)
    {d : Vertex (cocones ((f ≫ F) ≫ G))} (hd : Diagram.imageCocone G (f ≫ F) b d) :
    Diagram.imageCocone (F ≫ G) f c d := by
  refine ⟨hd.1.trans (congrArg (G.app _) hb.1),?_⟩
  rw [hd.2,hb.2,(ihom J).map_comp,(ihom Δ[1]).map_comp]
  rfl

lemma sends_iff {F : C ⟶ D} {f : J ⟶ C} {c : Vertex (cocones f)}
    {d : Vertex (cocones (f ≫ F))} (h : Diagram.imageCocone F f c d) :
    Sends F f c ↔ IsColimit _ d := by
  rw [Sends,imageCocone_iff]
  have e : d = (mapCocone f F).app _ c := Subtype.ext (Prod.ext h.1 h.2)
  rw [e]

lemma sendsPost [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
    (hp : CategoricalEquivalence p) (hs : Function.Surjective (p.app (op ⦋0⦌)))
    (F : A ⟶ C) (f : J ⟶ A) (c : Vertex (cocones f)) :
    Sends (F ≫ p) f c ↔ Sends F f c := by
  let b := (mapCocone f F).app _ c
  have hb : Diagram.imageCocone F f c b := ⟨rfl,rfl⟩
  have hd : Diagram.imageCocone p (f ≫ F) b ((mapCocone _ p).app _ b) := ⟨rfl,rfl⟩
  exact (sends_iff (imageComp hb hd)).trans ((surjectiveChange hp hs hd).trans (sends_iff hb).symm)

lemma sendsNat [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G)
    (f : J ⟶ C) (c : Vertex (cocones f)) : Sends F f c ↔ Sends G f c := by
  obtain ⟨w,rfl,rfl⟩ := liftEquivalence h
  have : (equivalences D : SSet).Quasicategory := fullQuasi _
  have k (i : Fin 2) := sendsPost (categoricalOfTrivial _ (evTrivial D i)) (ontoVertex (evTrivial D i)) w f c
  exact (k 0).trans (k 1).symm


lemma sendsEquivalence [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (h : CategoricalEquivalence F) (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    Sends F f c := by
  obtain ⟨G,l,r⟩ := h
  have hi : Sends (𝟙 C) f c := by
    refine ⟨c,⟨rfl,?_⟩,hc⟩
    rw [(ihom J).map_id,(ihom Δ[1]).map_id]
    rfl
  let b := (mapCocone f F).app _ c
  have hb : Diagram.imageCocone F f c b := ⟨rfl,rfl⟩
  have hd : Diagram.imageCocone G (f ≫ F) b ((mapCocone _ G).app _ b) := ⟨rfl,rfl⟩
  exact ⟨b,hb,reflects (p := G) ⟨F,r,l⟩ hd
    ((sends_iff (imageComp hb hd)).mp ((sendsNat l f c).mpr hi))⟩

def PreservesShape (J : SSet.{v}) (F : C ⟶ D) : Prop :=
  ∀ (f : J ⟶ C) c, IsColimit f c → Sends F f c

lemma shapeNat [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G) :
    PreservesShape J F ↔ PreservesShape J G :=
  forall_congr' fun f => forall_congr' fun c => imp_congr_right fun _ => sendsNat h f c

lemma shapePre [A.Quasicategory] [C.Quasicategory] {e : A ⟶ C}
    (he : CategoricalEquivalence e) {F : C ⟶ D} (h : PreservesShape J F) :
    PreservesShape J (e ≫ F) := by
  intro f c hc
  obtain ⟨b,hb,k⟩ := sendsEquivalence he f c hc
  obtain ⟨d,hd,q⟩ := h _ b k
  exact ⟨d,imageComp hb hd,q⟩

lemma filteredNat {C D : SSet.{u+1}} [D.Quasicategory] {F G : C ⟶ D} (h : NaturallyEquivalent F G) :
    CompactGeneration.PreservesFiltered F ↔ CompactGeneration.PreservesFiltered G :=
  forall_congr' fun J => forall_congr' fun _ => forall_congr' fun _ => shapeNat (J := J) h

lemma filteredPre {A C D : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory] {e : A ⟶ C}
    (he : CategoricalEquivalence e) {F : C ⟶ D} (h : CompactGeneration.PreservesFiltered F) :
    CompactGeneration.PreservesFiltered (e ≫ F) :=
  fun J s t => shapePre he (h J s t)

end SliceTransport

open DiagramHorns (J)
open MotExtensionStrongRestriction

lemma localOfRuns (localLift : SeveralVariables.Expected.localLift.{u})
    {B F G : SM.{u}} {C : SSet.{u+1}} [C.Quasicategory]
    (hr : FilteredRestriction C) (hg : Target G)
    (e : base F ⟶ C) (he : CategoricalEquivalence e)
    (i : Vertex (strong B F)) (a : base B ⟶ base F)
    (b : base B ⟶ (compacts C : SSet))
    (hi : CompactInclusion.Realizes (F := F) (B := B) e i a b)
    (stable : StableRuns F G e) :
    DiagramHorns.Local i G (filtered F G) (marked F G e) := by
  refine localOfTests localLift hr hg e he i a b hi ?_ stable
  intro v h
  obtain ⟨f,hf,w⟩ := basicUnary e v h
  have : (base F).Quasicategory := quasi F 1
  have : (base G).Quasicategory := quasi G 1
  exact (SliceTransport.filteredNat w).mpr (SliceTransport.filteredPre he hf)

end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
section Constant
open Limits MotMappingCore MotKan MotMappingExistence MotMappingPointwise
variable {X Y Z : SSet.{u+1}}

lemma pfComp {f : X ⟶ Y} {g : Y ⟶ Z} (h : PreservesFiltered f)
    (k : PreservesFiltered g) : PreservesFiltered (f ≫ g) := by
  intro J s t d c hc
  obtain ⟨b,hb,l⟩ := h J s t d c hc
  obtain ⟨a,ha,w⟩ := k J s t _ _ l
  exact ⟨a,imageComp hb ha,w⟩

lemma trivOfContract {A : SSet.{v}} (h : Contractible A) : Kan.Trivial (terminal.from A) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a _} _ => ?_⟩
  obtain ⟨b,hb⟩ := h n a
  exact ⟨⟨b,hb,by subsingleton⟩⟩

lemma contractMaps {A B : SSet.{v}} (h : Contractible B) : Contractible (Mapping A B) := by
  have t := trivialExponential _ (trivOfContract h) A
  intro n a
  let b := MonoidalClosed.curry (terminal.from (A ⊗ Δ[n]))
  have : HasLiftingProperty ∂Δ[n].ι ((ihom A).map (terminal.from B)) :=
    t _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq a ∂Δ[n].ι ((ihom A).map (terminal.from B)) b := by
    constructor
    apply MonoidalClosed.uncurry_injective
    subsingleton
  exact ⟨sq.lift,sq.fac_left⟩

lemma weakContract {A B : SSet.{v}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (a : Contractible A) (b : Contractible B) : Mot.WeakEquivalence f := by
  have : (⊤_ SSet.{v}).KanComplex := (HomotopicalAlgebra.isFibrant_iff _).mpr (trivialFib _ (trivOfContract fun _ _ => ⟨terminal.from _,by subsingleton⟩))
  apply cancelWeak ((weakIso _).mpr (trivialIso _ (trivOfContract b)))
  rw [terminal.comp_from]
  exact (weakIso _).mpr (trivialIso _ (trivOfContract a))

lemma initialConst [X.Quasicategory] {z : Vertex X} (hz : Pointed.Initial z) {J : SSet.{u+1}}
    (c : Vertex (cocones (SSet.const (X := J) z))) (e : apex _ c = z) :
    IsColimit _ c := by
  apply (isColimit_iff _ _).mpr
  intro y
  obtain ⟨a,t,l,r,k⟩ := compositeCocone _ c y
  refine ⟨a,t,?_,l,r,k⟩
  have := Pointwise.mappingKan (apex _ c) y
  have := Pointwise.mappingKan (Named (SSet.const (X := J) z)) ((diagonal J X).app _ y)
  apply weakContract
  · rw [e]; exact hz y
  · rw [diagonalNamed]
    let i := constantMaps J z y
    intro n b
    obtain ⟨d,hd⟩ := contractMaps (A := J) (hz y) n (b ≫ i.hom)
    exact ⟨d ≫ i.inv,by rw [← Category.assoc,hd,Category.assoc,i.hom_inv_id,Category.comp_id]⟩

lemma initialPreserves [X.Quasicategory] {z : Vertex X} (hz : Pointed.Initial z) :
    Relations.Preserves.{u+1,u} (SSet.const (X := Y) z) := by
  intro J _ f c _
  let d := (mapCocone f (SSet.const z)).app _ c
  refine ⟨d,⟨rfl,rfl⟩,?_⟩
  have h : apex (f ≫ SSet.const z) d = z := MappingUniversal.constVertex z (apex f c)
  suffices ∀ d' : Vertex (cocones (f ≫ SSet.const z)), apex _ d' = z → IsColimit _ d' from this d h
  rw [comp_const]
  exact fun d' h => initialConst hz d' h

lemma pfConstant [X.Quasicategory] (hr : FilteredRestriction X) (fin : CompactSmash.FiniteClosed X)
    (hx : Presentable.{u+1,u} X) {z : Vertex X} (hz : Pointed.Initial z)
    (hy : Presentable.{u+1,u} Y) (y : Vertex Y) :
    PreservesFiltered (SSet.const (X := X) y) := by
  let K : SSet.{u+1} := (⊥ : X.Subcomplex)
  have : IsEmpty K.N := ⟨fun x => x.simplex.property⟩
  have : Small.{u} K.N := inferInstance
  have hk : Filtered.Below Cardinal.aleph0.{u} K := by
    unfold Filtered.Below
    simp [Cardinal.aleph0_pos]
  obtain ⟨c,hc⟩ := hx.2 K this (SSet.const z)
  obtain ⟨d,hd,l⟩ := initialPreserves hz K this _ c hc
  have he : apex _ d = z := hd.1.trans (MappingUniversal.constVertex z _)
  have cp : Compact.{u+1,u} z := he ▸ fin K hk _ (fun j => j.property.elim) d l
  let v : Vertex (compacts X : SSet) := ⟨z,by
    intro g
    have eg : g = 𝟙 _ := by apply Quiver.Hom.unop_inj; ext j; change (_ : Fin 1).val = (_ : Fin 1).val; omega
    rw [eg,X.map_id]; exact cp⟩
  obtain ⟨w,hw⟩ := ontoVertex (hr Y hy) (Named (SSet.const y))
  have e : (compacts X).ι ≫ unname w.val = SSet.const y := by
    apply_fun Named
    · rw [← namedPre,namedUnname]; exact hw
    · exact Function.LeftInverse.injective (g := unname) unnameNamed
  have eq : SSet.const (X := X) z ≫ unname w.val = SSet.const y := by
    have a := congrArg (SSet.const (X := X) v ≫ ·) e
    rw [← Category.assoc,const_comp,comp_const] at a
    exact a
  rw [← eq]
  exact pfComp (fun J s _ => initialPreserves hz J s) (onPart w)
end Constant
end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
variable {X Y Z : SSet.{u+1}} {n m l : ℕ} {F G : SM.{u}}
def Static (f : X ⟶ Y) : Prop := ∃ y : Vertex Y, NaturallyEquivalent f (SSet.const y)
lemma Static.post {f : X ⟶ Y} (h : Static f) (p : Y ⟶ Z) : Static (f ≫ p) := by
  obtain ⟨y,k⟩ := h
  have e := comparePost k p
  rw [const_comp] at e
  exact ⟨_,e⟩

lemma Static.ofEqv {f g : X ⟶ Y} (h : Static g) (e : NaturallyEquivalent f g) : Static f := by
  obtain ⟨y,k⟩ := h
  exact ⟨y,⟨e.some ≪≫ k.some⟩⟩

lemma Static.cancel {f : X ⟶ Y} {p : Y ⟶ Z}
    (h : Static (f ≫ p)) (hp : CategoricalEquivalence p) : Static f := by
  obtain ⟨q,k,_⟩ := hp
  have a := comparePre f k
  rw [Category.comp_id,← Category.assoc] at a
  exact (h.post q).ofEqv ⟨a.some.symm⟩

lemma Static.ofPower {f : X ⟶ power Y n} (x : Vertex X)
    (h : ∀ i : Fin n, Static (f ≫ coord Y i)) : Static f := by
  refine ⟨f.app _ x,?_⟩
  rw [← const_comp]
  apply coordinate_congr
  intro i
  rw [Category.assoc]
  obtain ⟨y,e⟩ := h i
  have a := comparePre (SSet.const (X := X) x) e
  rw [comp_const] at a
  exact ⟨e.some ≪≫ a.some.symm⟩

structure Sparse (a : Fin n → (X ⟶ Y)) : Prop where
  single : ∀ i j, ¬ Static (a i) → ¬ Static (a j) → i = j
  good : ∀ i, ¬ Static (a i) → PreservesFiltered (a i)

lemma Sparse.move {a : Fin n → (X ⟶ Y)} {b : Fin n → (X ⟶ Z)} (h : Sparse a)
    (p : Y ⟶ Z) (hp : PreservesFiltered p) [Z.Quasicategory]
    (e : ∀ i, NaturallyEquivalent (b i) (a i ≫ p)) : Sparse b := by
  have t (i) (k : ¬ Static (b i)) : ¬ Static (a i) := fun w => k ((w.post p).ofEqv (e i))
  exact ⟨fun i j r s => h.single i j (t i r) (t j s),
    fun i k => (filteredNat (e i)).mpr (pfComp (h.good _ (t i k)) hp)⟩

lemma Sparse.congr {a b : Fin n → (X ⟶ Y)} [Y.Quasicategory] (h : Sparse a)
    (e : ∀ i, NaturallyEquivalent (b i) (a i)) : Sparse b := by
  have t (i) (k : ¬ Static (b i)) : ¬ Static (a i) := fun w => k (w.ofEqv (e i))
  exact ⟨fun i j r s => h.single i j (t i r) (t j s),
    fun i k => (filteredNat (e i)).mpr (h.good _ (t i k))⟩

abbrev Ar (n : ℕ) : PointedArity.{u+2} := ⟨n⟩
abbrev Op (n m : ℕ) := Ar.{u} n ⟶ Ar.{u} m
def act (F : SM.{u}) (α : Op.{u} n m) : value F.val n ⟶ value F.val m :=
  let e := (nerve.edgeMk α).map F.val
  eqToHom (congrArg Mot.underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg Mot.underlying e.tgt_eq)

lemma actRep (F : SM.{u}) (α : Op.{u} n m) :
    Represents (F.val.app _ (nerve.edgeMk α).edge) (act F α) :=
  ⟨congrArg Mot.underlying ((nerve.edgeMk α).map F.val).src_eq,
    congrArg Mot.underlying ((nerve.edgeMk α).map F.val).tgt_eq,rfl⟩

lemma actComp (F : SM.{u}) (α : Op.{u} n m) (β : Op.{u} m l) :
    NaturallyEquivalent (act F (α ≫ β)) (act F α ≫ act F β) := by
  let t := ComposableArrows.mk₂ α β
  apply displayedComposition (F.val.app _ t)
  · erw [← δ_naturality_apply F.val,nerve.δ₂_mk₂_eq]
    exact actRep F α
  · erw [← δ_naturality_apply F.val,nerve.δ₀_mk₂_eq]
    exact actRep F β
  · erw [← δ_naturality_apply F.val,nerve.δ₁_mk₂_eq]
    exact actRep F _

abbrev parts (F : SM.{u}) (e : base F ⟶ Y) (f : X ⟶ value F.val n) (j : Fin n) :=
  f ≫ Mot.projection F.val n j ≫ e

lemma partsComp (F : SM.{u}) (e : base F ⟶ Y) (f : X ⟶ value F.val n) (α : Op.{u} n m)
    (j : Fin m) : NaturallyEquivalent (f ≫ act F (α ≫ inert m j) ≫ e)
      (parts F e (f ≫ act F α) j) := by
  have a := whisker (actComp F α (inert m j)) f e
  rw [Category.assoc] at a
  unfold parts
  rw [Category.assoc]
  exact a

lemma staticParts (x : Vertex X) (F : SM.{u}) (e : base F ⟶ Y) (he : CategoricalEquivalence e)
    (f : X ⟶ value F.val n) (h : ∀ j, Static (parts F e f j)) : Static f := by
  apply Static.cancel (p := segalMap F.val n ≫ powMap e n) _ (catComp (F.property n) (powEquiv he n))
  apply Static.ofPower x
  intro i
  exact h i
end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
variable {X Y : SSet.{u+1}} {n m : ℕ} {F : SM.{u}}
def mask (β : Op.{u} n 1) : Op.{u} n n :=
  fun i => if β i = none then none else some i

lemma maskComp (β : Op.{u} n 1) : mask β ≫ β = β := by
  funext i
  change (if β i = none then none else some i).bind β = β i
  split <;> simp_all

def nullOp (n m : ℕ) : Op.{u} n m := fun _ => none

lemma maskInert (β : Op.{u} n 1) (j : Fin n) :
    mask β ≫ inert n j = if β j = none then nullOp n 1 else inert n j := by
  funext i
  change (if β i = none then none else some i).bind (inert n j) = _
  by_cases e : i = j
  · subst i
    split_ifs <;> rfl
  · split_ifs <;> simp [nullOp,inert,e]

lemma nullStatic (x : Vertex X) (F : SM.{u}) (f : X ⟶ value F.val n) :
    Static (f ≫ act F (nullOp n 1)) := by
  have a : Static (f ≫ act F (nullOp n 0)) :=
    staticParts x F (𝟙 _) ⟨𝟙 _,⟨Iso.refl _⟩,⟨Iso.refl _⟩⟩ _ (fun i => Fin.elim0 i)
  have w := comparePre f (actComp F (nullOp n 0) (nullOp 0 1))
  rw [← Category.assoc] at w
  exact (a.post _).ofEqv w

lemma usedInput (x : Vertex X) {e : base F ⟶ Y} (he : CategoricalEquivalence e)
    (f : X ⟶ value F.val n) (β : Op.{u} n 1)
    (h : ¬ Static (f ≫ act F β ≫ e)) :
    ∃ j : Fin n, β j ≠ none ∧ ¬ Static (parts F e f j) := by
  by_contra! a
  have q : Static (f ≫ act F (mask β)) := by
    apply staticParts x F e he
    intro j
    have w := partsComp F e f (mask β) j
    apply Static.ofEqv _ ⟨w.some.symm⟩
    rw [maskInert]
    split
    · rw [← Category.assoc]
      exact (nullStatic x F f).post _
    · rename_i hj
      exact a j hj
  have s := comparePre f (actComp F (mask β) β)
  rw [maskComp,← Category.assoc] at s
  apply h
  rw [← Category.assoc]
  exact ((q.post _).ofEqv s).post e

def splitOp (β : Op.{u} n 1) (j : Fin n) : Op.{u} n 2 :=
  fun i => if i = j then some 0 else (β i).map fun _ => 1

def foldOp : Op.{u} 2 1 := fun _ => some 0

lemma splitFold (β : Op.{u} n 1) (j : Fin n) (h : β j ≠ none) :
    splitOp β j ≫ foldOp = β := by
  funext i
  change (splitOp β j i).bind foldOp = β i
  by_cases a : i = j
  · subst i
    simp only [splitOp,ite_true]
    obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp h
    rw [hk]; fin_cases k; rfl
  · simp only [splitOp,ite_eq_right a]
    cases h : β i with
    | none => rfl
    | some k => fin_cases k; rfl

lemma splitFirst (β : Op.{u} n 1) (j : Fin n) :
    splitOp β j ≫ inert 2 0 = inert n j := by
  funext i
  change (splitOp β j i).bind (inert 2 0) = inert n j i
  by_cases a : i = j
  · subst i; simp [splitOp,inert]
  · simp only [splitOp,inert,ite_eq_right a]
    cases β i <;> rfl

lemma splitSecond (β : Op.{u} n 1) (j : Fin n) :
    (splitOp β j ≫ inert 2 1 : Op.{u} n 1) j = none := by
  change (splitOp β j j).bind (inert 2 1) = none
  simp [splitOp,inert]
end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
variable {X Y : SSet.{u+1}} {n m : ℕ} {F : SM.{u}}
lemma pairRight (f : X ⟶ Y) {g h : X ⟶ Y} (w : NaturallyEquivalent g h) :
    NaturallyEquivalent (lift f g) (lift f h) := by
  let p := lift (coord Y (0 : Fin 2)) (coord Y (1 : Fin 2))
  have a : NaturallyEquivalent (tuple ![f,g]) (tuple ![f,h]) := by
    apply tuple_congr
    intro i
    fin_cases i
    · exact ⟨Iso.refl _⟩
    · exact w
  exact comparePost a p

lemma foldPreserves [Y.Quasicategory] {e : base F ⟶ Y} {sm : Y ⊗ Y ⟶ Y}
    (ht : Tensor F sm e) (hs : Pointed.Separate sm)
    (f : X ⟶ value F.val 2)
    (a : PreservesFiltered (parts F e f 0)) (b : Static (parts F e f 1)) :
    PreservesFiltered (f ≫ act F foldOp ≫ e) := by
  obtain ⟨y,w⟩ := b
  have t := comparePre f ht.2
  apply (filteredNat t).mpr
  rw [← Category.assoc,comp_lift]
  apply (filteredNat (comparePost (pairRight _ w) sm)).mpr
  have d : PreservesFiltered (lift (𝟙 Y) (SSet.const y) ≫ sm) :=
    fun J s _ => (hs y).2 J s
  have h := pfComp a d
  rw [← Category.assoc,comp_lift,Category.comp_id,comp_const] at h
  exact h

set_option maxHeartbeats 250000 in
lemma unaryPreserves [Y.Quasicategory] (x : Vertex X) {e : base F ⟶ Y} {sm : Y ⊗ Y ⟶ Y}
    (ht : Tensor F sm e) (hs : Pointed.Separate sm)
    (f : X ⟶ value F.val n) (h : Sparse (parts F e f))
    (β : Op.{u} n 1) (k : ¬ Static (f ≫ act F β ≫ e)) :
    PreservesFiltered (f ≫ act F β ≫ e) := by
  obtain ⟨j,hj,v⟩ := usedInput x ht.1 f β k
  have w := whisker (actComp F (splitOp β j) foldOp) f e
  rw [splitFold _ _ hj,Category.assoc,← Category.assoc f (act F (splitOp β j))] at w
  apply (filteredNat w).mpr
  apply foldPreserves ht hs (f ≫ act F (splitOp β j))
  · have a := partsComp F e f (splitOp β j) 0
    rw [splitFirst] at a
    exact (filteredNat a).mp (h.good j v)
  · have a := partsComp F e f (splitOp β j) 1
    apply Static.ofEqv _ ⟨a.some.symm⟩
    by_contra b
    obtain ⟨i,l,t⟩ := usedInput x ht.1 f _ b
    rw [h.single i j t v,splitSecond] at l
    exact l rfl

lemma fiberIndex (α : Op.{u} n m) (i : Fin m) (j : Fin n)
    (h : (α ≫ inert m i : Op.{u} n 1) j ≠ none) : α j = some i := by
  change (α j).bind (inert m i) ≠ none at h
  cases e : α j with
  | none => simp [e] at h
  | some k =>
    by_cases a : k = i
    · rw [a]
    · simp [e,inert,a] at h

lemma sparseOp [Y.Quasicategory] (x : Vertex X) {e : base F ⟶ Y} {sm : Y ⊗ Y ⟶ Y}
    (ht : Tensor F sm e) (hs : Pointed.Separate sm)
    (f : X ⟶ value F.val n) (h : Sparse (parts F e f)) (α : Op.{u} n m) :
    Sparse (parts F e (f ≫ act F α)) := by
  have w (i : Fin m) (k : ¬ Static (parts F e (f ≫ act F α) i)) :
      ¬ Static (f ≫ act F (α ≫ inert m i) ≫ e) :=
    fun l => k (l.ofEqv ⟨(partsComp F e f α i).some.symm⟩)
  constructor
  · intro i j hi hj
    obtain ⟨a,p,r⟩ := usedInput x ht.1 f _ (w i hi)
    obtain ⟨b,q,s⟩ := usedInput x ht.1 f _ (w j hj)
    rw [h.single a b r s] at p
    exact Option.some.inj ((fiberIndex α i b p).symm.trans (fiberIndex α j b q))
  · intro i hi
    exact (filteredNat (partsComp F e f α i)).mp (unaryPreserves x ht hs f h _ (w i hi))
end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
variable {X Y C : SSet.{u+1}} {n m : ℕ} {F G : SM.{u}}
open DiagramHorns (J prism unitEdge)
lemma pfId (X : SSet.{u+1}) : PreservesFiltered (𝟙 X) := by
  intro J _ _ f c h
  refine ⟨c,⟨rfl,?_⟩,h⟩
  rw [(ihom J).map_id,(ihom Δ[1]).map_id]; rfl

lemma pfEquiv [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (e : CategoricalEquivalence p) :
    PreservesFiltered p := by
  simpa only [Category.comp_id] using filteredPre e (pfId Y)

lemma sparseVertical [C.Quasicategory] {e : base F ⟶ C} (he : CategoricalEquivalence e)
    (v : Vertex (strong F G)) (hv : filtered F G v)
    (u : X ⟶ value F.val n) (hu : Sparse (parts F e u)) :
    Sparse (parts G (𝟙 _) (u ≫ atArity v n)) := by
  have : (base F).Quasicategory := quasi F 1
  have : (base G).Quasicategory := quasi G 1
  obtain ⟨a,l,r⟩ := he
  obtain ⟨b,hb,h⟩ := hv
  rw [← (underlying_iff v b).mp hb] at h
  have ha : CategoricalEquivalence a := ⟨e,r,l⟩
  apply hu.move (a ≫ atArity v 1) (pfComp (pfEquiv ha) h)
  intro j
  have k := comparePre u (inert_naturality v n j)
  have w := whisker l (u ≫ Mot.projection F.val n j) (atArity v 1)
  simp only [Category.assoc,Category.id_comp] at w
  unfold parts
  simp only [Category.comp_id,Category.assoc]
  exact ⟨k.some ≪≫ w.some.symm⟩

lemma sparseBasic {e : base F ⟶ C} (f : C ⟶ base G) (hf : PreservesFiltered f)
    (r : power (base G) n ⟶ value G.val n)
    (hr : NaturallyEquivalent (r ≫ segalMap G.val n) (𝟙 _))
    (u : X ⟶ value F.val n) (hu : Sparse (parts F e u)) :
    Sparse (parts G (𝟙 _) (u ≫ segalMap F.val n ≫ powMap (e ≫ f) n ≫ r)) := by
  have : (base G).Quasicategory := quasi G 1
  apply hu.move f hf
  intro j
  have h := whisker hr (u ≫ segalMap F.val n ≫ powMap (e ≫ f) n) (coord (base G) j)
  simp only [Category.assoc,Category.id_comp] at h
  unfold parts
  simp only [Category.assoc,Category.comp_id]
  exact h

lemma sparseChange {e : base F ⟶ C} [C.Quasicategory]
    {f g : X ⟶ value F.val n} (w : NaturallyEquivalent f g)
    (h : Sparse (parts F e g)) : Sparse (parts F e f) := by
  apply h.congr
  intro j
  exact comparePost w (Mot.projection F.val n j ≫ e)

lemma diagAct (v : Vertex (strong F G)) (α : Op.{u} n m) :
    ∃ q : value F.val n ⟶ value G.val m,
      Represents ((prism v).app _ ((nerve.edgeMk α).edge,unitEdge)) q ∧
      NaturallyEquivalent q (atArity v n ≫ act G α) := by
  obtain ⟨l,_,d,_,a,b,_⟩ := prismTriangles v (nerve.edgeMk α).edge
  rw [(nerve.edgeMk α).src_eq] at a
  rw [← d]
  exact triangleRep l (by rw [a]; exact vertRep v n) (by rw [b]; exact actRep G α)

lemma arityInj {n m : ℕ} (h : obj.{u} n = obj m) : n = m :=
  congrArg PointedArity.size (nerveEquiv.symm.injective h)

lemma crossAction [C.Quasicategory] (x : Vertex X) {e : base F ⟶ C} (he : CategoricalEquivalence e)
    (hg : Target G) (α : Op.{u} n m) (z : DiagramHorns.D.{u} _⦋1⦌)
    (h : marked F G e (nerve.edgeMk α).edge z) :
    ∃ q : value F.val n ⟶ value G.val m, Represents z q ∧
      ∀ u : X ⟶ value F.val n, Sparse (parts F e u) → Sparse (parts G (𝟙 _) (u ≫ q)) := by
  have : (base G).Quasicategory := quasi G 1
  obtain ⟨sm,hs,ht⟩ := hg.2
  rcases h with ⟨l,k,a,b,p,f,r,hp,hf,_,hr,w⟩ | ⟨v,hv,rfl⟩
  · have el := arityInj ((nerve.edgeMk α).src_eq.symm.trans a)
    have ek := arityInj ((nerve.edgeMk α).tgt_eq.symm.trans b)
    subst l k
    have ep := uniqueRep hp (actRep G α)
    subst p
    refine ⟨_,w,fun u hu => ?_⟩
    have t := sparseOp x ht hs _ (sparseBasic f hf r hr u hu) α
    simp only [Category.assoc] at t
    exact t
  · obtain ⟨q,hq,w⟩ := diagAct v α
    refine ⟨q,hq,fun u hu => ?_⟩
    apply sparseChange (comparePre u w)
    rw [← Category.assoc]
    exact sparseOp x ht hs _ (sparseVertical he v hv u hu) α
end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
open DiagramHorns (J)
variable {C X Y : SSet.{u+1}} {n m : ℕ} {F G : SM.{u}} {e : base F ⟶ C}

def AtRow (F G : SM.{u}) (e : base F ⟶ C) (a : Fin 3) (s : Vertex J.{u})
    {X : SSet.{u+1}} (p : C ⟶ X) : Prop :=
  (a = 1 → ∀ n, s = obj n → ∀ q : C ⟶ value F.val n, HEq p q → Sparse (parts F e q)) ∧
  (a = 2 → ∀ n, s = obj n → ∀ q : C ⟶ value G.val n, HEq p q → Sparse (parts G (𝟙 _) q))

lemma atOne {p : C ⟶ value F.val n} :
    AtRow F G e 1 (obj n) p ↔ Sparse (parts F e p) := by
  refine ⟨fun h => h.1 rfl _ rfl _ HEq.rfl,fun h => ⟨?_,by intro h; contradiction⟩⟩
  intro _ m w q hq
  have := arityInj w
  subst m
  rwa [← eq_of_heq hq]

lemma atTwo {p : C ⟶ value G.val n} :
    AtRow F G e 2 (obj n) p ↔ Sparse (parts G (𝟙 _) p) := by
  refine ⟨fun h => h.2 rfl _ rfl _ HEq.rfl,fun h => ⟨?_,?_⟩⟩
  · intro h; contradiction
  intro _ m w q hq
  have := arityInj w
  subst m
  rwa [← eq_of_heq hq]

variable {a b : Fin 3} {s t : Vertex J.{u}}

lemma stepPreserves [C.Quasicategory] (x : Vertex C)
    {sm : C ⊗ C ⟶ C} (ht : Tensor F sm e) (hs : Pointed.Separate sm)
    (hg : Target G) {f : X ⟶ Y} (h : Step F G (marked F G e) a b s t f)
    (p : C ⟶ X) (hp : AtRow F G e a s p) :
    AtRow F G e b t (p ≫ f) := by
  obtain ⟨α,rfl,rfl,h⟩ := h
  obtain ⟨n,hn⟩ := arity_exists (J.δ 1 α)
  obtain ⟨m,hm⟩ := arity_exists (J.δ 0 α)
  rw [hn] at hp
  rw [hm]
  obtain ⟨γ,w⟩ := nerve.edgeMk_surjective (x := Ar.{u} n) (y := Ar.{u} m)
    (SSet.Edge.mk α hn hm)
  have w' : (nerve.edgeMk γ).edge = α := congrArg (fun z => z.edge) w
  rw [← w'] at h
  rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,z,hz,h⟩
  · obtain ⟨hx,hy,hf⟩ := CategoryHorn.LeftHorn.repUnique h (actRep F γ)
    subst X Y
    rw [eq_of_heq hf]
    exact atOne.mpr (sparseOp x ht hs p (atOne.mp hp) γ)
  · obtain ⟨hx,hy,hf⟩ := CategoryHorn.LeftHorn.repUnique h (actRep G γ)
    subst X Y
    rw [eq_of_heq hf]
    have : (base G).Quasicategory := quasi G 1
    obtain ⟨d,l,r⟩ := hg.2
    exact atTwo.mpr (sparseOp x r l p (atTwo.mp hp) γ)
  · obtain ⟨q,hq,k⟩ := crossAction x ht.1 hg γ z hz
    obtain ⟨hx,hy,hf⟩ := CategoryHorn.LeftHorn.repUnique h hq
    subst X Y
    rw [eq_of_heq hf]
    exact atTwo.mpr (k p (atOne.mp hp))

lemma runPreserves [C.Quasicategory] (x : Vertex C)
    {sm : C ⊗ C ⟶ C} (ht : Tensor F sm e) (hs : Pointed.Separate sm)
    (hg : Target G) {f : X ⟶ Y} (h : Run F G (marked F G e) a b s t f)
    (p : C ⟶ X) (hp : AtRow F G e a s p) :
    AtRow F G e b t (p ≫ f) := by
  induction h with
  | single h => exact stepPreserves x ht hs hg h p hp
  | cons h _ ih =>
    rw [← Category.assoc]
    exact ih _ (stepPreserves x ht hs hg h p hp)
end GeoVolumeTwo.MotStrongSegal

namespace GeoVolumeTwo.MotStrongSegal
open Mot Mot.StrongSegal MotExtensionStrongRestriction MotYonedaFree MotYonedaFree.Transport
open SeveralVariables (powMap coord)
open CompactGeneration (PreservesFiltered)
open SliceTransport
variable {C X : SSet.{u+1}} {n m : ℕ} {F G : SM.{u}} {e : base F ⟶ C}

lemma staticConst (x : Vertex X) : Static (SSet.const (X := C) x) :=
  ⟨x,⟨Iso.refl _⟩⟩

lemma sparseCons (f : C ⟶ C) (g : C ⟶ power C n)
    (a : PreservesFiltered f ∨ Static f)
    (b : Sparse (fun i => g ≫ coord C i))
    (k : Static f ∨ ∀ i : Fin n, Static (g ≫ coord C i)) :
    Sparse (fun i => (lift f g ≫ (SeveralVariables.cons C n).hom) ≫ coord C i) := by
  constructor
  · intro i j hi hj
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (hj ((k.resolve_left hi) j)).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hi ((k.resolve_left hj) i)).elim
      | succ j => exact congrArg Fin.succ (b.single i j hi hj)
  · intro i hi
    cases i using Fin.cases with
    | zero => exact a.resolve_right hi
    | succ i => exact b.good i hi

lemma separateOfSparse (f : power C n ⟶ X)
    (h : ∀ p : C ⟶ power C n, Sparse (fun i => p ≫ coord C i) → PreservesFiltered (p ≫ f)) :
    SeveralVariables.Separate SeveralVariables.PreservesFiltered n f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro y
      have a (i : Fin n) : Static (SSet.const (X := C) y ≫ coord C i) := (staticConst y).post _
      have b : Sparse (fun i => SSet.const (X := C) y ≫ coord C i) :=
        ⟨fun i _ k _ => (k (a i)).elim,fun i k => (k (a i)).elim⟩
      rw [← Category.assoc]
      exact h (lift (𝟙 C) (SSet.const y) ≫ (SeveralVariables.cons C n).hom)
        (sparseCons (𝟙 C) (SSet.const y) (.inl (pfId C)) b (.inr a))
    · intro x
      apply ih
      intro p hp
      have l := h (lift (SSet.const x) p ≫ (SeveralVariables.cons C n).hom) (sparseCons (SSet.const x) p (.inr (staticConst x)) hp (.inl (staticConst x)))
      rw [← Category.assoc,comp_lift,comp_const,Category.comp_id,← Category.assoc]
      exact l

lemma stableRuns [C.Quasicategory] (x : Vertex C)
    {sm : C ⊗ C ⟶ C} (ht : Tensor F sm e) (hs : Pointed.Separate sm)
    (hg : Target G) (constPF : ∀ y : Vertex (base G), PreservesFiltered (SSet.const (X := C) y)) :
    StableRuns F G e := by
  intro n m r _ hr f h i
  apply separateOfSparse
  intro p hp
  have input : Sparse (parts F e (p ≫ r)) := by
    apply hp.congr
    intro j
    have t := whisker hr p (coord C j)
    rw [Category.id_comp] at t
    exact t
  have out : Sparse (parts G (𝟙 _) ((p ≫ r) ≫ f)) :=
    atTwo.mp (runPreserves x ht hs hg h (p ≫ r) (atOne.mpr input))
  by_cases a : Static (parts G (𝟙 _) ((p ≫ r) ≫ f) i)
  · obtain ⟨y,w⟩ := a
    have : (base G).Quasicategory := quasi G 1
    exact (filteredNat w).mpr (constPF y)
  · exact out.good i a

open Motivic Pointed CompactSmash
theorem localMarking_conditional :
    SeveralVariables.Expected.localLift.{u} → StrongSegal.Expected.localMarking.{u} := by
  intro localLift k inst M p result hr F e ht B i a b hi G hg
  obtain ⟨z,hz,_⟩ := p.smash
  have : (category p).Quasicategory := by
    obtain ⟨κ,h⟩ := p.presentable.1
    exact h.1
  exact ⟨marked F G e,localOfRuns localLift hr hg e ht.1 i a b hi
    (stableRuns z ht p.preserves hg (pfConstant hr result.finite p.presentable hz hg.1))⟩

end GeoVolumeTwo.MotStrongSegal

universe v8_closure_bd5a3d616849b7bb_u0
theorem _root_.«GeoVolumeTwo».«MotStrongSegal».«localMarking» : _root_.«GeoVolumeTwo».«Mot».«StrongSegal».«Expected».«localMarking».{v8_closure_bd5a3d616849b7bb_u0} :=
  @_root_.«GeoVolumeTwo».«MotStrongSegal».«localMarking_conditional».{v8_closure_bd5a3d616849b7bb_u0} (@_root_.«GeoVolumeTwo».«MotExtensionStrongRestriction».«SeveralVariables».«localLift».{v8_closure_bd5a3d616849b7bb_u0})
