import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionCompactInclusion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompact

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotExtensionCompactInclusion
open Mot MotYonedaFree SSet SSet.HomotopyCategory MotMappingCore.Pointwise
section
variable {C : SSet.{u}} {P : Vertex C → Prop}

lemma fullMem {n : ℕ} (z : C _⦋n⦌)
    (h : ∀ i : Fin (n+1), P (C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z)) :
    z ∈ (fullPart C P).obj _ := by
  intro a
  have e : a.unop = SimplexCategory.const ⦋0⦌ ⦋n⦌ (a.unop.toOrderHom 0) := by
    ext j
    have : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst j
    rfl
  have E : a = _ := congrArg Quiver.Hom.op e
  rw [E]; exact h _

lemma edgeMem (e : C _⦋1⦌) (s : P (C.δ 1 e)) (t : P (C.δ 0 e)) :
    e ∈ (fullPart C P).obj _ := by
  apply fullMem
  intro i
  fin_cases i
  · convert s using 2; unfold SimplicialObject.δ; congr 2; ext i; fin_cases i; rfl
  · convert t using 2; unfold SimplicialObject.δ; congr 2; ext i; fin_cases i; rfl

local notation "U" => (fullPart C P : SSet)
local notation "j" => SSet.Subcomplex.ι (fullPart C P)

lemma liftTriangle {x y z : Vertex U} (a : Edge x y) (b : Edge y z) (c : Edge x z)
    (d : (a.map j).CompStruct (b.map j) (c.map j)) : Nonempty (a.CompStruct b c) := by
  have l : C.δ 2 d.simplex = a.edge.val := d.d₂
  have r : C.δ 0 d.simplex = b.edge.val := d.d₀
  have hl := a.edge.property
  have hr := b.edge.property
  rw [← l] at hl
  rw [← r] at hr
  refine ⟨⟨⟨d.simplex, fullMem _ ?_⟩,Subtype.ext l,Subtype.ext r,Subtype.ext d.d₁⟩⟩
  intro i
  have aux (k : Fin 3) (H : C.δ k d.simplex ∈ (fullPart C P).obj _) (v : Fin 2) :
      P (C.map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v) ≫ SimplexCategory.δ k).op d.simplex) := by
    rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    exact H _
  fin_cases i
  · exact aux 2 hl 0
  · exact aux 2 hl 1
  · exact aux 0 hr 1

lemma reflectGood [C.Quasicategory] (e : U _⦋1⦌) (h : Good e.val) : Good e := by
  let a := Edge.mk' e
  have hi := (good_iff (a.map j)).mp h
  obtain ⟨b,hb⟩ := representative (inv (homMk (a.map j)))
  have hp (x : Vertex U) : P x.val := by
    have H := x.property (𝟙 _)
    rwa [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at H
  let g : Edge ((U).δ 0 e) ((U).δ 1 e) :=
    Edge.mk ⟨b.edge,edgeMem _ (by rw [b.src_eq]; exact hp _) (by rw [b.tgt_eq]; exact hp _)⟩
      (Subtype.ext b.src_eq) (Subtype.ext b.tgt_eq)
  have hg : g.map j = b := by ext; rfl
  refine ⟨homMk g,?_,?_⟩
  · obtain ⟨d⟩ := triangle (a.map j) (g.map j) ((Edge.id _).map j)
      (by erw [hg,hb,IsIso.hom_inv_id,← mapHomotopyCategory_map_homMk,homMk_id,CategoryTheory.Functor.map_id]; rfl)
    exact (homMk_comp_homMk (liftTriangle a g _ d).some).trans (homMk_id _)
  · obtain ⟨d⟩ := triangle (g.map j) (a.map j) ((Edge.id _).map j)
      (by erw [hg,hb,IsIso.inv_hom_id,← mapHomotopyCategory_map_homMk,homMk_id,CategoryTheory.Functor.map_id]; rfl)
    exact (homMk_comp_homMk (liftTriangle g a _ d).some).trans (homMk_id _)

abbrev Cat := {X : SSet.{u} // X.Quasicategory}
abbrev CS := CoherentSimplex SSet.Quasicategory.{u} true
/-- A full subcategory with an explicit inclusion. This also admits the identity presentation, used at the upper end of the cylinder. -/
structure Cut (X : Cat.{u}) where
  sub : Cat.{u}
  inc : sub.val ⟶ X.val
  inj : ∀ n, Function.Injective (inc.app n)
  reflect : ∀ e : sub.val _⦋1⦌, Good (inc.app _ e) → Good e
  factor : ∀ {T : SSet.{u}} (f : T ⟶ X.val),
    (∀ x : Vertex T, f.app _ x ∈ Set.range (inc.app _)) →
    ∃ g : T ⟶ sub.val, g ≫ inc = f

def allCut (X : Cat.{u}) : Cut X where
  sub := X
  inc := 𝟙 _
  inj _ := Function.injective_id
  reflect _ h := h
  factor f _ := ⟨f,rfl⟩

variable {n l : SimplexCategory} (X : CS.{u} n)
    (D : ∀ i, Cut (X.ob i))

def Carries {A B : Cat.{u}} {m : SimplexCategory} (f : Family m A.val B.val)
    (R : Cut A) (S : Cut B) : Prop :=
  ∀ (z : Vertex (SSet.stdSimplex.obj m)) (x : Vertex R.sub.val),
    f.app _ (z,R.inc.app _ x) ∈ Set.range (S.inc.app _)

def Fits : Prop :=
  ∀ i k m s h, Carries (X.act i k m s h) (D i) (D k)

variable (H : Fits X D)

include H in
lemma action_exists (i k m s h) :
    ∃ g : Family m (D i).sub.val (D k).sub.val,
      g ≫ (D k).inc = (_ ◁ (D i).inc) ≫ X.act i k m s h :=
  (D k).factor _ fun x => H i k m s h x.1 x.2

def action (H : Fits X D) (i k m s h) := (action_exists X D H i k m s h).choose

lemma action_app (H : Fits X D) (i k m s h) {r : SimplexCategoryᵒᵖ}
    (z : (SSet.stdSimplex.obj m).obj r) (x : (D i).sub.val.obj r) :
    (D k).inc.app _ ((action X D H i k m s h).app _ (z,x)) =
    (X.act i k m s h).app _ (z,(D i).inc.app _ x) :=
  by
    have w := (action_exists X D H i k m s h).choose_spec
    let v : (SSet.stdSimplex.obj m ⊗ (D i).sub.val).obj r := (z,x)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w r) v

/-- Restrict every family indexed by a flag. Injectivity of the inclusions reflects the unit, composition and naturality equations. -/
def cutSimplex (H : Fits X D) : CS n where
  ob i := (D i).sub
  act := action X D H
  inv i k m s h t e x := by
    apply (D k).reflect
    rw [action_app]
    have w := NatTrans.naturality_apply (D i).inc (SimplexCategory.σ 0).op x
    erw [w]
    exact X.inv i k m s h t e _
  natural i k m s h r a g := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    apply (D k).inj
    obtain ⟨z,y⟩ := x
    rw [action_app,X.natural i k m s h r a g]
    exact (action_app X D H i k m s h ((stdSimplex.map a).app _ z) y).symm
  unit i m s h e x := by
    apply (D i).inj
    unfold run
    rw [action_app]
    exact X.unit i m s h e _
  comp i k q m s t r h g d e x := by
    apply (D q).inj
    unfold run
    rw [action_app,action_app,action_app]
    exact X.comp i k q m s t r h g d e _

lemma cut_restrict (H : Fits X D) (f : l ⟶ n) :
    CoherentSimplex.restrict f (cutSimplex X D H) =
    cutSimplex (CoherentSimplex.restrict f X) (fun i => D (f.toOrderHom i))
      (fun _ _ _ _ h => H _ _ _ _ (admissible_image f h)) := by
  apply CoherentSimplex.ext_act rfl
  apply heq_of_eq
  funext i k m s h
  apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
  apply (D (f.toOrderHom k)).inj
  obtain ⟨z,y⟩ := x
  exact (action_app X D H _ _ m _ (admissible_image f h) z y).trans
    (action_app (CoherentSimplex.restrict f X) (fun i => D (f.toOrderHom i))
      (fun _ _ _ _ h => H _ _ _ _ (admissible_image f h)) i k m s h z y).symm

lemma cut_congr {Y : CS.{u} n} (w : X = Y)
    (d e : Index n → ∀ A : Cat.{u}, Cut A)
    (p : Fits X (fun i => d i (X.ob i))) (q : Fits Y (fun i => e i (Y.ob i)))
    (h : ∀ i, d i = e i) :
    cutSimplex X _ p = cutSimplex Y _ q := by
  cases w
  cases funext h
  rfl

lemma cut_all :
    cutSimplex X (fun i => allCut (X.ob i)) (fun _ _ _ _ _ _ _ => ⟨_,rfl⟩) = X := by
  refine CoherentSimplex.ext_act ?_ ?_
  · rfl
  apply heq_of_eq
  funext i k m s h
  exact (action_exists X (fun i => allCut (X.ob i))
    (fun _ _ _ _ _ _ _ => ⟨_,rfl⟩) i k m s h).choose_spec.trans
      rfl

section
variable {K : SSet.{u+1}} (F : K ⟶ Categories.{u})
  (d : Vertex K → ∀ A : Cat.{u}, Cut A)

def corner (x : K.obj (op n)) (i : Index n) : Vertex K :=
  K.map (SimplexCategory.const ⦋0⦌ n i).op x

lemma corner_map (x : K.obj (op n)) (a : l ⟶ n) (i : Index l) :
    corner (K.map a.op x) i = corner x (a.toOrderHom i) := by
  unfold corner
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  rfl

abbrev cell (x : K.obj (op n)) : CS.{u} n := F.app _ x

def StableCuts : Prop :=
  ∀ (n : SimplexCategory) (x : K.obj (op n)),
    Fits (cell F x) (fun i => d (corner x i) ((cell F x).ob i))

variable (p : StableCuts F d)
def sides (x : K.obj (op n)) (t : n ⟶ ⦋1⦌) (i : Index n) : ∀ A : Cat.{u}, Cut A :=
  if t.toOrderHom i = 0 then d (corner x i) else allCut

include p in
lemma fitsSides (x : K.obj (op n)) (t : n ⟶ ⦋1⦌) :
    Fits (cell F x) (fun i => sides d x t i ((cell F x).ob i)) := by
  intro i k m s h
  dsimp only
  by_cases hk : t.toOrderHom k = 0
  · have hi : t.toOrderHom i = 0 := by
      refine le_antisymm ?_ (Fin.zero_le _)
      rw [← hk]
      exact t.toOrderHom.monotone ((h.2 0).2.2 (h.2 0).1).2
    rw [show sides d x t i = d (corner x i) from ite_eq_left hi,show sides d x t k = d (corner x k) from ite_eq_left hk]
    exact p n x i k m s h
  · rw [show sides d x t k = allCut from ite_eq_right hk]
    exact fun _ _ => ⟨_,rfl⟩

def diagram (p : StableCuts F d) : K ⟶ Categories.{u} where
  app m := ↾fun x => cutSimplex _ _ (p m.unop x)
  naturality := by
    intro m r a
    apply ConcreteCategory.hom_ext
    intro x
    change cutSimplex _ _ (p r.unop (K.map a x)) =
      CoherentSimplex.restrict a.unop (cutSimplex _ _ (p m.unop x))
    rw [cut_restrict]
    exact cut_congr _ (NatTrans.naturality_apply F a x)
      (fun i => d (corner (K.map a x) i)) (fun i => d (corner x (a.unop.toOrderHom i)))
      _ _ (fun i => congrArg d (corner_map x a.unop i))

/-- Use the chosen subcategory on vertices over zero and the entire category on vertices over one. This gives a coherent transformation. -/
def cylinder (p : StableCuts F d) : K ⊗ Δ[1] ⟶ Categories.{u} where
  app m := ↾fun x => cutSimplex _ _ (fitsSides F d p x.1 (stdSimplex.objEquiv x.2))
  naturality := by
    intro m r a
    apply ConcreteCategory.hom_ext
    rintro ⟨x,z⟩
    change cutSimplex _ _ (fitsSides F d p (K.map a x) (a.unop ≫ stdSimplex.objEquiv z)) =
      CoherentSimplex.restrict a.unop (cutSimplex _ _ (fitsSides F d p x (stdSimplex.objEquiv z)))
    rw [cut_restrict]
    refine cut_congr _ (NatTrans.naturality_apply F a x)
      (sides d (K.map a x) (a.unop ≫ stdSimplex.objEquiv z))
      (fun i => sides d x (stdSimplex.objEquiv z) (a.unop.toOrderHom i)) _ _ ?_
    intro i
    unfold sides
    erw [corner_map x a.unop]
    rfl

open MotMappingCore Mot.MappingCore MonoidalClosed MotYonedaFree.Transport

def prism (p : StableCuts F d) :
    Mot.MappingCore.Prism (𝟙_ SSet) (diagram F d p) F :=
  ⟨(K ◁ (ρ_ _).hom) ≫ cylinder F d p, by
    constructor
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨x,_⟩
      rfl
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨x,_⟩
      exact cut_all (cell F x)⟩

def inclusionMap (p : StableCuts F d) :
    Vertex (mappingSpace (Named (diagram F d p)) (Named F)) :=
  ((prismEquiv _ _ _).symm (prism F d p)).app _ PUnit.unit

lemma inclusion_eval (p : StableCuts F d) (x : Vertex K) :
    unname (inclusionMap F d p).val.2 ≫ Diagram.evaluate Categories x =
    lift (SSet.const x) (𝟙 _) ≫ cylinder F d p := by
  change unname (Named (curry (cylinder F d p))) ≫ _ = _
  rw [unnameNamed]
  unfold Diagram.evaluate MappingCore.evaluate
  have w := uncurry_natural_left (curry (cylinder F d p)) (𝟙 (Mapping K Categories))
  rw [Category.comp_id,uncurry_curry] at w
  rw [w]
  rfl

def endpoint (x : Vertex K) := d x ((cell F x).ob 0)

def over (x : Vertex K) : ∀ _i : Index ⦋1⦌, Cut ((cell F x).ob 0) :=
  fun i => if i = 0 then endpoint F d x else allCut _

def deg (Y : CS.{u} ⦋0⦌) := CoherentSimplex.restrict (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) Y

include p in
lemma evalShape (x : Vertex K) :
    ∃ h : Fits (deg (cell F x)) (over F d x),
      SSet.yonedaEquiv (unname (inclusionMap F d p).val.2 ≫ Diagram.evaluate Categories x) =
        cutSimplex (deg (cell F x)) (over F d x) h := by
  rw [inclusion_eval]
  let a := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let y := K.map a.op x
  let t := stdSimplex.objEquiv (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u+1})))
  change ∃ h, cutSimplex _ _ (fitsSides F d p y t) = _
  have w : cell F y = deg (cell F x) := NatTrans.naturality_apply F a.op x
  let e (i : Index ⦋1⦌) : ∀ A : Cat.{u}, Cut A := if i = 0 then d x else allCut
  have l : sides d y t = e := by
    funext i
    have r : corner y i = x := by
      unfold y corner
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
      have v : a.op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = 𝟙 _ := by
        apply Quiver.Hom.unop_inj
        ext k
        change Fin 1 at k; fin_cases k; rfl
      rw [v,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
    unfold sides
    rw [r]
    rfl
  have H : Fits (deg (cell F x)) (fun i => e i ((deg (cell F x)).ob i)) := by
    rw [← w,← l]
    exact fitsSides F d p y t
  have v : (fun i => e i ((deg (cell F x)).ob i)) = over F d x := by
    funext i
    fin_cases i <;> rfl
  rw [show over F d x = _ from v.symm]
  exact ⟨H,cut_congr _ w _ _ _ _ (congrFun l)⟩

lemma act_unit (Y : CS.{u} ⦋0⦌) (s : Mot.Flag ⦋0⦌ ⦋0⦌) (h : Admissible 0 0 s)
    (m : SimplexCategoryᵒᵖ) (x : (Y.ob 0).val.obj m) (z : (Δ[0] : SSet.{u}).obj m) :
    (Y.act 0 0 _ s h).app _ (z,x) = x := by
  let a := SimplexCategory.const m.unop ⦋0⦌ 0
  have g : Admissible 0 0 (s ∘ a.toOrderHom) :=
    ⟨h.1.comp a.toOrderHom.monotone,fun i => h.2 _⟩
  have w := Y.unit _ _ _ g (LongHom.singletonFlag g) x
  rw [Y.natural 0 0 _ s h _ a g] at w
  have b : z = (stdSimplex.map a).app m (stdSimplex.objEquiv.symm (𝟙 m.unop)) := by
    apply stdSimplex.objEquiv.injective
    ext k
    apply congrArg Fin.val
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [b]
  exact w

lemma evalFunctor (x : Vertex K) (h : Fits (deg (cell F x)) (over F d x)) :
    edgeFunctor (cutSimplex _ _ h) = (endpoint F d x).inc := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y
  let s : Mot.Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
  have hs : Admissible 0 1 s := by
    refine ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
    intro i _
    exact ⟨Fin.zero_le _, Fin.le_last _⟩
  let z := (SSet.const (X := (endpoint F d x).sub.val) (stdSimplex.const 0 0 _)).app m y
  exact (action_app _ _ h 0 1 _ s hs z y).trans
    (act_unit (cell F x) _ (admissible_image (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) hs) m _ z)

lemma diagramValue (p : StableCuts F d) (x : Vertex K) :
    underlying ((diagram F d p).app _ x) = (endpoint F d x).sub.val := by
  have r : corner x 0 = x := by
    unfold corner
    have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext k
      change Fin 1 at k; fin_cases k; rfl
    rw [e,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  exact congrArg (fun a : Vertex K => (d a ((cell F x).ob 0)).sub.val) r

include p in
theorem evaluated (x : Vertex K) :
    let z := SSet.yonedaEquiv (unname (inclusionMap F d p).val.2 ≫ Diagram.evaluate Categories x)
    ∃ (h₀ : (z.ob 0).val = (endpoint F d x).sub.val)
      (h₁ : (z.ob 1).val = underlying (F.app _ x)),
      eqToHom h₀.symm ≫ edgeFunctor z ≫ eqToHom h₁ = (endpoint F d x).inc := by
  obtain ⟨h,w⟩ := evalShape F d p x
  dsimp only
  rw [w]
  exact ⟨rfl,rfl,evalFunctor F d x h⟩

end

def fullCut (A : Cat.{u}) (Q : Vertex A.val → Prop) : Cut A where
  sub := ⟨_,@fullQuasi A.val A.property Q⟩
  inc := (fullPart _ Q).ι
  inj _ := fun _ _ h => Subtype.ext h
  reflect := @reflectGood A.val Q A.property
  factor f h := by
    have l (x : Vertex _) : Q (f.app _ x) := by
      obtain ⟨y,hy⟩ := h x
      rw [← hy]
      exact onPart y
    exact ⟨intoPart f l,rfl⟩

section
open MotMappingCore Mot.MappingCore MonoidalClosed MotYonedaFree.Transport
open MotMappingCore.Pointwise.Prism
variable {A B : SSet.{u}}

lemma un_named (f : A ⟶ B) : un (Named f) = fst A Δ[0] ≫ f := by
  rw [un,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma un_post {r : ℕ} (a : (Mapping A B) _⦋r⦌) (f : B ⟶ C) :
    un (((ihom A).map f).app _ a) = un a ≫ f := by
  rw [un,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right]
  rfl

lemma un_vertex (f g : A ⟶ B) (a : Edge (Named f) (Named g))
    (v : Vertex (A ⊗ Δ[1])) :
    (un a.edge).app _ v = f.app _ v.1 ∨ (un a.edge).app _ v = g.app _ v.1 := by
  have l := un_face a.edge 1
  have r := un_face a.edge 0
  rw [a.src_eq,un_named] at l
  rw [a.tgt_eq,un_named] at r
  let w : Vertex (A ⊗ Δ[0]) := (v.1,stdSimplex.const 0 0 _)
  have e : (A ◁ stdSimplex.δ (1 : Fin 2)).app _ w = v ∨
      (A ◁ stdSimplex.δ (0 : Fin 2)).app _ w = v := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.obj₀Equiv v.2) with h|h
    · left; exact Prod.ext rfl (stdSimplex.obj₀Equiv.injective h.symm)
    · right; exact Prod.ext rfl (stdSimplex.obj₀Equiv.injective h.symm)
  rcases e with e|e
  · left
    have E := ConcreteCategory.congr_hom (NatTrans.congr_app l.symm (op ⦋0⦌)) w
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,e] at E
    exact E
  · right
    have E := ConcreteCategory.congr_hom (NatTrans.congr_app r.symm (op ⦋0⦌)) w
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,e] at E
    exact E

/-- Lift an invertible transformation through a full inclusion. Invertibility can be checked at each vertex. -/
lemma nat_descend {Y : Cat.{u}} (D : Cut Y) (f g : A ⟶ D.sub.val)
    (h : NaturallyEquivalent (f ≫ D.inc) (g ≫ D.inc)) : NaturallyEquivalent f g := by
  have := Y.property
  have := D.sub.property
  have : (Mapping A Y.val).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨a,ha⟩ := representative h.some.hom
  have hi : Good a.edge := (good_iff a).mpr (by rw [ha]; exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩)
  obtain ⟨t,ht⟩ := D.factor (un a.edge) (by
    intro v
    rcases un_vertex _ _ a v with w|w
    · exact ⟨_,w.symm⟩
    · exact ⟨_,w.symm⟩)
  let b := SSet.yonedaEquiv (curry t)
  have w : un b ≫ D.inc = un a.edge := by
    unfold b un
    rw [Equiv.symm_apply_apply,uncurry_curry,ht]
    rfl
  have : Mono D.inc := (NatTrans.mono_iff_mono_app _).mpr fun i =>
    (mono_iff_injective _).mpr (D.inj i)
  let c : Edge (Named f) (Named g) := Edge.mk b
    (by apply un_inj; apply (cancel_mono D.inc).mp
        erw [un_face,Category.assoc,w,← un_face,a.src_eq,un_named,un_named,Category.assoc])
    (by apply un_inj; apply (cancel_mono D.inc).mp
        erw [un_face,Category.assoc,w,← un_face,a.tgt_eq,un_named,un_named,Category.assoc])
  have hc : IsIso (homMk c) := by
    apply (MotMappingCore.pointwiseIso _).mpr
    intro x
    apply (good_iff (c.map (MappingCore.evaluate _ x))).mp
    apply D.reflect
    have e : D.inc.app _ ((MappingCore.evaluate _ x).app _ b) =
        (MappingCore.evaluate _ x).app _ a.edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp,evaluate_un,evaluate_un,Category.assoc,w]
    rw [show (c.map _).edge = (MappingCore.evaluate _ x).app _ b from rfl,e]
    exact good_map _ hi
  exact ⟨asIso (homMk c)⟩

def Same (x y : Vertex A) := Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)

lemma atVertexIso {f g : A ⟶ B} (h : NaturallyEquivalent f g) (x : Vertex A) :
    Same (f.app _ x) (g.app _ x) := by
  have H := transportIso (Diagram.evaluate B x) h
  rw [Contraction.evalNamed,Contraction.evalNamed] at H
  exact H

lemma restrictEquiv {Y Z : Cat.{u}} (R : Cut Y) (S : Cut Z)
    (f : Y.val ⟶ Z.val) (hf : CategoricalEquivalence f)
    (g : R.sub.val ⟶ S.sub.val) (e : g ≫ S.inc = R.inc ≫ f)
    (l : ∀ x : Vertex Y.val, ∀ y : Vertex S.sub.val,
      Same (f.app _ x) (S.inc.app _ y) → x ∈ Set.range (R.inc.app _)) :
    CategoricalEquivalence g := by
  obtain ⟨q,a,b⟩ := hf
  obtain ⟨r,hr⟩ := R.factor (S.inc ≫ q) (fun y => l _ y (atVertexIso b (S.inc.app _ y)))
  refine ⟨r,nat_descend R _ _ ?_,nat_descend S _ _ ?_⟩
  · have h := whisker a R.inc (𝟙 _)
    rw [Category.comp_id,Category.comp_id,Category.comp_id] at h
    rw [Category.assoc,hr,← Category.assoc,e,Category.assoc,Category.id_comp]
    exact h
  · have h := whisker b S.inc (𝟙 _)
    rw [Category.comp_id,Category.comp_id,Category.comp_id] at h
    rw [Category.assoc,e,← Category.assoc,hr,Category.assoc,Category.id_comp]
    exact h
end

section
variable {A B : SSet.{u}}

def coord (A : SSet.{u}) (r : ℕ) (i : Fin r) : power A r ⟶ A where
  app _ := ↾fun x => x i
  naturality _ _ _ := rfl

def tuple {r : ℕ} (f : Fin r → (A ⟶ B)) : A ⟶ power B r where
  app m := ↾fun x i => (f i).app m x
  naturality := by
    intro m t a
    apply ConcreteCategory.hom_ext; intro x
    funext i
    exact NatTrans.naturality_apply (f i) a x

lemma tuple_ext {r : ℕ} {f g : A ⟶ power B r}
    (h : ∀ i, f ≫ coord B r i = g ≫ coord B r i) : f = g := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

def powerCat (Y : Cat.{u}) (r : ℕ) : Cat.{u} :=
  ⟨power Y.val r,by
    have := Y.property
    constructor
    intro n i a l t
    choose f h using fun k => Quasicategory.hornFilling l t (a ≫ coord Y.val r k)
    exact ⟨tuple f,tuple_ext (fun k => h k)⟩⟩

def powerMap (f : A ⟶ B) (r : ℕ) : power A r ⟶ power B r :=
  tuple fun i => coord _ _ i ≫ f

lemma powerFactor {Y : Cat.{u}} (R : Cut Y) (r : ℕ) (f : A ⟶ power Y.val r)
    (h : ∀ x : Vertex A, f.app _ x ∈ Set.range ((powerMap R.inc r).app _)) :
    ∃ g : A ⟶ power R.sub.val r, g ≫ powerMap R.inc r = f := by
  choose g hg using fun i => R.factor (f ≫ coord _ _ i) (by
    intro x
    obtain ⟨y,hy⟩ := h x
    exact ⟨y i,congrFun hy i⟩)
  exact ⟨tuple g,tuple_ext hg⟩

lemma reflectFull {Y : Cat.{u}} (f : A ⟶ Y.val)
    (inj : ∀ m, Function.Injective (f.app m))
    (fac : ∀ {T : SSet.{u}} (g : T ⟶ Y.val),
      (∀ x : Vertex T, g.app _ x ∈ Set.range (f.app _)) → ∃ h : T ⟶ A, h ≫ f = g)
    (a : A _⦋1⦌) (h : Good (f.app _ a)) : Good a := by
  let Q := Set.range (f.app (op ⦋0⦌))
  let F := fullCut Y Q
  let i := intoPart (P := Q) f (fun x => ⟨x,rfl⟩)
  obtain ⟨g,hg⟩ := fac F.inc (fun x => onPart (P := Q) x)
  have t := F.reflect (i.app _ a) h
  have l := good_map g t
  have e : g.app _ (i.app _ a) = a := inj _ (ConcreteCategory.congr_hom
    (NatTrans.congr_app hg _) (i.app _ a))
  rwa [e] at l

def powerCut {Y : Cat.{u}} (R : Cut Y) (r : ℕ) : Cut (powerCat Y r) where
  sub := powerCat R.sub r
  inc := powerMap R.inc r
  inj m := fun _ _ h => funext fun i => R.inj m (congrFun h i)
  reflect := reflectFull (Y := powerCat Y r) (powerMap R.inc r)
    (fun m _ _ h => funext fun i => R.inj m (congrFun h i)) (powerFactor R r)
  factor := powerFactor R r
end

end


def setDomain {A : Cat.{u}} (R : Cut A) (B : SSet.{u}) (h : B = R.sub.val) : Cut A where
  sub := ⟨B,h.symm ▸ R.sub.property⟩
  inc := eqToHom h ≫ R.inc
  inj := by subst B; exact R.inj
  reflect := by subst B; exact R.reflect
  factor := by subst B; exact R.factor

lemma inc_congr {A B : Cat.{u}} (h : A = B)
    {d e : ∀ T : Cat.{u}, Cut T} (w : d = e)
    (k : (d A).sub.val = (e B).sub.val) :
    (d A).inc ≫ eqToHom (congrArg Subtype.val h) = eqToHom k ≫ (e B).inc := by
  subst B e
  simp

section
variable {K : SSet.{u+1}} (F : K ⟶ Categories.{u})
  (d : Vertex K → ∀ A : Cat.{u}, Cut A) (p : StableCuts F d)

def node (p : StableCuts F d) (x : Vertex K) :=
  setDomain (endpoint F d x) _ (diagramValue F d p x)

def alongEdge {x y : Vertex K} (a : Edge x y) :
    underlying (F.app _ x) ⟶ underlying (F.app _ y) :=
  eqToHom (congrArg underlying (a.map F).src_eq).symm ≫ edgeFunctor (a.map F).edge ≫
    eqToHom (congrArg underlying (a.map F).tgt_eq)

lemma edge_square (Y : CS.{u} ⦋1⦌) (R : ∀ i, Cut (Y.ob i)) (h : Fits Y R) :
    edgeFunctor (cutSimplex Y R h) ≫ (R 1).inc = (R 0).inc ≫ edgeFunctor Y := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y
  let s : Mot.Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
  have hs : Admissible 0 1 s := by
    refine ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
    intro i _
    exact ⟨Fin.zero_le _, Fin.le_last _⟩
  let z := (SSet.const (X := (R 0).sub.val) (stdSimplex.const 0 0 _)).app m y
  exact action_app _ _ h 0 1 _ s hs z y

include p in
lemma naturalEdge {x y : Vertex K} (a : Edge x y) :
    alongEdge (diagram F d p) a ≫ (node F d p y).inc =
      (node F d p x).inc ≫ alongEdge F a := by
  let G := diagram F d p
  let Y := cell F a.edge
  let R := fun i => d (corner a.edge i) (Y.ob i)
  have sx : Y.ob 0 = (cell F x).ob 0 := congrArg (fun z => z.ob 0) (a.map F).src_eq
  have sy : Y.ob 1 = (cell F y).ob 0 := congrArg (fun z => z.ob 0) (a.map F).tgt_eq
  have cx : corner a.edge 0 = x := by
    have u : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by ext i; fin_cases i; rfl
    unfold corner; rw [u]; exact a.src_eq
  have cy : corner a.edge 1 = y := by
    have u : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by ext i; fin_cases i; rfl
    unfold corner; rw [u]; exact a.tgt_eq
  have ux : (R 0).sub.val = underlying (G.app _ x) := congrArg underlying (a.map G).src_eq
  have uy : (R 1).sub.val = underlying (G.app _ y) := congrArg underlying (a.map G).tgt_eq
  have l : eqToHom ux.symm ≫ (R 0).inc = (node F d p x).inc ≫ eqToHom (congrArg Subtype.val sx).symm := by
    have v := inc_congr sx.symm (congrArg d cx.symm) ((diagramValue F d p x).symm.trans ux.symm)
    change _ = (eqToHom (diagramValue F d p x) ≫ (endpoint F d x).inc) ≫ _
    rw [Category.assoc]
    erw [v,← Category.assoc,eqToHom_trans]
  have r : eqToHom uy ≫ (node F d p y).inc = (R 1).inc ≫ eqToHom (congrArg Subtype.val sy) := by
    have v := inc_congr sy (congrArg d cy) (uy.trans (diagramValue F d p y))
    change _ ≫ (eqToHom (diagramValue F d p y) ≫ (endpoint F d y).inc) = _
    rw [← Category.assoc,eqToHom_trans]; exact v.symm
  change (eqToHom ux.symm ≫ edgeFunctor (cutSimplex Y R (p _ a.edge)) ≫ eqToHom uy) ≫ _ =
    _ ≫ eqToHom (congrArg Subtype.val sx).symm ≫ edgeFunctor Y ≫ eqToHom (congrArg Subtype.val sy)
  erw [Category.assoc,Category.assoc,r,← Category.assoc (edgeFunctor _),edge_square,
    Category.assoc,← Category.assoc,l,Category.assoc]
end

section
abbrev ar (r : ℕ) : Vertex (nerve PointedArity.{u+1}) := nerveEquiv.symm ⟨r⟩
variable (F : SymmetricMonoidal.{u})
  (d : Vertex (nerve PointedArity.{u+1}) → ∀ A : Cat.{u}, Cut A)
  (p : StableCuts F.val d)

def Detects (p : StableCuts F.val d) : Prop :=
  ∀ r (x : Vertex (value F.val r)),
    (∀ i : Fin r, ∃ y : Vertex (value (diagram F.val d p) 1),
      Same ((Mot.projection F.val r i).app _ x) ((node F.val d p (ar 1)).inc.app _ y)) →
    x ∈ Set.range ((node F.val d p (ar r)).inc.app _)

/-- Restrict both directions of the Segal equivalence using the projection criterion for the inverse. -/
lemma restrictedSegal (h : Detects F d p) (r : ℕ) :
    CategoricalEquivalence (segalMap (diagram F.val d p) r) := by
  refine restrictEquiv (node F.val d p (ar r)) (powerCut (node F.val d p (ar 1)) r)
    _ (F.property r) _ ?_ ?_
  · apply tuple_ext
    intro i
    exact naturalEdge F.val d p (nerve.edgeMk (inert r i))
  · intro x y e
    exact h r x (fun i => ⟨y i,transportIso (coord (value F.val 1) r i) e⟩)

def restricted (h : Detects F d p) : SymmetricMonoidal.{u} :=
  ⟨diagram F.val d p,restrictedSegal F d p h⟩

theorem restricted_eval (h : Detects F d p) :
    let B := restricted F d p h
    let i := inclusionMap F.val d p
    let z := SSet.yonedaEquiv (MotYonedaFree.Transport.unname i.val.2 ≫
      Diagram.evaluate Categories (ar 1))
    ∃ (h₀ : (z.ob 0).val = value B.val 1) (h₁ : (z.ob 1).val = value F.val 1),
      eqToHom h₀.symm ≫ edgeFunctor z ≫ eqToHom h₁ = (node F.val d p (ar 1)).inc := by
  obtain ⟨a,b,w⟩ := evaluated F.val d p (ar 1)
  refine ⟨a.trans (diagramValue F.val d p (ar 1)).symm,b,?_⟩
  change _ = eqToHom (diagramValue F.val d p (ar 1)) ≫ (endpoint F.val d (ar 1)).inc
  erw [← w,← Category.assoc (eqToHom (diagramValue F.val d p (ar 1))),eqToHom_trans]
  rfl
end

section
variable {A B : SSet.{u}} {x y z : Vertex A}

lemma Same.refl (x : Vertex A) : Same x x := ⟨Iso.refl _⟩
lemma Same.symm (h : Same x y) : Same y x := ⟨h.some.symm⟩
lemma Same.trans (h : Same x y) (g : Same y z) : Same x z := ⟨h.some ≪≫ g.some⟩
lemma Same.map (h : Same x y) (f : A ⟶ B) : Same (f.app _ x) (f.app _ y) := transportIso f h
end

section
variable {n m : SimplexCategory} {i k : Index n} {s : Mot.Flag n m}
  (X : CS.{u} n)

def directFlag (i k : Index n) : Mot.Flag n ⦋0⦌ := fun _ => {i,k}

lemma directOK (h : i ≤ k) : Admissible i k (directFlag i k) := by
  refine ⟨monotone_const,fun t => ⟨by simp [directFlag],by simp [directFlag],?_⟩⟩
  simp [directFlag,Set.insert_subset_iff,h]

def direct (h : i ≤ k) (x : Vertex (X.ob i).val) : Vertex (X.ob k).val :=
  Mot.run (X.act _ _ _ _ (directOK h)) x

lemma actAt (h : Admissible i k s) (a : ⦋0⦌ ⟶ m)
    {r : Mot.Flag n ⦋0⦌} (hr : Admissible i k r) (e : s ∘ a.toOrderHom = r)
    (x : Vertex (X.ob i).val) :
    (X.act i k m s h).app _ (stdSimplex.objEquiv.symm a,x) =
      Mot.run (X.act i k _ _ hr) x := by
  subst r
  rw [X.natural _ _ _ _ h _ a hr]
  have w := stdSimplex.objEquiv_symm_comp.{u} (m := op ⦋0⦌) (𝟙 ⦋0⦌) a
  rw [Category.id_comp] at w
  rw [w]
  rfl

/-- Compare any chosen flag with the two-endpoint flag. The inclusion of the latter into the former supplies an invertible edge. -/
lemma actDirect (h : Admissible i k s) (a : ⦋0⦌ ⟶ m)
    (x : Vertex (X.ob i).val) :
    Same (direct X ((h.2 0).2.2 (h.2 0).1).2 x)
      ((X.act i k m s h).app _ (stdSimplex.objEquiv.symm a,x)) := by
  let t : Mot.Flag n ⦋1⦌ := fun v => if v = 0 then {i,k} else s (a.toOrderHom 0)
  have l : i ≤ k := ((h.2 0).2.2 (h.2 0).1).2
  have ht : Admissible i k t := by
    have he := h.2 (a.toOrderHom 0)
    constructor
    · intro v w d
      change Fin 2 at v w
      fin_cases v <;> fin_cases w
      · exact le_rfl
      · exact Set.insert_subset he.1 (Set.singleton_subset_iff.mpr he.2.1)
      · exact False.elim (by exact absurd d (by decide))
      · exact le_rfl
    · intro v; change Fin 2 at v; fin_cases v
      · exact (directOK l).2 0
      · exact he
  let e := Mot.run (X.act i k _ _ ht) ((X.ob i).val.σ 0 x)
  have good : Good e := X.inv _ _ _ _ ht rfl (𝟙 _) x
  have side (b : Fin 2) :
      (X.ob k).val.δ b e = (X.act i k _ _ ht).app _
        (stdSimplex.objEquiv.symm (SimplexCategory.δ b),x) := by
    let y : (Δ[1] ⊗ (X.ob i).val) _⦋1⦌ :=
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),(X.ob i).val.σ 0 x)
    have w := NatTrans.naturality_apply (X.act i k _ _ ht) (SimplexCategory.δ b).op y
    have eq : (X.ob i).val.δ b ((X.ob i).val.σ 0 x) = x := by
      fin_cases b
      · exact δ_comp_σ_self_apply 0 x
      · exact δ_comp_σ_succ_apply 0 x
    refine w.symm.trans ?_
    exact congrArg (fun u => (X.act i k _ _ ht).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.δ b),u)) eq
  have ls : (X.ob k).val.δ 1 e = direct X l x := by
    rw [side]
    apply actAt X ht _ (directOK l)
    funext v
    have : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst v; rfl
  have rs : (X.ob k).val.δ 0 e = (X.act i k _ _ h).app _ (stdSimplex.objEquiv.symm a,x) := by
    rw [side]
    have g : Admissible i k (s ∘ a.toOrderHom) :=
      ⟨h.1.comp a.toOrderHom.monotone,fun v => h.2 _⟩
    have eq : t ∘ (SimplexCategory.δ 0).toOrderHom = s ∘ a.toOrderHom := by
      funext v
      have : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst v; rfl
    exact (actAt X ht _ g eq x).trans (actAt X h a g rfl x).symm
  let b := Edge.mk e ls rs
  have := (good_iff b).mp good
  exact ⟨asIso (homMk b)⟩

lemma direct_comp {q : Index n} (a : i ≤ k) (b : k ≤ q) (x : Vertex (X.ob i).val) :
    Same (direct X (a.trans b) x) (direct X b (direct X a x)) := by
  let r : Mot.Flag n ⦋0⦌ := fun _ => {i,k,q}
  have h : Admissible i q r := by
    refine ⟨monotone_const,fun _ => ⟨by simp [r],by simp [r],?_⟩⟩
    simp [r,Set.insert_subset_iff,a,b,a.trans b]
  have w := X.comp _ _ _ _ _ _ _ (directOK a) (directOK b) h
    (fun _ => by ext; simp [r,directFlag]; tauto) x
  unfold direct at *
  rw [← w]
  exact actDirect X h (𝟙 _) x

lemma edge_direct (f : ⦋1⦌ ⟶ n) (x : Vertex (X.ob (f.toOrderHom 0)).val) :
    (edgeFunctor (CoherentSimplex.restrict f X)).app _ x =
    direct X (f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) x := by
  let s : Mot.Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
  have hs : Admissible 0 1 s := by
    refine ⟨monotone_const,fun t => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
    intro v _
    exact ⟨Fin.zero_le _,Fin.le_last _⟩
  have E : imageFlag f s = directFlag (f.toOrderHom 0) (f.toOrderHom 1) := by
    funext t; ext y
    constructor
    · rintro ⟨v,_,rfl⟩
      change Fin 2 at v
      fin_cases v <;> simp [directFlag]
    · rintro (rfl|h)
      · exact ⟨0,Set.mem_univ _,rfl⟩
      · exact ⟨1,Set.mem_univ _,(Set.mem_singleton_iff.mp h).symm⟩
  have w : X.act _ _ _ _ (admissible_image f hs) =
      X.act _ _ _ _ (directOK (f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))) := by
    congr 1
  have z : (SSet.const (X := (X.ob (f.toOrderHom 0)).val) (stdSimplex.const 0 0 _)).app _ x =
      stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply stdSimplex.objEquiv.injective
    ext v; apply congrArg Fin.val; exact Subsingleton.elim (α := Fin 1) _ _
  unfold direct
  rw [← w]
  unfold run
  rw [← z]
  rfl
end

section
variable {x y z : Vertex Categories.{u}}

def move (a : Edge x y) := alongEdge (𝟙 Categories) a

lemma move_comp {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (t : a.CompStruct b c) (v : Vertex (underlying x)) :
    Same ((move c).app _ v) ((move b).app _ ((move a).app _ v)) := by
  obtain ⟨a,ha,ha'⟩ := a
  obtain ⟨b,hb,hb'⟩ := b
  obtain ⟨c,hc,hc'⟩ := c
  obtain ⟨T,r,s,t⟩ := t
  change _ = a at r; change _ = b at s; change _ = c at t
  subst a b c x y z
  let X : CS.{u} ⦋2⦌ := T
  change Same ((edgeFunctor (CoherentSimplex.restrict (SimplexCategory.δ 1) X)).app _ v)
    ((edgeFunctor (CoherentSimplex.restrict (SimplexCategory.δ 0) X)).app _
      ((edgeFunctor (CoherentSimplex.restrict (SimplexCategory.δ 2) X)).app _ v))
  erw [edge_direct,edge_direct,edge_direct]
  exact direct_comp X (i := 0) (k := 1) (q := 2) (by decide) (by decide) v

lemma move_id (v : Vertex (underlying x)) : (move (Edge.id x)).app _ v = v := by
  change (edgeFunctor (CoherentSimplex.restrict (SimplexCategory.σ 0) x)).app _ v = _
  erw [edge_direct]
  exact x.unit 0 _ _ (directOK le_rfl) (MotMappingCore.LongHom.singletonFlag (directOK le_rfl)) v
end
section
variable {K : SSet.{u+1}} (F : K ⟶ Categories.{u})
    (Q : Vertex K → ∀ A : Cat.{u}, Vertex A.val → Prop)

def predCuts (x : Vertex K) (A : Cat.{u}) := fullCut A (Q x A)

def Selected (x : Vertex K) : Vertex (underlying (F.app _ x)) → Prop :=
  Q x ((cell F x).ob 0)

def Closed : Prop := ∀ x A v w, Q x A v → Same v w → Q x A w

def Preserved : Prop := ∀ {x y : Vertex K} (e : Edge x y) v,
  Selected F Q x v → Selected F Q y ((alongEdge F e).app _ v)

lemma pred_transport {x y : Vertex K} {A B : Cat.{u}} (l : x = y) (h : A = B)
    (v : Vertex A.val) (p : Q x A v) :
    Q y B ((eqToHom (congrArg Subtype.val h)).app _ v) := by
  subst B y; exact p

lemma edge_pred (hp : Preserved F Q) {x y : Vertex K} (e : Edge x y)
    (a : CS.{u} ⦋1⦌) (w : cell F e.edge = a) (v : Vertex (a.ob 0).val)
    (h : Q x (a.ob 0) v) : Q y (a.ob 1) ((edgeFunctor a).app _ v) := by
  subst a
  have l : (cell F e.edge).ob 0 = (cell F x).ob 0 :=
    congrArg (fun z => z.ob 0) (e.map F).src_eq
  have r : (cell F e.edge).ob 1 = (cell F y).ob 0 :=
    congrArg (fun z => z.ob 0) (e.map F).tgt_eq
  have H := pred_transport Q rfl r.symm _ (hp e _ (pred_transport Q rfl l v h))
  let a := congrArg Subtype.val l
  let b := congrArg Subtype.val r
  change Q y _ ((eqToHom a ≫ (eqToHom a.symm ≫ edgeFunctor _ ≫ eqToHom b) ≫
    eqToHom b.symm).app _ v) at H
  erw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,
    ← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp] at H
  exact H

lemma direct_pred (hp : Preserved F Q) {n : SimplexCategory} (z : K.obj (op n))
    (i k : Index n) (l : i ≤ k) (v : Vertex ((cell F z).ob i).val)
    (h : Q (corner z i) ((cell F z).ob i) v) :
    Q (corner z k) ((cell F z).ob k) (direct (cell F z) l v) := by
  let a : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe i k l
  let e : Edge (corner z i) (corner z k) := Edge.mk (K.map a.op z)
    (by
      unfold SimplicialObject.δ corner
      rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
      have w : a.op ≫ (SimplexCategory.δ 1).op = (SimplexCategory.const ⦋0⦌ n i).op := by
        apply Quiver.Hom.unop_inj; ext t; fin_cases t; rfl
      rw [w])
    (by
      unfold SimplicialObject.δ corner
      rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
      have w : a.op ≫ (SimplexCategory.δ 0).op = (SimplexCategory.const ⦋0⦌ n k).op := by
        apply Quiver.Hom.unop_inj; ext t; fin_cases t; rfl
      rw [w])
  have H := edge_pred F Q hp e (CoherentSimplex.restrict a (cell F z))
    (NatTrans.naturality_apply F a.op z) v h
  erw [edge_direct] at H
  exact H

lemma stable_pred (hc : Closed Q) (hp : Preserved F Q) : StableCuts F (predCuts Q) := by
  intro n z i k m s h t x
  obtain ⟨a,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  have hx : Q (corner z i) ((cell F z).ob i) x.val := onPart x
  have H := hc _ _ _ _ (direct_pred F Q hp z i k ((h.2 0).2.2 (h.2 0).1).2 x.val hx)
    (actDirect (cell F z) h a x.val)
  refine ⟨⟨_,?_⟩,rfl⟩
  intro b
  have w : b = 𝟙 _ := by
    apply Quiver.Hom.unop_inj; ext v; apply congrArg Fin.val; exact Subsingleton.elim (α := Fin 1) _ _
  rw [w,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]; exact H
end

section
abbrev Ar (r : ℕ) : PointedArity.{u} := ⟨r⟩
variable (F : SymmetricMonoidal.{u}) {n m r : ℕ}

def opMap (a : Ar.{u+1} n ⟶ Ar m) : value F.val n ⟶ value F.val m :=
  alongEdge F.val (nerve.edgeMk a)

lemma opComp (a : Ar.{u+1} n ⟶ Ar m) (b : Ar.{u+1} m ⟶ Ar r)
    (c : Ar.{u+1} n ⟶ Ar r) (w : a ≫ b = c) (x : Vertex (value F.val n)) :
    Same ((opMap F c).app _ x) ((opMap F b).app _ ((opMap F a).app _ x)) :=
  move_comp (((nerve.nonempty_compStruct_iff _ _ _).mpr w).some.map F.val) x

lemma opId (x : Vertex (value F.val n)) : (opMap F (𝟙 (Ar n))).app _ x = x := by
  unfold opMap
  rw [nerve.edgeMk_id]
  have h := congrArg (fun e => (move e).app _ x) (Edge.map_id (nerveEquiv.symm (Ar n)) F.val)
  exact h.trans (move_id x)

lemma zeroSame (x y : Vertex (value F.val 0)) : Same x y := by
  obtain ⟨g,l,_⟩ := F.property 0
  have e : (segalMap F.val 0).app _ x = (segalMap F.val 0).app _ y :=
    funext fun i => Fin.elim0 i
  have w : Same (g.app _ ((segalMap F.val 0).app _ x)) y := by
    rw [e]; exact atVertexIso l y
  exact (atVertexIso l x).symm.trans w

def foldTwo : Ar.{u} 2 ⟶ Ar 1 := fun _ => some 0
def emptyOp (r : ℕ) : Ar.{u} r ⟶ Ar 1 := fun _ => none

lemma emptySame (x : Vertex (value F.val n)) (y : Vertex (value F.val m)) :
    Same ((opMap F (emptyOp n)).app _ x) ((opMap F (emptyOp m)).app _ y) := by
  let a (r : ℕ) : Ar.{u+1} r ⟶ Ar 0 := fun _ => none
  exact (opComp F (a n) (emptyOp 0) _ rfl x).trans
    (((zeroSame F ((opMap F (a n)).app _ x) ((opMap F (a m)).app _ y)).map
      (opMap F (emptyOp 0))).trans (opComp F (a m) (emptyOp 0) _ rfl y).symm)

variable (P : Vertex (value F.val 1) → Prop)
def TuplePred (r : ℕ) (v : Vertex (value F.val r)) :=
  ∀ i, P ((Mot.projection F.val r i).app _ v)

def UnaryStable : Prop :=
  ∀ r (a : Ar.{u+1} r ⟶ Ar 1) (x : Vertex (value F.val r)),
    TuplePred F P r x → P ((opMap F a).app _ x)

lemma stableOfBinary
    (congrP : ∀ {x y}, Same x y → P x → P y)
    (unit : ∀ r (x : Vertex (value F.val r)), P ((opMap F (emptyOp r)).app _ x))
    (binary : ∀ x, TuplePred F P 2 x → P ((opMap F foldTwo).app _ x)) :
    UnaryStable F P := by
  classical
  intro r a x hx
  let sub (s : Finset (Fin r)) : Ar.{u+1} r ⟶ Ar 1 :=
    fun i => if i ∈ s then some 0 else none
  have aux (s : Finset (Fin r)) : P ((opMap F (sub s)).app _ x) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : sub ∅ = emptyOp r := by funext i; simp [sub,emptyOp]
      rw [e]; exact unit r x
    | @insert i s hi ih =>
      let b : Ar.{u+1} r ⟶ Ar 2 := fun j =>
        if j = i then some 0 else if j ∈ s then some 1 else none
      have v : b ≫ foldTwo = sub (insert i s) := by
        funext j
        change (b j).bind _ = _
        by_cases e : j = i <;> by_cases f : j ∈ s <;> simp [b,sub,foldTwo,e,f]
      refine congrP (opComp F b foldTwo _ v x).symm (binary _ ?_)
      intro k
      fin_cases k
      · refine congrP (opComp F b (inert 2 0) (inert r i) ?_ x) (hx i)
        funext j
        change (b j).bind _ = _
        by_cases e : j = i <;> by_cases f : j ∈ s <;> simp [b,inert,e,f]
      · refine congrP (opComp F b (inert 2 1) (sub s) ?_ x) ih
        funext j
        change (b j).bind _ = _
        by_cases e : j = i
        · subst j; simp [b,inert,sub,hi]
        · by_cases f : j ∈ s <;> simp [b,inert,sub,e,f]
  have w : a = sub (Finset.univ.filter (fun i => a i = some 0)) := by
    funext i
    simp only [sub,Finset.mem_filter,Finset.mem_univ,true_and]
    cases a i with
    | none => simp
    | some k =>
      have e : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [e]; simp
  rw [w]; exact aux _

def tupleQ (z : Vertex (nerve PointedArity.{u+1})) (A : Cat.{u}) (x : Vertex A.val) : Prop :=
  ∀ r, z = ar r → ∀ h : A.val = value F.val r, TuplePred F P r ((eqToHom h).app _ x)

lemma tupleQ_closed (hp : ∀ {x y}, Same x y → P x → P y) : Closed (tupleQ F P) := by
  intro z A x y hx h r e w i
  exact hp ((h.map (eqToHom w)).map (Mot.projection _ _ _)) (hx r e w i)

lemma selected_iff (x : Vertex (value F.val r)) :
    Selected F.val (tupleQ F P) (ar r) x ↔ TuplePred F P r x := by
  constructor
  · intro h; exact h r rfl rfl
  · intro h t e w
    have E : r = t := congrArg PointedArity.size (nerveEquiv.symm.injective e)
    subst t
    exact h

lemma tupleQ_preserved (hp : ∀ {x y}, Same x y → P x → P y)
    (ha : UnaryStable F P) : Preserved F.val (tupleQ F P) := by
  intro x y e v h
  obtain ⟨⟨r⟩,rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨⟨t⟩,rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨a,rfl⟩ := nerve.edgeMk_surjective e
  apply (selected_iff F P (r := t) _).mpr
  intro i
  exact hp (opComp F a (inert t i) _ rfl v) (ha r _ v ((selected_iff F P (r := r) v).mp h))

abbrev familyCuts := predCuts (tupleQ F P)

variable (p : StableCuts F.val (familyCuts F P))
include p in
lemma range_node (x : Vertex (value F.val r)) :
    x ∈ Set.range ((node F.val (familyCuts F P) p (ar r)).inc.app _) ↔
    TuplePred F P r x := by
  rw [← selected_iff]
  let D := endpoint F.val (familyCuts F P) (ar r)
  let e := diagramValue F.val (familyCuts F P) p (ar r)
  constructor
  · rintro ⟨y,rfl⟩
    exact onPart ((eqToHom e).app _ y)
  · intro hx
    have hm : x ∈ (fullPart _ (Selected F.val (tupleQ F P) (ar r))).obj _ := by
      intro b
      have w : b = 𝟙 _ := by
        apply Quiver.Hom.unop_inj; ext i; apply congrArg Fin.val
        exact Subsingleton.elim (α := Fin 1) _ _
      rw [w,CategoryTheory.Functor.map_id]; exact hx
    let y : Vertex D.sub.val := ⟨x,hm⟩
    refine ⟨(eqToHom e.symm).app _ y,?_⟩
    change D.inc.app _ (((eqToHom e.symm ≫ eqToHom e)).app _ y) = _
    rw [eqToHom_trans,eqToHom_refl]; rfl

lemma one_iff (x : Vertex (value F.val 1)) : TuplePred F P 1 x ↔ P x := by
  have e : inert.{u+1} 1 0 = 𝟙 (Ar 1) := by
    funext i
    have : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst i; rfl
  have w (i : Fin 1) : (Mot.projection F.val 1 i).app _ x = x := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    change (opMap F (inert 1 0)).app _ x = x
    rw [e,opId]
  exact ⟨fun h => w 0 ▸ h 0,fun h i => by rw [w]; exact h⟩

include p in
lemma detects_tuple (hp : ∀ {x y}, Same x y → P x → P y) :
    Detects F (familyCuts F P) p := by
  intro r x h
  apply (range_node F P p x).mpr
  intro i
  obtain ⟨y,hy⟩ := h i
  exact hp hy.symm ((one_iff F P _).mp ((range_node F P p (r := 1) _).mp ⟨y,rfl⟩))
end

open Mot.MappingUniversal Mot.CompactSmash Mot.Pointed Mot.CompactInclusion
section
variable {C : SSet.{u+1}} (F : SymmetricMonoidal.{u+1}) (e : value F.val 1 ⟶ C)
    (sm : C ⊗ C ⟶ C)

def TensorLaw := NaturallyEquivalent (foldMap F.val ≫ e)
    (lift (Mot.projection F.val 2 0 ≫ e) (Mot.projection F.val 2 1 ≫ e) ≫ sm)

lemma binaryValue (t : TensorLaw F e sm) (x : Vertex (value F.val 2)) :
    Same (e.app _ ((opMap F foldTwo).app _ x))
      (sm.app _ (e.app _ ((opMap F (inert 2 0)).app _ x),
        e.app _ ((opMap F (inert 2 1)).app _ x))) := atVertexIso t x

/-- Pair the given unit with an empty input. Folding gives the original unit, while the unit law gives the value of the empty operation. -/
lemma emptyUnit (he : CategoricalEquivalence e) (t : TensorLaw F e sm)
    (z : Vertex C) (hz : UnitObject sm z) (n : ℕ) (x : Vertex (value F.val n)) :
    Same (e.app _ ((opMap F (emptyOp n)).app _ x)) z := by
  obtain ⟨g,_,r⟩ := he
  let y := g.app _ z
  have hy : Same (e.app _ y) z := atVertexIso r z
  let b : Ar.{u+2} 1 ⟶ Ar 2 := fun _ => some 0
  let w := (opMap F b).app _ y
  let l := e.app _ ((opMap F (inert 2 0)).app _ w)
  let q := e.app _ ((opMap F (inert 2 1)).app _ w)
  have L : Same l z := by
    have a := opComp F b (inert 2 0) (𝟙 _) (by
      funext i; change Fin 1 at i; fin_cases i; rfl) y
    rw [opId] at a
    exact (a.symm.map e).trans hy
  have R : Same (e.app _ ((opMap F (emptyOp n)).app _ x)) q :=
    ((emptySame F x y).trans (opComp F b (inert 2 1) (emptyOp 1) rfl y)).map e
  have Z : Same (e.app _ ((opMap F foldTwo).app _ w)) z := by
    have a := opComp F b foldTwo (𝟙 _) (by
      funext i; change Fin 1 at i; fin_cases i; rfl) y
    rw [opId] at a
    exact (a.symm.map e).trans hy
  have U : Same (sm.app _ (z,q)) q := by
    have a := atVertexIso hz.1 q
    change Same (sm.app _ ((SSet.const (X := C) z).app _ q,q)) q at a
    rw [constVertex] at a
    exact a
  have W : Same (sm.app _ (l,q)) (sm.app _ (z,q)) := by
    have a := L.map (lift (𝟙 C) (SSet.const q) ≫ sm)
    change Same (sm.app _ (l,(SSet.const (X := C) q).app _ l))
      (sm.app _ (z,(SSet.const (X := C) q).app _ z)) at a
    rw [constVertex,constVertex] at a
    exact a
  exact R.trans (U.symm.trans (W.symm.trans ((binaryValue F e sm t w).symm.trans Z)))

end

/-- Apply the construction to tuples whose coordinates become compact under the given equivalence. -/
lemma assemble (invC : ∀ {C : SSet.{u+1}} [C.Quasicategory] {x y : Vertex C},
    Same x y → Compact.{u+1,u} x → Compact.{u+1,u} y) :
    Mot.CompactInclusion.Expected.inclusion.{u} := by
  intro k _ M p h F e he t
  let C := category p
  have hc : C.Quasicategory := p.presentable.1.choose_spec.1
  let Y : Cat.{u+1} := ⟨C,hc⟩
  let Q := @Compact.{u+1,u} C
  let P : Vertex (value F.val 1) → Prop := fun x => Q (e.app _ x)
  have hp {x y} (w : Same x y) (hx : P x) : P y := invC (w.map e) hx
  have ha : UnaryStable F P := by
    apply stableOfBinary F P hp
    · obtain ⟨z,hz,hk⟩ := h.unit
      exact fun r x => invC (emptyUnit F e p.sm he t z hz r x).symm hk
    · exact fun x hx => invC (binaryValue F e p.sm t x).symm (h.smash _ (hx 0) _ (hx 1))
  let d := familyCuts F P
  have s : StableCuts F.val d :=
    stable_pred F.val _ (tupleQ_closed F P hp) (tupleQ_preserved F P hp ha)
  have l := detects_tuple F P s hp
  let B := restricted F d s l
  let i := inclusionMap F.val d s
  let R := node F.val d s (ar 1)
  let a := R.inc
  have mem (x : Vertex (value F.val 1)) : x ∈ Set.range (a.app _) ↔ P x :=
    (range_node F P s (r := 1) x).trans (one_iff F P x)
  let b := intoPart (P := Q) (a ≫ e) (fun y => (mem _).mp ⟨y,rfl⟩)
  have hb : CategoricalEquivalence b := by
    apply restrictEquiv R (fullCut Y Q) e he b rfl
    intro x y w
    exact (mem x).mpr (invC w.symm (onPart y))
  exact ⟨B,i,a,b,restricted_eval F d s l,hb,⟨Iso.refl _⟩⟩


open Mot.MappingUniversal MotMappingCore MotMappingPointwise MotYonedaFree.Transport
open MotYonedaFree.Restriction MonoidalClosed
open MotMappingPointwise.Border MotMappingCore.Pointwise.Comparison
section
variable {C : SSet.{u}} [C.Quasicategory] {x y : Vertex C}

lemma invertibleOfEdge (a : Edge x y) (ha : Good a.edge) :
    Invertible x y (Named (SSet.yonedaEquiv.symm a.edge)) := by
  let b := Named (SSet.yonedaEquiv.symm a.edge)
  have e : readSimplex (SSet.const (X := pt) b) = a.edge := by
    change SSet.yonedaEquiv (unname (Named _)) = _
    rw [unnameNamed,Equiv.apply_symm_apply]
  have side (i : Fin 2) : C.δ i.rev a.edge = (evalAt C 1 i).app _ b := by
    have w := readEnd (SSet.const (X := pt) b) _ i (SSet.const_comp b (evalAt C 1 i))
    rw [e] at w
    exact w
  constructor
  · intro T
    rw [SSet.const_comp]
    exact congrArg SSet.const ((side 0).symm.trans a.src_eq)
  · intro T
    rw [SSet.const_comp]
    exact congrArg SSet.const ((side 1).symm.trans a.tgt_eq)
  · intro T
    have w := readGood (SSet.const (X := pt) b) (e.symm ▸ ha) T
    rwa [SSet.comp_const] at w

lemma invertibleId (x : Vertex C) : Invertible x x (frozen Δ[1] x) := by
  have e := invertibleOfEdge (Edge.id x) (goodConstant C x)
  have w : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    change SSet.yonedaEquiv.symm (C.σ 0 x) = _
    rw [← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,SSet.comp_const]
  rw [w] at e
  unfold frozen; rw [diagonalNamed]; exact e

lemma universalOfEdge (a : Edge x y) (ha : Good a.edge) :
    UniversalElement (𝟙 C) x (Named (SSet.yonedaEquiv.symm a.edge)) y := by
  let b := Named (SSet.yonedaEquiv.symm a.edge)
  have hb := invertibleOfEdge a ha
  intro z
  let d := forgetEndpoints y z
  have s : d ≫ src C = SSet.const y := (Mot.MappingUniversal.mem (𝟙 (mappingSpace y z))).1
  have t : d ≫ tgt C = SSet.const z := (Mot.MappingUniversal.mem (𝟙 (mappingSpace y z))).2
  obtain ⟨T,l,r⟩ := Comparison.compose (SSet.const b) d ((hb.tgt_eq _).trans s.symm)
  let f := restrictTo (T ≫ edgeRestriction _ 1) (x := x) (y := z)
    (by rw [(faceEnds T).1,l]; exact hb.src_eq _)
    (by rw [(faceEnds T).2.1,r,t])
  refine ⟨f,T,?_,l,?_,rfl⟩
  · let g := f ≫ forgetEndpoints _ _
    have k : g ≫ tgt C = SSet.const z := (Mot.MappingUniversal.mem f).2
    exact weakOfBridge hb (invertibleId z) f
      ⟨T,MappingUniversal.deg 1 g,l,r,degId 1 g 2 (by decide),Contraction.deg1 g z k,
        (degId 1 g 1 (by decide)).symm⟩
  · rw [act,CategoryTheory.Functor.map_id,Category.comp_id]; exact r
end

/-- An equivalence out of a compact object is universal for the identity
functor. The induced comparison on mapping spaces is precomposition. -/
lemma compactInvariant {C : SSet.{u+1}} [C.Quasicategory] {x y : Vertex C}
    (h : Same x y) (hx : Compact.{u+1,u} x) : Compact.{u+1,u} y := by
  obtain ⟨a,ha⟩ := representative h.some.hom
  have hi : Good a.edge := (good_iff a).mpr (by
    rw [ha]; exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩)
  refine MotCompact.compactOfUniversal (𝟙 C) y x _ (universalOfEdge a hi) ?_ hx
  intro J _ _ f c hc
  refine ⟨c,⟨rfl,?_⟩,hc⟩
  rw [(ihom J).map_id,(ihom Δ[1]).map_id]
  rfl

theorem inclusion_conditional : Mot.CompactInclusion.Expected.inclusion.{u} :=
  assemble (fun h => compactInvariant h)

end GeoVolumeTwo.MotExtensionCompactInclusion

universe v8_closure_3041ebef60c80efe_u0
theorem _root_.«GeoVolumeTwo».«MotExtensionCompactInclusion».«inclusion» : _root_.«GeoVolumeTwo».«Mot».«CompactInclusion».«Expected».«inclusion».{v8_closure_3041ebef60c80efe_u0} :=
  @_root_.«GeoVolumeTwo».«MotExtensionCompactInclusion».«inclusion_conditional».{v8_closure_3041ebef60c80efe_u0}
