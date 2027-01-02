import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarGeometry
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.Bar
open CategoryTheory KTheoryFoundations.TopologyModelSpec
open KTheoryFoundations.GroupCompletionHomologySpec LinearizeSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Opposite
open scoped Simplicial Classical
def edges (D : Simp) (n m : SimplexCategory) :
    (rows D).obj (op n,op m) ≃ (CircleEdge n → D.obj (op m)) :=
  by
    have : Finite (pts (op n)) := (circle.obj (op n)).property
    exact Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr (cutEquiv n).symm (Equiv.refl _))

lemma edge_vertical (D : Simp) (n m l : SimplexCategory) (g : m ⟶ l)
    (x : (rows D).obj (op n,op l)) (a : CircleEdge n) :
    edges D n m ((rows D).map (𝟙 (op n), g.op) x) a =
      D.map g.op (edges D n l x a) := by
  let F := action (opMap (𝟙 (op n))) (D.map g.op).hom.toAddMonoidHom
  let G : SumAt (D.obj (op l)) (pts (op n)).point →+
      SumAt (D.obj (op m)) (pts (op n)).point :=
    Finsupp.mapRange.addMonoidHom (D.map g.op).hom.toAddMonoidHom
  have eq : F = G := by
    apply ext_symbols
    intro u b
    unfold F
    rw [on_symbol,opMap,circle.map_id]
    change symbol _ _ u _ = _
    by_cases h : u = (pts (op n)).point
    · subst u; simp [symbol]
    · rw [symbol,dite_eq_right h,symbol,dite_eq_right h]
      exact (Finsupp.mapRange_single (hf := map_zero (D.map g.op).hom.toAddMonoidHom)).symm
  change F x (cutEquiv n a) = _
  rw [eq]
  rfl


lemma edge_horizontal (D : Simp) {n m : SimplexCategory} (l : SimplexCategory)
    (f : m ⟶ n) (a : CircleEdge n) (b : CircleEdge m) (u : D.obj (op l)) :
    edges D m l ((rows D).map ((f.op, 𝟙 (op l)) : (op n,op l) ⟶ (op m,op l))
      (symbol (D.obj (op l)) (pts (op n)).point (some a) u)) b =
      if (opMap f.op).toFun (some a) = some b then u else 0 := by
  classical
  let v := (opMap f.op).toFun (some a)
  change (action (opMap f.op) (D.map (𝟙 (op l))).hom.toAddMonoidHom
    (symbol (D.obj (op l)) (pts (op n)).point (some a) u)) (cutEquiv m b) = _
  rw [on_symbol,D.map_id]
  change symbol (D.obj (op l)) (pts (op m)).point v u (cutEquiv m b) =
    if v = some b then u else 0
  by_cases h : v = (pts (op m)).point
  · rw [symbol,dite_eq_left h,ite_eq_right (fun e => (cutEquiv m b).property (e.symm.trans h))]
    rfl
  · rw [symbol,dite_eq_right h]
    change Finsupp.single (⟨v,h⟩ : {x // x ≠ (pts (op m)).point}) u (cutEquiv m b) = _
    rw [Finsupp.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl


local instance (n : SimplexCategory) : Fintype (CircleEdge n) := Fintype.ofFinite _

theorem horizontal (D : Simp) {n m : SimplexCategory} (l : SimplexCategory)
    (f : m ⟶ n) (x : (rows D).obj (op n,op l)) (b : CircleEdge m) :
    edges D m l ((rows D).map (f.op, 𝟙 (op l)) x) b =
      ∑ a : CircleEdge n, if (opMap f.op).toFun (some a) = some b
        then edges D n l x a else 0 := by
  let y : SumAt (D.obj (op l)) (pts (op n)).point := x
  let t (a : CircleEdge n) := symbol (D.obj (op l)) (pts (op n)).point (some a) (edges D n l x a)
  have hy : y = ∑ a, t a := by
    ext i
    obtain ⟨a,rfl⟩ := (cutEquiv n).surjective i
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single a]
    · have h := (cutEquiv n a).property
      change y (cutEquiv n a) =
        symbol (D.obj (op l)) (pts (op n)).point (cutEquiv n a).val
          (y (cutEquiv n a)) (cutEquiv n a)
      rw [symbol,dite_eq_right h]
      exact (Finsupp.single_eq_same).symm
    · intro c _ h
      unfold t
      rw [symbol,dite_eq_right (show some c ≠ (pts (op n)).point from (cutEquiv n c).property)]
      exact Finsupp.single_eq_of_ne (fun e => h.symm ((cutEquiv n).injective e))
    · simp
  let F := action (opMap f.op) (D.map (𝟙 (op l))).hom.toAddMonoidHom
  change F y (cutEquiv m b) = _
  rw [hy,map_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun a _ => edge_horizontal D l f a b (edges D n l x a)

end IndexGeometry.TOP05.UniversalOddUpperBound.Bar

namespace IndexGeometry.TOP05.UniversalOddUpperBound.Bar
open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open KTheoryFoundations.GroupCompletionHomologySpec
open scoped Simplicial Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {T : SSet.{0}} (x : T _⦋0⦌) {i j : SimplexCategoryᵒᵖ}

def base (i : SimplexCategoryᵒᵖ) := T.map (i.unop.const ⦋0⦌ 0).op x

lemma map_base (f : i ⟶ j) : T.map f (base x i) = base x j := by
  unfold base
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

abbrev Labels (i : SimplexCategoryᵒᵖ) :=
  CircleEdge i.unop × {t : T.obj i // t ≠ base x i}

def crush (a : i.unop ⟶ ⦋1⦌) (t : T.obj i) : Option (Labels x i) :=
  if h : Function.Surjective a.toOrderHom then
    if h' : t = base x i then none else some (⟨a,h⟩,⟨t,h'⟩)
  else none

def transport (f : i ⟶ j) : Option (Labels x i) → Option (Labels x j) := fun a => match a with
  | none => none
  | some (a,t) => crush x (f.unop ≫ a.val) (T.map f t.val)

lemma transport_crush (f : i ⟶ j) (a : i.unop ⟶ ⦋1⦌) (t : T.obj i) :
    transport x f (crush x a t) = crush x (f.unop ≫ a) (T.map f t) := by
  by_cases ha : Function.Surjective a.toOrderHom
  · by_cases h : t = base x i
    · subst t; simp [crush,transport,map_base]
    · rw [crush,dite_eq_left ha,dite_eq_right h]; rfl
  · have he : ¬Function.Surjective (f.unop ≫ a).toOrderHom := fun h =>
      ha (Function.Surjective.of_comp (g := f.unop.toOrderHom) h)
    rw [crush,dite_eq_right ha,crush,dite_eq_right he]; rfl

/-- The reduced simplicial suspension, with a single basepoint in each degree. -/
def reduced : SSet.{0} where
  obj i := Option (Labels x i)
  map f := ↾(transport x f)
  map_id i := by
    apply ConcreteCategory.hom_ext
    rintro (_|⟨a,t⟩)
    · rfl
    change crush x ((𝟙 i).unop ≫ a.val) (T.map (𝟙 i) t.val) = some (a,t)
    simp [crush,a.property,t.property]
  map_comp {i j k} f g := by
    apply ConcreteCategory.hom_ext
    rintro (_|⟨a,t⟩)
    · rfl
    change crush x ((f ≫ g).unop ≫ a.val) (T.map (f ≫ g) t.val) =
      transport x g (crush x (f.unop ≫ a.val) (T.map f t.val))
    rw [transport_crush,unop_comp,Category.assoc,T.map_comp]
    rfl

def point : (Δ[0] : SSet.{0}) ⟶ reduced x where
  app i := ↾fun _ => (none : Option (Labels x i))
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

def collapse : T ⊗ Δ[1] ⟶ reduced x where
  app i := ↾fun a => crush x (SSet.stdSimplex.objEquiv.{0} a.2) a.1
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t,a⟩
    exact (transport_crush x f (SSet.stdSimplex.objEquiv.{0} a) t).symm

lemma onto (i : SimplexCategoryᵒᵖ) : Function.Surjective ((collapse x).app i) := by
  rintro (_|⟨a,t⟩)
  · refine ⟨(base x i,SSet.stdSimplex.objEquiv.{0}.symm (i.unop.const ⦋1⦌ 0)),?_⟩
    change crush x _ (base x i) = none
    simp [crush]
  · refine ⟨(t.val,SSet.stdSimplex.objEquiv.{0}.symm a.val),?_⟩
    change crush x (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm a.val)) t.val = some (a,t)
    simp [crush,a.property,t.property]

abbrev endpoint (j : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm j

def face (T : SSet.{0}) (j : Fin 2) : T ⟶ T ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 T) (SSet.const (endpoint j))

def side : (Δ[1] : SSet.{0}) ⟶ T ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _)

def origin : (reduced x) _⦋0⦌ := none

lemma base_none (i : SimplexCategoryᵒᵖ) : base (origin x) i = (none : Option (Labels x i)) := rfl

lemma face_zero (j : Fin 2) :
    face T j ≫ collapse x = SSet.const (origin x) := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro t
  change crush x (i.unop.const ⦋1⦌ j) t = none
  rw [crush,dite_eq_right]
  intro h
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  exact (by decide : (0 : Fin 2) ≠ 1) ((show j = 0 from ha).symm.trans hb)

lemma side_zero : side x ≫ collapse x = SSet.const (origin x) := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro t
  change crush x (SSet.stdSimplex.objEquiv.{0} t) (base x i) = none
  simp [crush]

lemma constant_of_not_surj (a : i.unop ⟶ ⦋1⦌) (h : ¬Function.Surjective a.toOrderHom) :
    ∃ j : Fin 2, a = i.unop.const ⦋1⦌ j := by
  obtain ⟨k,hk⟩ := not_forall.mp h
  refine ⟨a.toOrderHom 0,?_⟩
  ext b : 3
  have h₁ : a.toOrderHom b ≠ k := fun e => hk ⟨b,e⟩
  have h₂ : a.toOrderHom 0 ≠ k := fun e => hk ⟨0,e⟩
  change a.toOrderHom b = a.toOrderHom 0
  have : ⦋1⦌.len = 1 := rfl
  omega

lemma descend {Z : SSet.{0}} (g : T ⊗ Δ[1] ⟶ Z) (z : Z _⦋0⦌)
    (h₁ : ∀ j, face T j ≫ g = SSet.const z)
    (h₂ : side x ≫ g = SSet.const z) :
    ∃ h : reduced x ⟶ Z, collapse x ≫ h = g := by
  let r (i) := Function.surjInv (onto x i)
  let H (i) (y : (reduced x).obj i) := g.app i (r i y)
  have e (i) (w : (T ⊗ Δ[1]).obj i) : H i ((collapse x).app i w) = g.app i w := by
    have hn (u : (T ⊗ Δ[1]).obj i) (hu : (collapse x).app i u = (none : Option (Labels x i))) :
        g.app i u = base z i := by
      obtain ⟨t,a⟩ := u
      change crush x (SSet.stdSimplex.objEquiv.{0} a) t = none at hu
      rw [crush] at hu
      split at hu
      · split at hu
        · rename_i he
          subst t
          exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ i) a
        · contradiction
      · rename_i he
        obtain ⟨j,hj⟩ := constant_of_not_surj _ he
        have ha : a = SSet.stdSimplex.objEquiv.{0}.symm (i.unop.const ⦋1⦌ j) :=
          SSet.stdSimplex.objEquiv.injective (hj.trans (Equiv.apply_symm_apply _ _).symm)
        subst a
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ j) i) t
    let u := r i ((collapse x).app i w)
    have hu : (collapse x).app i u = (collapse x).app i w :=
      Function.rightInverse_surjInv (onto x i) _
    change g.app i u = _
    by_cases h : (collapse x).app i w = (none : Option (Labels x i))
    · exact (hn u (hu.trans h)).trans (hn w h).symm
    apply congrArg (g.app i)
    have inj (v : (T ⊗ Δ[1]).obj i) (a : CircleEdge i.unop)
        (t : {t : T.obj i // t ≠ base x i}) (hv : (collapse x).app i v = some (a,t)) :
        v = (t.val,SSet.stdSimplex.objEquiv.{0}.symm a.val) := by
      obtain ⟨t',a'⟩ := v
      change crush x (SSet.stdSimplex.objEquiv.{0} a') t' = some (a,t) at hv
      rw [crush] at hv
      split_ifs at hv
      cases hv
      simp
    cases h' : (show Option (Labels x i) from (collapse x).app i w) with
    | none => exact (h h').elim
    | some a => exact (inj u _ _ (hu.trans h')).trans (inj w _ _ h').symm
  let h : reduced x ⟶ Z := {
    app i := ↾(H i)
    naturality := by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro y
      obtain ⟨v,rfl⟩ := onto x i y
      change H j ((reduced x).map f ((collapse x).app i v)) = Z.map f (H i _)
      rw [← ConcreteCategory.comp_apply,← (collapse x).naturality,ConcreteCategory.comp_apply,e,e]
      exact ConcreteCategory.congr_hom (g.naturality f) v }
  exact ⟨h, NatTrans.ext (funext fun i => by apply ConcreteCategory.hom_ext; exact e i)⟩

open KTheoryFoundations.Topology
open private realizationMap_const intervalVertex_zero intervalVertex_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private productInverse productInverseCurried productInverse_projection
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open JointGeometry.Spectra.Specs

abbrev R (X : SSet.{0}) := SSet.toTop.obj X

lemma onto_top : Function.Surjective (SSet.toTop.map (collapse x)) := by
  intro y
  obtain ⟨n,a,t,rfl⟩ := exists_simplexMap_eq (reduced x) y
  obtain ⟨b,rfl⟩ := onto x (op n) a
  exact ⟨simplexMap b t,ConcreteCategory.congr_hom (simplexMapNaturality (collapse x) b) t⟩

lemma descend_top (Z : TopCat.{0}) (f : R (T ⊗ Δ[1]) ⟶ Z) (z : Z)
    (h₁ : ∀ j t, f (SSet.toTop.map (face T j) t) = z)
    (h₂ : ∀ a, f (SSet.toTop.map (side x) a) = z) :
    ∃ g : R (reduced x) ⟶ Z, SSet.toTop.map (collapse x) ≫ g = f := by
  let c : R Δ[0] ⟶ Z := TopCat.ofHom (ContinuousMap.const _ z)
  let w := SSet.yonedaEquiv (sSetTopAdj.homEquiv Δ[0] Z c)
  have aux {Y : SSet.{0}} (u : Y ⟶ T ⊗ Δ[1]) (h : ∀ t, f (SSet.toTop.map u t) = z) :
      u ≫ sSetTopAdj.homEquiv _ _ f = SSet.const w := by
    let v : Y ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    have e : SSet.toTop.map u ≫ f = SSet.toTop.map v ≫ c := by
      apply ConcreteCategory.hom_ext
      exact h
    have hw : sSetTopAdj.homEquiv Δ[0] Z c = SSet.const w :=
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero w)
    rw [← sSetTopAdj.homEquiv_naturality_left,e,sSetTopAdj.homEquiv_naturality_left,hw,
      SSet.comp_const]
  obtain ⟨g,hg⟩ := descend x _ w (fun j => aux _ (h₁ j)) (aux _ h₂)
  refine ⟨(sSetTopAdj.homEquiv _ _).symm g,?_⟩
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left,Equiv.apply_symm_apply,hg]

abbrev intIso := SSet.stdSimplex.toTopObjIsoI.{0}

def cyl (T : SSet.{0}) : R (T ⊗ Δ[1]) ≃ₜ I × R T where
  toFun y := ((intIso.hom (SSet.toTop.map (snd T Δ[1]) y)).down,SSet.toTop.map (fst T Δ[1]) y)
  invFun p := productInverse (p.2,intIso.inv (ULift.up p.1))
  left_inv y := by
    change productInverse (SSet.toTop.map (fst T Δ[1]) y,
      intIso.inv (intIso.hom (SSet.toTop.map (snd T Δ[1]) y))) = y
    rw [Iso.hom_inv_id_apply]
    exact productInverse_projection T Δ[1] y
  right_inv p := by
    let e := (realizationProduct T Δ[1]).choose
    let z : R T × R Δ[1] := (p.2,intIso.inv (ULift.up p.1))
    have h := (realizationProduct T Δ[1]).choose_spec (e.inv z)
    have hz : (SSet.toTop.map (fst T Δ[1]) (e.inv z),
        SSet.toTop.map (snd T Δ[1]) (e.inv z)) = z := by
      exact Eq.trans h.symm (Iso.inv_hom_id_apply e z)
    have he : productInverse z = e.inv z := by
      exact (congrArg productInverse hz.symm).trans (productInverse_projection T Δ[1] (e.inv z))
    change ((intIso.hom (SSet.toTop.map (snd T Δ[1]) (productInverse z))).down,
      SSet.toTop.map (fst T Δ[1]) (productInverse z)) = p
    rw [he]
    exact (congrArg (fun u : R T × R Δ[1] => ((intIso.hom u.2).down,u.1)) hz).trans
      (by dsimp [z]; rw [Iso.inv_hom_id_apply])
  continuous_toFun := (continuous_uliftDown.comp (intIso.hom.hom.continuous.comp
    (SSet.toTop.map (snd T Δ[1])).hom.continuous)).prodMk (SSet.toTop.map (fst T Δ[1])).hom.continuous
  continuous_invFun := by
    let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{0})) :=
      (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
    have hc : Continuous (productInverse (X := T) (Y := Δ[1])) :=
      ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried T Δ[1])
    exact hc.comp (continuous_snd.prodMk
      (intIso.inv.hom.continuous.comp (continuous_uliftUp.comp continuous_fst)))

lemma real_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (u : R X) :
    SSet.toTop.map g (SSet.toTop.map f u) = SSet.toTop.map (f ≫ g) u := by
  rw [Functor.map_comp]; rfl

lemma cyl_face (j : Fin 2) (t : R T) :
    cyl T (SSet.toTop.map (face T j) t) = ((intIso.hom (vertex (endpoint j))).down,t) := by
  change ((intIso.hom (SSet.toTop.map (snd T Δ[1]) _)).down,SSet.toTop.map (fst T Δ[1]) _) = _
  rw [real_comp,real_comp,
    show face T j ≫ snd _ _ = SSet.const (endpoint j) by rfl,
    show face T j ≫ fst _ _ = 𝟙 T by rfl, CategoryTheory.Functor.map_id]
  exact congrArg (fun y => ((intIso.hom y).down,t)) (realizationMap_const (endpoint j) t)

lemma cyl_side (t : R Δ[1]) :
    cyl T (SSet.toTop.map (side x) t) = ((intIso.hom t).down,vertex x) := by
  change ((intIso.hom (SSet.toTop.map (snd T Δ[1]) _)).down,SSet.toTop.map (fst T Δ[1]) _) = _
  rw [real_comp,real_comp,
    show side x ≫ snd _ _ = 𝟙 Δ[1] by rfl,
    show side x ≫ fst _ _ = SSet.const x by rfl, CategoryTheory.Functor.map_id]
  exact congrArg (fun y => ((intIso.hom t).down,y)) (realizationMap_const x t)

def sourceSpace := based (R T) (vertex x)
def targetSpace := based (R (reduced x)) (vertex (origin x))

def parameter (j : Fin 2) : I := (intIso.hom (vertex (endpoint j))).down

lemma param_zero : parameter 0 = 0 := by
  unfold parameter endpoint
  rw [intervalVertex_zero, Iso.inv_hom_id_apply]
lemma param_one : parameter 1 = 1 := by
  unfold parameter endpoint
  rw [intervalVertex_one, Iso.inv_hom_id_apply]

lemma param_cases (j : Fin 2) : parameter j = 0 ∨ parameter j = 1 := by
  fin_cases j
  · exact Or.inl param_zero
  · exact Or.inr param_one

lemma suspension_model :
    ∃ e : R (reduced x) ≃ₜ suspension (sourceSpace x),
      e (vertex (origin x)) = (suspension (sourceSpace x)).point := by
  let X := sourceSpace x
  let Y := targetSpace x
  let c := collapse x
  let q : R (T ⊗ Δ[1]) ⟶ (suspension X).space :=
    TopCat.ofHom ⟨fun y => suspMk X ((cyl T y).1) ((cyl T y).2),
      (continuous_suspMk X).comp (cyl T).continuous⟩
  obtain ⟨g,hg⟩ := descend_top x _ q (suspension X).point (by
    intro j t
    change suspMk X (cyl T _).1 (cyl T _).2 = _
    rw [cyl_face]
    exact suspMk_eq_point ((param_cases j).imp_right Or.inl)) (by
    intro a
    change suspMk X (cyl T _).1 (cyl T _).2 = _
    rw [cyl_side]
    exact suspMk_eq_point (Or.inr (Or.inr rfl)))
  let a : C(I × X,Y) := ⟨fun p => SSet.toTop.map c ((cyl T).symm p),
    (SSet.toTop.map c).hom.continuous.comp (cyl T).symm.continuous⟩
  have hend (j : Fin 2) (t : R T) : a (parameter j,t) = Y.point := by
    unfold parameter; rw [← cyl_face]
    dsimp [a,c]
    rw [Homeomorph.symm_apply_apply,real_comp,face_zero]
    exact realizationMap_const (origin x) t
  have hside (u : I) : a (u,vertex x) = Y.point := by
    let t := intIso.inv (ULift.up u)
    have h : cyl T (SSet.toTop.map (side x) t) = (u,vertex x) := by
      rw [cyl_side]
      simp [t]
    rw [← h]
    dsimp [a,c]
    rw [Homeomorph.symm_apply_apply,real_comp,side_zero]
    exact realizationMap_const (origin x) t
  let b : BasedMap (suspension X) Y := suspDesc a (by
    rintro ⟨u,t⟩ (h|h|h)
    · change u = 0 at h
      subst u
      simpa only [param_zero] using hend 0 t
    · change u = 1 at h
      subst u
      simpa only [param_one] using hend 1 t
    · change t = X.point at h
      subst t
      exact hside u)
  have hb (y : R (T ⊗ Δ[1])) : b (q y) = SSet.toTop.map c y :=
    congrArg (SSet.toTop.map c) ((cyl T).symm_apply_apply y)
  have left (y : R (reduced x)) : b (g y) = y := by
    obtain ⟨z,rfl⟩ := onto_top x y
    rw [← TopCat.comp_app,hg]
    exact hb z
  have right (y : suspension X) : g (b y) = y := by
    obtain ⟨⟨u,t⟩,rfl⟩ := Quot.exists_rep y
    let z := (cyl T).symm (u,t)
    change g (SSet.toTop.map (collapse x) z) = suspMk X u t
    rw [← TopCat.comp_app,hg]
    exact congrArg (fun p : I × R T => suspMk X p.1 p.2) ((cyl T).apply_symm_apply (u,t))
  refine ⟨⟨⟨g,b,left,right⟩,g.hom.continuous,b.hom.continuous⟩,?_⟩
  exact (congrArg g b.point_eq).symm.trans (right _)

def liftHomeo {X Y : BasedSpace.{0}} (h : X ≃ₜ Y) (hp : h X.point = Y.point) :
    suspension X ≃ₜ suspension Y :=
  let f : BasedMap X Y := ⟨⟨h,h.continuous⟩,hp⟩
  let g : BasedMap Y X := ⟨⟨h.symm,h.symm.continuous⟩,h.symm_apply_eq.mpr hp.symm⟩
  { toFun := suspMap f
    invFun := suspMap g
    left_inv y := by
      obtain ⟨⟨u,t⟩,rfl⟩ := Quot.exists_rep y
      exact congrArg (suspMk X u) (h.symm_apply_apply t)
    right_inv y := by
      obtain ⟨⟨u,t⟩,rfl⟩ := Quot.exists_rep y
      exact congrArg (suspMk Y u) (h.apply_symm_apply t)
    continuous_toFun := (suspMap f).hom.continuous
    continuous_invFun := (suspMap g).hom.continuous }

lemma liftHomeo_point {X Y : BasedSpace.{0}} (h : X ≃ₜ Y) (hp : h X.point = Y.point) :
    liftHomeo h hp (suspension X).point = (suspension Y).point :=
  (suspMap (⟨⟨h,h.continuous⟩,hp⟩ : BasedMap X Y)).point_eq

abbrev Nonzero (U : Type) (u : U) := {v : U // v ≠ u}

def fromOption (U : Type) : Nonzero (Option U) none ≃ U where
  toFun a := a.val.get (Option.isSome_iff_ne_none.mpr a.property)
  invFun a := ⟨some a,Option.some_ne_none a⟩
  left_inv a := Subtype.ext (Option.some_get _)
  right_inv _ := rfl

def combine (A : Type) [AddCommGroup A] (i : SimplexCategoryᵒᵖ) :
    (Nonzero (Option (CircleEdge i.unop)) none →₀ Nonzero (T.obj i) (base x i) →₀ A) ≃+
      (Nonzero (Option (Labels x i)) none →₀ A) :=
  Finsupp.curryAddEquiv.symm.trans (Finsupp.domCongr
    ((Equiv.prodCongr (fromOption _) (Equiv.refl _)).trans (fromOption _).symm))

lemma combine_single {A : Type} [AddCommGroup A] (a : CircleEdge i.unop)
    (t : Nonzero (T.obj i) (base x i)) (b : A) :
    combine x A i (Finsupp.single ⟨some a,Option.some_ne_none a⟩ (Finsupp.single t b)) =
    Finsupp.single ⟨some (a,t),Option.some_ne_none _⟩ b := by
  unfold combine
  rw [AddEquiv.trans_apply]
  change Finsupp.equivMapDomain _ (Finsupp.uncurry _) = _
  rw [Finsupp.uncurry_single,Finsupp.equivMapDomain_single]
  rfl

open private circleRestriction from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.GroupCompletionHomology

lemma edge_cases (f : i ⟶ j) (a : CircleEdge i.unop) :
    circleRestriction f.unop (some a) =
    if h : Function.Surjective (f.unop ≫ a.val).toOrderHom then some ⟨_,h⟩ else none :=
  rfl

open LinearizeSpec (SumAt symbol push star atSimplex S)
open KTheoryFoundations.TopologyModelSpec (bisimplicialDiagonal)
open EMRepresentSpec (K)
open Linearize (sphereHomeo sphereStep orientedCube)

variable (A : Type) [AddCommGroup A]

lemma combine_restrict (f : i ⟶ j) (a : CircleEdge i.unop) (t : T.obj i) (b : A) :
    combine x A j (symbol (SumAt A (base x j)) (pts j).point
      ((opMap f).toFun (some a)) (symbol A (base x j) (T.map f t) b)) =
    symbol A (none : Option (Labels x j)) (crush x (f.unop ≫ a.val) (T.map f t)) b := by
  change combine x A j (symbol (SumAt A (base x j)) (none : Option (CircleEdge j.unop))
    (circleRestriction f.unop (some a)) _) = _
  rw [edge_cases, crush]
  by_cases ha : Function.Surjective (f.unop ≫ a.val).toOrderHom
  · rw [dite_eq_left ha, dite_eq_left ha]
    by_cases ht : T.map f t = base x j
    · simp [ht]
    · rw [dite_eq_right ht, Linearize.symbol_ne _ _ _ ht,
        Linearize.symbol_ne _ _ _ (Option.some_ne_none _),
        Linearize.symbol_ne _ _ _ (Option.some_ne_none _)]
      exact combine_single x _ _ _
  · rw [dite_eq_right ha, dite_eq_right ha]; simp

lemma combine_natural (f : i ⟶ j) :
    (combine x A j).toAddMonoidHom.comp
      (action (opMap f) (push A (base x i) (base x j) (T.map f))) =
    (push A (none : Option (Labels x i)) (none : Option (Labels x j))
      (transport x f)).comp (combine x A i).toAddMonoidHom := by
  apply ext_symbols
  intro u
  change Option (CircleEdge i.unop) at u
  cases u with
  | none =>
    intro v
    have hz : symbol (SumAt A (base x i)) (pts i).point none = 0 :=
      Linearize.symbol_base _ _
    rw [hz]
    simp
  | some a =>
    intro v
    induction v using Finsupp.induction with
    | zero => simp
    | single_add t b v _ _ ih =>
      rw [map_add, map_add, map_add, ih]
      apply congrArg (· + _)
      let q := push A (base x i) (base x j) (T.map f)
      let r := push A (none : Option (Labels x i)) (none : Option (Labels x j)) (transport x f)
      have e₁ : action (opMap f) q
          (symbol (SumAt A (base x i)) (pts i).point (some a) (Finsupp.single t b)) =
          symbol (SumAt A (base x j)) (pts j).point ((opMap f).toFun (some a))
            (symbol A (base x j) (T.map f t.val) b) := by
        refine (on_symbol (opMap f) q (some a) (Finsupp.single t b)).trans ?_
        apply congrArg (symbol (SumAt A (base x j)) (pts j).point ((opMap f).toFun (some a)))
        unfold q push
        rw [Finsupp.liftAddHom_apply_single]
      have e₂ : combine x A i
          (symbol (SumAt A (base x i)) (pts i).point (some a) (Finsupp.single t b)) =
          symbol A (none : Option (Labels x i)) (some (a,t)) b := by
        change combine x A i (symbol (SumAt A (base x i)) (none : Option (CircleEdge i.unop))
          (some a) (Finsupp.single t b)) = _
        rw [Linearize.symbol_ne _ _ _ (Option.some_ne_none _),
          Linearize.symbol_ne _ _ _ (Option.some_ne_none _)]
        exact combine_single x a t b
      exact ((congrArg (combine x A j) e₁).trans (combine_restrict x A f a t.val b)).trans
        ((congrArg r e₂).trans (Linearize.push_symbol A _ _ (transport x f) rfl (some (a,t)) b)).symm

abbrev vertexMap : LinearizeSpec.pt ⟶ T := SSet.const x

def diagonalIso :
    KTheoryFoundations.TopologyModelSpec.bisimplicialDiagonal.obj (rows (Linearize.Real.moduleSums A (vertexMap x))) ≅
      Linearize.simplicialSums A (point x) :=
  NatIso.ofComponents (fun i => (combine x A i).toEquiv.toIso) (by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro v
    exact DFunLike.congr_fun (combine_natural x A f) v)

lemma realization_vertex (p : LinearizeSpec.pt ⟶ T) :
    (LinearizeSpec.realization T p).point = vertex (SSet.yonedaEquiv p) := by
  change atSimplex T _ (SSet.yonedaEquiv p) Classical.ofNonempty = _
  rw [Linearize.Real.chart_eq]
  symm
  change SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv p)) default =
    SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv p)) (SSet.toTopSimplex.inv.app _ _)
  congr 1
  apply (TopCat.homeoOfIso (SSet.toTopSimplex.{0}.app ⦋0⦌)).injective
  exact Subsingleton.elim _ _

lemma next_sphere {n : ℕ} (h : R T ≃ₜ S.{0} n) (hp : h (vertex x) = (S.{0} n).point) :
    ∃ g : R (reduced x) ≃ₜ S.{0} (n+1),
      g (LinearizeSpec.realization _ (point x)).point = (S.{0} (n+1)).point := by
  obtain ⟨u,hu⟩ := suspension_model x
  let v := liftHomeo (X := sourceSpace x) (Y := S.{0} n) h hp
  refine ⟨(u.trans v).trans (sphereHomeo n),?_⟩
  rw [realization_vertex]
  change sphereHomeo n (v (u (vertex (origin x)))) = _
  rw [hu, show v (suspension (sourceSpace x)).point = (suspension (S.{0} n)).point from
    liftHomeo_point (X := sourceSpace x) (Y := S.{0} n) h hp]
  exact (sphereStep n).point_eq

lemma from_sphere {n : ℕ} (p : LinearizeSpec.pt ⟶ T)
    (h : R T ≃ₜ S.{0} n) (hp : h (LinearizeSpec.realization T p).point = (S.{0} n).point)
    (hv : Subsingleton ((Linearize.Real.moduleSums A p).obj (op ⦋0⦌))) :
    Nonempty (Model A n) := by
  obtain ⟨y,rfl⟩ : ∃ y : T _⦋0⦌, p = vertexMap y :=
    ⟨SSet.yonedaEquiv p, (SSet.yonedaEquiv.symm_apply_apply p).symm.trans
      (SSet.yonedaEquiv_symm_zero _)⟩
  have hy : h (vertex y) = (S.{0} n).point := by
    rw [realization_vertex] at hp
    have he : SSet.yonedaEquiv (vertexMap y) = y := by
      unfold vertexMap
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    rwa [he] at hp
  obtain ⟨g,hg⟩ := next_sphere y h hy
  let p := vertexMap y
  let H := EMLetters.modelHomeo A p h hp
  let E := TopCat.homeoOfIso (SSet.toTop.mapIso (diagonalIso y A))
  refine ⟨⟨Linearize.Real.moduleSums A p, hv, H,
    E.trans (EMLetters.modelHomeo A (point y) g hg), ?_, ?_⟩⟩
  · intro m t
    exact (congrArg H (Linearize.Real.sheet_zero A p m t)).trans
      ((Linearize.linearMap (X := LinearizeSpec.realization T p) (Y := S.{0} n) A h h.continuous hp).comp (Linearize.Real.fromReal A p)).point_eq
  · intro m v w t
    exact (congrArg H (Linearize.Real.sheet_add A p m t v w)).trans
      (map_add ((push A (LinearizeSpec.realization T p).point (S.{0} n).point h).comp
        (Linearize.Real.addEquiv A p).symm.toAddMonoidHom)
          (Linearize.Real.sheet A p m t v) (Linearize.Real.sheet A p m t w))

open private below from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereMoore

theorem bar_model (A : Type) [AddCommGroup A] (n : ℕ) (hn : 0 < n) :
    Nonempty (Model A n) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨T,p,_,_,_,hlo,_,_,h,hp,_⟩ :=
      OrientedSphereModel.model sphereHomeo.{0} (fun j => (sphereStep j).point_eq)
        orientedCube (fun _ => rfl) (fun _ _ => rfl)
        k (Linearize.Simplex.chart (k+1)) Linearize.Simplex.chart_boundary
    exact from_sphere A p h hp
      (below (Linearize.Real.moduleSums A p) 0 (hlo 0 (by omega)) (AddEquiv.refl _))

end IndexGeometry.TOP05.UniversalOddUpperBound.Bar
