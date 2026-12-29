import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ExhaustionSequence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SoftCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Resolution
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u
namespace FourVolumes.AN05.Exhaustion
open Godement CompactSections
open private liftSection lift_apply stalk_apply stalk_natural from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}} {A B D : AbSheaf X} {K L : Set X} {E : ℕ → Set X}

abbrev Sec (A : AbSheaf X) (U : Opens X) := ↥(A.obj.obj (op U))
abbrev G (A : AbSheaf X) := Sec A ⊤

lemma assemble (A : AbSheaf X) (V : Opens X)
    (z : ∀ x : X, x ∈ V → ↥(A.presheaf.stalk x))
    (loc : ∀ x : V, ∃ (U : Opens X) (_ : x.val ∈ U) (h : U ≤ V) (s : Sec A U),
      ∀ y (hy : y ∈ U), A.presheaf.germ U y hy s = z y (h hy)) :
    ∃ s : Sec A V, ∀ x (hx : x ∈ V), A.presheaf.germ V x hx s = z x hx := by
  choose U m h s hs using loc
  have cov : V ≤ iSup U := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m ⟨x,hx⟩⟩
  have c : IsCompatible A.presheaf U s := by
    intro i j
    apply section_ext A
    intro x hx
    simp only [germ_res_apply]
    exact (hs i x hx.1).trans (hs j x hx.2).symm
  obtain ⟨t,ht,_⟩ := A.existsUnique_gluing' U V (fun i => homOfLE (h i)) cov s c
  refine ⟨t,fun x hx => ?_⟩
  let i : V := ⟨x,hx⟩
  have e := hs i x (m i)
  rw [← ht i, germ_res_apply] at e
  exact e

lemma inv_hom {M N : AddCommGrpCat.{u}} (e : M ≅ N) (a : M) : e.inv (e.hom a) = a :=
  (AddCommGrpCat.comp_apply _ _ _).symm.trans (by rw [Iso.hom_inv_id]; rfl)

lemma openRep (A : AbSheaf X) (o : IsOpen K) (W : Opens (TopCat.of K))
    (s : Sec (inverseImage K A) W) :
    ∃ (V : Opens X) (h : ∀ x : TopCat.of K, x ∈ W → x.val ∈ V) (t : Sec A V),
      ∀ x hx, (inverseImageStalk K A x).hom (A.presheaf.germ V x.val (h x hx) t) =
        (inverseImage K A).presheaf.germ W x hx s := by
  let V : Opens X := ⟨Subtype.val '' (W : Set K), o.isOpenMap_subtype_val _ W.isOpen⟩
  have k (x : X) (hx : x ∈ V) : x ∈ K := by obtain ⟨y,_,rfl⟩ := hx; exact y.property
  have w (x : X) (hx : x ∈ V) : (⟨x,k x hx⟩ : TopCat.of K) ∈ W := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact hy
  let z := fun (x : X) (hx : x ∈ V) => (inverseImageStalk K A ⟨x,k x hx⟩).inv
    ((inverseImage K A).presheaf.germ W _ (w x hx) s)
  suffices ∃ t : Sec A V, ∀ x hx, A.presheaf.germ V x hx t = z x hx by
    obtain ⟨t,ht⟩ := this
    refine ⟨V,fun x hx => ⟨x,hx,rfl⟩,t, fun x hx => ?_⟩
    rw [ht]
    exact inv_hom (inverseImageStalk K A x).symm _
  apply assemble
  intro x
  let a : TopCat.of K := ⟨x.val,k _ x.property⟩
  obtain ⟨U,m,t,ht⟩ := A.presheaf.exists_germ_eq (x := x.val) (z x.val x.property)
  have e := lift_apply K A U a m t
  rw [ht] at e
  have eq := e.symm.trans (inv_hom (inverseImageStalk K A a).symm
    ((inverseImage K A).presheaf.germ W a (w _ x.property) s))
  obtain ⟨O,b,i,j,d⟩ := (inverseImage K A).presheaf.germ_eq
    (U := (Opens.map (inclusion K)).obj U) (V := W) a m (w _ x.property)
    (liftSection K A U t) s eq
  let R : Opens X := ⟨Subtype.val '' (O : Set K), o.isOpenMap_subtype_val _ O.isOpen⟩
  have l : R ≤ U := by rintro _ ⟨y,hy,rfl⟩; exact i.le hy
  have p : R ≤ V := by rintro _ ⟨y,hy,rfl⟩; exact ⟨y,j.le hy,rfl⟩
  refine ⟨R,⟨a,b,rfl⟩,p,A.obj.map (homOfLE l).op t,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [germ_res_apply]
  have g := (inverseImage K A).presheaf.germ_ext (hxU := i.le hy) (hxV := j.le hy) O hy i j d
  rw [← lift_apply] at g
  exact (inv_hom (inverseImageStalk K A y) _).symm.trans
    (congrArg (fun v => (inverseImageStalk K A y).inv v) g)

lemma openFlabby (o : IsOpen K) (ha : flabby A) : flabby (inverseImage K A) := by
  intro U W l s
  obtain ⟨V,h,t,e⟩ := openRep A o W s
  obtain ⟨r,hr⟩ := ha (le_top : V ≤ ⊤) t
  let i : U ⟶ (Opens.map (inclusion K)).obj ⊤ := homOfLE (fun _ _ => trivial)
  refine ⟨(inverseImage K A).obj.map i.op (liftSection K A ⊤ r),?_⟩
  apply section_ext (inverseImage K A)
  intro x hx
  have a := e x hx
  rw [← hr,germ_res_apply] at a
  erw [germ_res_apply, germ_res_apply]
  exact (lift_apply K A ⊤ x trivial r).symm.trans a

structure Cover (E : ℕ → Set X) : Prop where
  step : ∀ j, E j ⊆ interior (E (j+1))
  cover : ∀ x : X, ∃ j, x ∈ interior (E j)
  rep : ∀ j (A : AbSheaf X) (s : S A (E j)), ∃ (V : Opens X) (h : E j ⊆ V) (t : Sec A V),
    Represents A (E j) s V h t
  ac : ∀ j (A : AbSheaf X), flabby A → Acyclic (inverseImage (E j) A)

lemma compactCover (c : ∀ j, IsCompact (E j) ∧ MetrizableSpace (E j))
    (h : ∀ j, E j ⊆ interior (E (j+1))) (w : ⋃ j, interior (E j) = Set.univ) : Cover E := by
  have cov (x : X) : ∃ j, x ∈ interior (E j) := Set.mem_iUnion.mp (w.symm ▸ Set.mem_univ x : x ∈ ⋃ j, interior (E j))
  have m : Monotone E := monotone_nat_of_le_succ fun j => (h j).trans interior_subset
  haveI : T2Space X := (t2Space_iff X).mpr (by
    intro x y ne
    obtain ⟨i,a⟩ := cov x
    obtain ⟨j,b⟩ := cov y
    let n := max i j
    have ax : x ∈ interior (E n) := interior_mono (m (le_max_left i j)) a
    have by' : y ∈ interior (E n) := interior_mono (m (le_max_right i j)) b
    haveI := (c n).2
    obtain ⟨U,V,u,v,p,q,d⟩ := t2_separation
      (show (⟨x,interior_subset ax⟩ : E n) ≠ ⟨y,interior_subset by'⟩ from fun e => ne (congrArg Subtype.val e))
    obtain ⟨R,o,rfl⟩ := isOpen_induced_iff.mp u
    obtain ⟨T,l,rfl⟩ := isOpen_induced_iff.mp v
    refine ⟨R ∩ interior (E n), T ∩ interior (E n),o.inter isOpen_interior,l.inter isOpen_interior,
      ⟨p,ax⟩,⟨q,by'⟩,Set.disjoint_left.mpr ?_⟩
    intro z hz ht
    exact (Set.disjoint_left.mp d : ∀ ⦃a : E n⦄, a ∈ Subtype.val ⁻¹' R → a ∉ Subtype.val ⁻¹' T) (show (⟨z,interior_subset hz.2⟩ : E n) ∈ Subtype.val ⁻¹' R from hz.1) ht.1)
  haveI : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨j,hj⟩ := cov x
    exact ⟨E j,(c j).1,mem_interior_iff_mem_nhds.mp hj⟩⟩
  refine ⟨h,cov,fun j A => (comparison A (E j) (c j).1).1,?_⟩
  intro j A ha n
  haveI : CompactSpace (E j) := isCompact_iff_compactSpace.mp (c j).1
  haveI := (c j).2
  exact softAcyclic _ (softRestriction A ha _ (c j).1) _ (Nat.succ_pos n)

lemma openCover (o : ∀ j, IsOpen (E j)) (m : Monotone E) (w : ⋃ j, E j = Set.univ) :
    Cover E := by
  refine ⟨fun j => by rw [(o _).interior_eq]; exact m (Nat.le_succ _),?_,?_,
    fun j A ha => flabbyAcyclic _ (openFlabby (o j) ha)⟩
  · intro x
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, E j by rw [w]; trivial)
    exact ⟨j,by rwa [(o j).interior_eq]⟩
  · intro j A s
    obtain ⟨V,h,t,e⟩ := openRep A (o j) ⊤ s
    exact ⟨V,fun x hx => h ⟨x,hx⟩ trivial,t,fun x => e x trivial⟩

lemma extS {s t : S A K} (h : ∀ x hx, value A K x hx s = value A K x hx t) : s = t := by
  apply section_ext (inverseImage K A)
  intro x _
  exact (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A x).inv).1 (h _ x.property)

lemma val_rep {V : Opens X} {h : K ⊆ V} {t : Sec A V} {s : S A K}
    (e : Represents A K s V h t) (x : X) (hx : x ∈ K) :
    value A K x hx s = A.presheaf.germ V x (h hx) t := by
  exact (congrArg (fun z => (inverseImageStalk K A ⟨x,hx⟩).inv z) (e ⟨x,hx⟩).symm).trans
    (inv_hom _ _)

def toS (A : AbSheaf X) (K : Set X) (V : Opens X) (h : K ⊆ V) : Sec A V →+ S A K :=
  let i : (⊤ : Opens (TopCat.of K)) ⟶ (Opens.map (inclusion K)).obj V :=
    homOfLE (fun x _ => h x.property)
  ((inverseImage K A).obj.map i.op).hom.comp (liftSection K A V).hom

lemma val_toS (V : Opens X) (h : K ⊆ V) (t : Sec A V) (x : X) (hx : x ∈ K) :
    value A K x hx (toS A K V h t) = A.presheaf.germ V x (h hx) t := by
  apply val_rep
  intro y
  exact (lift_apply K A V y (h y.property) t).trans
    ((inverseImage K A).presheaf.germ_res_apply
      (homOfLE (show (⊤ : Opens (TopCat.of K)) ≤ (Opens.map (inclusion K)).obj V from
        fun z _ => h z.property)) y trivial _).symm

def glob (E : ℕ → Set X) (A : AbSheaf X) : G A →+ P A E :=
  AddMonoidHom.pi fun j => toS A (E j) ⊤ (fun _ _ => trivial)

lemma val_glob (s : G A) (j : ℕ) (x : X) (hx : x ∈ E j) :
    value A (E j) x hx (glob E A s j) = A.presheaf.germ ⊤ x trivial s :=
  val_toS (A := A) (K := E j) ⊤ (fun _ _ => trivial) s x hx

namespace Cover
variable (c : Cover E)
include c in
lemma mono : Monotone E := monotone_nat_of_le_succ fun j => (c.step j).trans interior_subset

include c in
lemma resExists (A : AbSheaf X) (j : ℕ) (s : S A (E (j+1))) :
    ∃ t : S A (E j), ∀ x hx, value A (E j) x hx t =
      value A (E (j+1)) x (c.mono (Nat.le_succ j) hx) s := by
  obtain ⟨V,h,t,e⟩ := c.rep _ A s
  refine ⟨toS A _ V ((c.mono (Nat.le_succ j)).trans h) t,fun x hx => ?_⟩
  rw [val_toS,val_rep e]

def res (A : AbSheaf X) (j : ℕ) : S A (E (j+1)) →+ S A (E j) :=
  AddMonoidHom.mk' (fun s => (c.resExists A j s).choose) (by
    intro s t
    apply extS
    intro x hx
    rw [map_add, (c.resExists A j _).choose_spec, (c.resExists A j _).choose_spec,
      (c.resExists A j _).choose_spec,map_add])

lemma val_res (j : ℕ) (s : S A (E (j+1))) (x : X) (hx : x ∈ E j) (k : x ∈ E (j+1)) :
    value A (E j) x hx (c.res A j s) = value A (E (j+1)) x k s :=
  (c.resExists A j s).choose_spec x hx

abbrev Δ (A : AbSheaf X) := difference (c.res A)

include c in
lemma glob_inj (A : AbSheaf X) : Function.Injective (glob E A) := by
  intro s t e
  apply section_ext A
  intro x _
  obtain ⟨j,hj⟩ := c.cover x
  have a := congrArg (value A (E j) x (interior_subset hj)) (congrFun e j)
  rwa [val_glob,val_glob] at a

lemma glue (A : AbSheaf X) : Function.Exact (glob E A) (c.Δ A) := by
  intro s
  constructor
  · intro e
    have con (x : X) (i j : ℕ) (h : x ∈ E i) (k : x ∈ E j) (l : i ≤ j) :
        value A (E i) x h (s i) = value A (E j) x k (s j) := by
      induction j, l using Nat.le_induction with
      | base => rfl
      | succ j l ih =>
        have a : s j - c.res A j (s (j+1)) = 0 := congrFun e j
        exact (ih (c.mono l h)).trans (by rw [sub_eq_zero.mp a]; apply val_res)
    choose i m using c.cover
    let z (x : X) := value A (E (i x)) x (interior_subset (m x)) (s (i x))
    have eq (j : ℕ) (x : X) (hx : x ∈ E j) : value A (E j) x hx (s j) = z x := by
      rcases le_total j (i x) with l|l
      · exact con x _ _ _ _ l
      · exact (con x _ _ (interior_subset (m x)) hx l).symm
    have loc (x : (⊤ : Opens X)) : ∃ (U : Opens X) (_ : x.val ∈ U) (_ : U ≤ ⊤) (t : Sec A U),
        ∀ y hy, A.presheaf.germ U y hy t = z y := by
      obtain ⟨V,h,t,a⟩ := c.rep _ A (s (i x.val))
      let U : Opens X := ⟨interior (E (i x.val)),isOpen_interior⟩
      let f : U ⟶ V := homOfLE (interior_subset.trans h)
      refine ⟨U,m _,le_top,A.obj.map f.op t,fun y hy => ?_⟩
      erw [germ_res_apply]
      exact (val_rep a y (interior_subset hy)).symm.trans (eq _ _ _)
    obtain ⟨t,ht⟩ := assemble A ⊤ (fun x _ => z x) loc
    refine ⟨t,funext fun j => extS fun x hx => ?_⟩
    rw [val_glob,ht,eq j x hx]
  · rintro ⟨t,rfl⟩
    funext j
    apply sub_eq_zero.mpr
    apply extS
    intro x hx
    rw [c.val_res j _ x hx (c.mono (Nat.le_succ _) hx), val_glob,val_glob]

lemma onto (ha : flabby A) : Function.Surjective (c.Δ A) := by
  have sur (j : ℕ) (s : S A (E j)) : ∃ t, c.res A j t = s := by
    obtain ⟨V,h,t,a⟩ := c.rep j A s
    obtain ⟨r,hr⟩ := ha (le_top : V ≤ ⊤) t
    refine ⟨glob E A r (j+1),extS fun x hx => ?_⟩
    rw [c.val_res j _ x hx (c.mono (Nat.le_succ _) hx),val_glob,val_rep a,← hr]
    exact (germ_res_apply _ _ _ _ _).symm
  choose f hf using sur
  intro a
  let b : P A E := Nat.rec (motive := fun j => S A (E j)) 0 (fun j y => f j (y - a j))
  refine ⟨b,funext fun j => ?_⟩
  change b j - c.res A j (f j (b j - a j)) = a j
  rw [hf, sub_sub_cancel]
end Cover

def act (K : Set X) (f : A ⟶ B) : S A K →+ S B K :=
  ((globalSections _).map (pullMap K f)).hom

def prod (E : ℕ → Set X) (f : A ⟶ B) : P A E →+ P B E :=
  AddMonoidHom.pi fun j => (act (E j) f).comp (Pi.evalAddMonoidHom _ j)

abbrev app (f : A ⟶ B) : G A →+ G B := ((globalSections X).map f).hom

lemma val_act (f : A ⟶ B) (s : S A K) (x : X) (hx : x ∈ K) :
    value B K x hx (act K f s) =
      (stalkFunctor AddCommGrpCat x).map f.hom (value A K x hx s) := by
  let y : TopCat.of K := ⟨x,hx⟩
  let g := (inverseImage K A).presheaf.germ ⊤ y trivial s
  have a := stalk_apply K f y ((inverseImageStalk K A y).inv g)
  rw [show (inverseImageStalk K A y).hom ((inverseImageStalk K A y).inv g) = g from
    inv_hom (inverseImageStalk K A y).symm g] at a
  unfold g at a
  rw [stalkFunctor_map_germ_apply] at a
  exact (congrArg (fun z => (inverseImageStalk K B y).inv z) a.symm).trans (inv_hom _ _)

lemma glob_nat (f : A ⟶ B) (s : G A) :
    prod E f (glob E A s) = glob E B (app f s) := by
  funext j
  apply extS
  intro x hx
  change value B (E j) x hx (act (E j) f (glob E A s j)) = _
  rw [val_act,val_glob,val_glob,stalkFunctor_map_germ_apply]
  rfl

lemma delta_nat (c : Cover E) (f : A ⟶ B) (s : P A E) :
    c.Δ B (prod E f s) = prod E f (c.Δ A s) := by
  funext j
  change act _ f (s j) - c.res B j (act _ f (s (j+1))) =
    act _ f (s j - c.res A j (s (j+1)))
  rw [map_sub]
  congr 1
  apply extS
  intro x hx
  rw [c.val_res j _ x hx (c.mono (Nat.le_succ _) hx),val_act,val_act,
    c.val_res j _ x hx (c.mono (Nat.le_succ _) hx)]

section Rows
variable (T : ShortComplex (AbSheaf X)) (ht : stalkShort T)

lemma pull_zero (K : Set X) : pullMap K T.f ≫ pullMap K T.g = 0 := by
  have z (x : TopCat.of K) : (atPoint x).map (pullMap K T.f ≫ pullMap K T.g) = 0 := by
    rw [Functor.map_comp, ← cancel_epi (inverseImageStalk K T.X₁ x).hom,comp_zero]
    change (inverseImageStalk K T.X₁ x).hom ≫ (stalkFunctor _ x).map (pullMap K T.f).hom ≫
      (stalkFunctor _ x).map (pullMap K T.g).hom = _
    rw [← Category.assoc,← stalk_natural,Category.assoc,← stalk_natural,← Category.assoc]
    have a : (stalkFunctor AddCommGrpCat x.val).map T.f.hom ≫
        (stalkFunctor AddCommGrpCat x.val).map T.g.hom = 0 := (T.map (atPoint x.val)).zero
    rw [a,zero_comp]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  apply section_ext (inverseImage K T.X₃)
  intro x hx
  have e := z x
  rw [← Functor.map_zero (atPoint x) (inverseImage K T.X₁) (inverseImage K T.X₃)] at e
  exact (stalkFunctor_map_germ_apply U.unop x hx (pullMap K T.f ≫ pullMap K T.g).hom s).symm.trans
    ((congrArg (fun g => g ((inverseImage K T.X₁).presheaf.germ U.unop x hx s)) e).trans
      (stalkFunctor_map_germ_apply U.unop x hx (0 : inverseImage K T.X₁ ⟶ inverseImage K T.X₃).hom s))

def pullRow (K : Set X) := ShortComplex.mk _ _ (pull_zero T K)

include ht in
lemma pull_short (K : Set X) : stalkShort (pullRow T K) := by
  intro x
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (inverseImageStalk K T.X₁ x) (inverseImageStalk K T.X₂ x) (inverseImageStalk K T.X₃ x)
    (stalk_natural K T.f x).symm (stalk_natural K T.g x).symm) (ht x.val)

include ht in
lemma sectionRow (a : Acyclic T.X₁) (b : Acyclic T.X₂) :
    Function.Injective (app T.f) ∧ Function.Exact (app T.f) (app T.g) ∧
    Function.Surjective (app T.g) ∧ Acyclic T.X₃ := by
  obtain ⟨h,m,e⟩ := longExact T ht
  obtain ⟨i⟩ := zeroIso X
  have ep : Epi ((H X 0).map T.g) :=
    (ShortComplex.exact_iff_epi _ ((a 0).eq_of_tgt _ _)).mp (h.homology_exact₃ 0 1 rfl)
  have sh : (T.map (globalSections X)).ShortExact :=
    ShortComplex.shortExact_of_iso (T.mapNatIso i.symm)
      (ShortComplex.ShortExact.mk' (e 0).1 m ep)
  exact ⟨(AddCommGrpCat.mono_iff_injective _).mp sh.mono_f,
    (ShortComplex.ab_exact_iff_function_exact _).mp sh.exact,
    (AddCommGrpCat.epi_iff_surjective _).mp sh.epi_g,
    fun n => (a (n+1)).of_iso (h.δIso (n+1) (n+2) rfl (b n) (b (n+1)))⟩

include ht in
lemma productRow (c : Cover E) (a : ∀ j, Acyclic (inverseImage (E j) T.X₁)) (b : flabby T.X₂) :
    Function.Injective (prod E T.f) ∧ Function.Exact (prod E T.f) (prod E T.g) ∧
    Function.Surjective (prod E T.g) ∧ ∀ j, Acyclic (inverseImage (E j) T.X₃) := by
  have r (j : ℕ) := sectionRow _ (pull_short T ht (E j)) (a j) (c.ac j _ b)
  refine ⟨fun x y e => funext fun j => (r j).1 (congrFun e j),?_,?_,fun j => (r j).2.2.2⟩
  · intro y
    constructor
    · intro e
      choose x hx using fun j => ((r j).2.1 (y j)).mp (congrFun e j)
      exact ⟨x,funext hx⟩
    · rintro ⟨x,rfl⟩
      exact funext fun j => ((r j).2.1 _).mpr ⟨x j,rfl⟩
  · intro z
    choose y hy using fun j => (r j).2.2.1 (z j)
    exact ⟨y,funext hy⟩
end Rows

lemma boundary (T : ShortComplex (AbSheaf X)) (ht : stalkShort T) (b : Acyclic T.X₂) :
    ∃ d : G T.X₃ →+ (H X 1).obj T.X₁, Function.Surjective d ∧ Function.Exact (app T.g) d ∧
      ∀ (φ : T ⟶ T) s, d (app φ.τ₃ s) = (H X 1).map φ.τ₁ (d s) := by
  obtain ⟨h,_,e⟩ := longExact T ht
  obtain ⟨i⟩ := zeroIso X
  let δ : (H X 0).obj T.X₃ ⟶ (H X 1).obj T.X₁ := h.δ 0 1 rfl
  let d := i.hom.app T.X₃ ≫ δ
  have ep : Epi δ := h.epi_δ 0 1 rfl (b 0)
  have w : (globalSections X).map T.g ≫ d = 0 := by
    unfold d
    rw [i.hom.naturality_assoc]
    unfold δ
    erw [h.comp_δ 0 1 rfl,comp_zero]
  have ex : (ShortComplex.mk _ _ w).Exact := by
    apply ShortComplex.exact_of_iso _ (h.homology_exact₃ 0 1 rfl)
    exact ShortComplex.isoMk (i.symm.app T.X₂) (i.symm.app T.X₃) (Iso.refl _)
      (i.inv.naturality T.g).symm (by
        change i.inv.app T.X₃ ≫ i.hom.app T.X₃ ≫ δ = δ ≫ 𝟙 _
        simp)
  refine ⟨d.hom,(AddCommGrpCat.epi_iff_surjective d).mp (by unfold d; infer_instance),
    (ShortComplex.ab_exact_iff_function_exact _).mp ex,?_⟩
  intro φ s
  have n : δ ≫ (H X 1).map φ.τ₁ = (H X 0).map φ.τ₃ ≫ δ :=
    HomologicalComplex.HomologySequence.δ_naturality
      ((cochains X).mapShortComplex.map φ) h h 0 1 rfl
  have eq : (globalSections X).map φ.τ₃ ≫ d = d ≫ (H X 1).map φ.τ₁ := by
    unfold d
    rw [i.hom.naturality_assoc,Category.assoc,n]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom eq) s

lemma prod_comp {F : AbSheaf X} (f : A ⟶ B) (g : B ⟶ D) (i : A ⟶ F) (j : F ⟶ D)
    (w : f ≫ g = i ≫ j) (s : P A E) : prod E g (prod E f s) = prod E j (prod E i s) := by
  funext n
  apply extS
  intro x hx
  change value D (E n) x hx (act _ g (act _ f (s n))) =
    value D (E n) x hx (act _ j (act _ i (s n)))
  rw [val_act,val_act,val_act,val_act]
  have e := congrArg (atPoint x).map w
  rw [Functor.map_comp,Functor.map_comp] at e
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) (value A _ x hx (s n))

/-- Lift a product through the flabby difference operator, then descend
its projection to a global section. The boundary kills the ambiguity. -/
lemma present (T : ShortComplex (AbSheaf X)) (ht : stalkShort T) (c : Cover E)
    (a : ∀ j, Acyclic (inverseImage (E j) T.X₁)) (b : flabby T.X₂) :
    ∃ d : P T.X₁ E →+ (H X 1).obj T.X₁, Function.Surjective d ∧
      Function.Exact (c.Δ T.X₁) d ∧
      ∀ (φ : T ⟶ T) s, d (prod E φ.τ₁ s) = (H X 1).map φ.τ₁ (d s) := by
  obtain ⟨inj,ex,sur,_⟩ := productRow T ht c a b
  obtain ⟨δ,onto,ker,nat⟩ := boundary T ht (flabbyAcyclic _ b)
  choose y hy using fun x => c.onto b (prod E T.f x)
  have lift (x : P T.X₁ E) : ∃ t, glob E T.X₃ t = prod E T.g (y x) := by
    apply (c.glue _ _).mp
    rw [delta_nat,hy]
    exact (ex _).mpr ⟨x,rfl⟩
  choose t ht' using lift
  have unique (x : P T.X₁ E) (v : P T.X₂ E) (u : G T.X₃)
      (hv : c.Δ _ v = prod E T.f x) (hu : glob E T.X₃ u = prod E T.g v) :
      δ (t x) = δ u := by
    obtain ⟨r,hr⟩ := (c.glue T.X₂ (y x - v)).mp (by rw [map_sub,hy,hv,sub_self])
    rw [← sub_eq_zero,← map_sub,ker]
    refine ⟨r,c.glob_inj _ ?_⟩
    rw [← glob_nat,hr,map_sub,map_sub,ht',hu]
  let d : P T.X₁ E →+ (H X 1).obj T.X₁ :=
    AddMonoidHom.mk' (fun x => δ (t x)) (by
      intro x z
      rw [← map_add]
      exact unique (x+z) (y x + y z) _ (by rw [map_add,hy,hy,map_add])
        (by rw [map_add,ht',ht',map_add]))
  refine ⟨d,?_,?_,?_⟩
  · intro z
    obtain ⟨u,rfl⟩ := onto z
    obtain ⟨v,hv⟩ := sur (glob E T.X₃ u)
    obtain ⟨x,hx⟩ := (ex (c.Δ _ v)).mp (by
      rw [← delta_nat,hv]
      exact (c.glue _ _).mpr ⟨u,rfl⟩)
    exact ⟨x,unique x v u hx.symm hv.symm⟩
  · intro x
    change δ (t x) = 0 ↔ _
    constructor
    · intro h
      obtain ⟨r,hr⟩ := (ker _).mp h
      obtain ⟨v,hv⟩ := (ex (y x - glob E T.X₂ r)).mp (by
        rw [map_sub,glob_nat,hr,ht',sub_self])
      refine ⟨v,inj ?_⟩
      rw [← delta_nat,hv,map_sub,hy,(c.glue _ _).mpr ⟨r,rfl⟩,sub_zero]
    · rintro ⟨v,rfl⟩
      rw [unique _ (prod E T.f v) 0 (delta_nat c _ _) (by
        rw [map_zero]; exact ((ex _).mpr ⟨v,rfl⟩).symm),map_zero]
  · intro φ x
    exact (unique _ (prod E φ.τ₂ (y x)) (app φ.τ₃ (t x))
      (by rw [delta_nat,hy]; exact prod_comp _ _ _ _ φ.comm₁₂.symm _)
      (by rw [← glob_nat,ht']; exact prod_comp _ _ _ _ φ.comm₂₃.symm _)).trans (nat φ _)

abbrev row (A : AbSheaf X) := ShortComplex.mk _ _ (cokernel.condition ((germs X).app A))

lemma rowShort (A : AbSheaf X) : stalkShort (row A) := by
  have hm := germsMono A
  have he : (row A).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hm (by dsimp [row]; infer_instance)
  exact fun x => he.map (atPoint x)

def rowEnd (f : A ⟶ A) : row A ⟶ row A :=
  ShortComplex.homMk f ((C X).map f) ((quotient (germs X)).map f)
    ((germs X).naturality f) ((projection (germs X)).naturality f)

lemma higher (c : Cover E) (n : ℕ) (A : AbSheaf X)
    (a : ∀ j, Acyclic (inverseImage (E j) A)) :
    IsZero ((H X (n+2)).obj A) := by
  let T := row A
  have b : flabby T.X₂ := flabby_C A
  obtain ⟨_,_,sur,ac⟩ := productRow T (rowShort A) c a b
  have h := (longExact T (rowShort A)).choose
  have z := flabbyAcyclic _ b
  apply IsZero.of_iso _ (h.δIso (n+1) (n+2) rfl (z n) (z (n+1))).symm
  cases n with
  | succ n => exact higher c n T.X₃ ac
  | zero =>
      obtain ⟨d,hd,ex,_⟩ := present (row T.X₃) (rowShort _) c ac (flabby_C _)
      rw [IsZero.iff_id_eq_zero]
      apply AddCommGrpCat.ext
      intro u
      obtain ⟨s,rfl⟩ := hd u
      obtain ⟨v,rfl⟩ := sur s
      obtain ⟨w,rfl⟩ := c.onto b v
      exact (ex _).mpr ⟨prod E T.g w,delta_nat c T.g w⟩

theorem exhaustion : exhaustionType.{u} := by
  intro X A E h a
  have c : Cover E := by
    rcases h with ⟨o,m,w⟩ | ⟨k,l,w⟩
    · exact openCover o m w
    · exact compactCover k l w
  obtain ⟨d,hd,ex,nat⟩ := present (row A) (rowShort A) c a (flabby_C A)
  refine ⟨⟨c.res A,fun j s x hx k => c.val_res j s x hx k,d,hd,ex,
    fun f s => nat (rowEnd f) s⟩,?_⟩
  rintro (_|_|n) hq
  · omega
  · omega
  · exact higher c n A a

end FourVolumes.AN05.Exhaustion
