import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingEnriched
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore

/-!
# Mapping spaces of the coherent nerve of Kan complexes

The comparison `reverse` sends a family of maps to a prism. On each
crossing flag it uses the last vertex on the lower side at each stage.
We prove the relative boundary test for this comparison, then invert
the weak equivalence between Kan complexes by factorization.

The proof uses a cosimplicial resolution of a point, in the spirit of
Dugger–Spivak, *Mapping spaces in quasi-categories*, §§3–5
(https://arxiv.org/abs/0911.0469). Here we work directly with both
ends of the prism. The resolution `Resolution.Q` records two increasing
chains of sets. Composing with identities removes the portions outside
the innermost initial pair, giving the relation `Resolution.Rel`.

* `point_anodyne` contracts the resolution by moving both ends in steps.
* `Cylinder.extend` extends maps across the cylinder of the last-vertex
  projection, relative to every proper face and the free end.
* `decode` reads a map out of the resolution from a prism. The proof
  of `row_record` uses a staircase in the prism to compare different
  presentations of a crossing flag.
* `realize` evaluates the extended homotopy on flags. Its time coordinate
  follows the last lower vertex. This gives the required simplicial
  homotopy in the actual endpoint fiber in `reverse_test`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotMappingEnriched
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet

theorem kan (x y : Vertex Spaces.{u}) : (mappingSpace x y).KanComplex := by
  have : Spaces.{u}.Quasicategory := spaces.1
  exact Pointwise.mappingKan x y

variable {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}
  (p : n ⟶ ⦋1⦌)

def lower (S : Set (Index n)) := {i ∈ S | p.toOrderHom i = 0}

lemma greatest (h : Admissible a b s) (e : p.toOrderHom a = 0) (i : Index m) :
    ∃ j, IsGreatest (lower p (s i)) j := by
  classical
  let F := (lower p (s i)).toFinset
  have ha : a ∈ F := Set.mem_toFinset.mpr ⟨(h.2 i).1,e⟩
  refine ⟨F.max' ⟨a,ha⟩,Set.mem_toFinset.mp (F.max'_mem _),?_⟩
  exact fun j hj => F.le_max' j (Set.mem_toFinset.mpr hj)

def lastLower (h : Admissible a b s) (e : p.toOrderHom a = 0) : m ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun i => (greatest p h e i).choose, by
    intro i j ij
    have u := (greatest p h e i).choose_spec.1
    exact (greatest p h e j).choose_spec.2 ⟨h.1 ij u.1,u.2⟩⟩

lemma last_spec (h : Admissible a b s) (e : p.toOrderHom a = 0) (i : Index m) :
    IsGreatest (lower p (s i)) ((lastLower p h e).toOrderHom i) :=
  (greatest p h e i).choose_spec

lemma last_image (f : l ⟶ n) {a b : Index l} {s : Flag l m}
    (h : Admissible a b s) (e : (f ≫ p).toOrderHom a = 0) :
    lastLower p (admissible_image f h) e = lastLower (f ≫ p) h e ≫ f := by
  ext i : 3
  apply (last_spec p (admissible_image f h) e i).unique
  have w := last_spec (f ≫ p) h e i
  refine ⟨⟨Set.mem_image_of_mem _ w.1.1,w.1.2⟩,?_⟩
  rintro _ ⟨⟨j,hj,rfl⟩,eq⟩
  exact f.toOrderHom.monotone (w.2 ⟨hj,eq⟩)

lemma last_union (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r)
    (u : ∀ i, r i = s i ∪ t i) (e : p.toOrderHom a = 0) :
    (∀ f : p.toOrderHom b = 0, lastLower p d e = lastLower p g f) ∧
    (p.toOrderHom b = 1 → lastLower p d e = lastLower p h e) := by
  constructor
  · intro f
    ext i : 3
    apply (last_spec p d e i).unique
    have w := last_spec p g f i
    rw [u]
    refine ⟨⟨Or.inr w.1.1,w.1.2⟩,?_⟩
    rintro j ⟨hj|hj,ej⟩
    · exact ((h.2 i).2.2 hj).2.trans (w.2 ⟨(g.2 i).1,f⟩)
    · exact w.2 ⟨hj,ej⟩
  · intro f
    ext i : 3
    apply (last_spec p d e i).unique
    have w := last_spec p h e i
    rw [u]
    refine ⟨⟨Or.inl w.1.1,w.1.2⟩,?_⟩
    rintro j ⟨hj|hj,ej⟩
    · exact w.2 ⟨hj,ej⟩
    · have v := p.toOrderHom.monotone ((g.2 i).2.2 hj).1
      rw [f,ej] at v
      exact False.elim (by revert v; decide)

variable (X Y : Space.{u})

def side : Fin 2 → Space.{u}
  | 0 => X
  | 1 => Y

abbrev Cross (i j : Fin 2) (m : SimplexCategory) :=
  i = 0 → j = 1 → Family m X.val Y.val

def select (i j : Fin 2) (h : i ≤ j) (f : Cross X Y i j m) :
    Family m (side X Y i).val (side X Y j).val :=
  match i,j with
  | 0,0 => snd _ _
  | 0,1 => f rfl rfl
  | 1,0 => False.elim (by revert h; decide)
  | 1,1 => snd _ _

lemma select_unit (i : Fin 2) (h : i ≤ i) (f : Cross X Y i i m) :
    ∀ x, run (select X Y i i h f) x = x := by fin_cases i <;> intros <;> rfl

lemma select_comp {i j k : Fin 2} (h : i ≤ j) (g : j ≤ k) (d : i ≤ k)
    (f : Cross X Y i j m) (q : Cross X Y j k m) (w : Cross X Y i k m)
    (left : ∀ e u v, w e v = f e u) (right : ∀ e u v, w e v = q u v) :
    ∀ x, run (select X Y i k d w) x =
      run (select X Y j k g q) (run (select X Y i j h f) x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try first | exact fun _ => rfl | contradiction
  · intro x
    exact congrArg (fun z : Family m X.val Y.val => run z x) (right rfl rfl rfl)
  · intro x
    exact congrArg (fun z : Family m X.val Y.val => run z x) (left rfl rfl rfl)

lemma select_nat {i j : Fin 2} (h : i ≤ j) (f : Cross X Y i j m)
    (q : Cross X Y i j l) (α : l ⟶ m)
    (w : ∀ e v, q e v = (stdSimplex.map α ▷ _) ≫ f e v) :
    select X Y i j h q = (stdSimplex.map α ▷ _) ≫ select X Y i j h f := by
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction | exact w rfl rfl

lemma ordered (h : Admissible a b s) : p.toOrderHom a ≤ p.toOrderHom b :=
  p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2)

def action (z : Family n X.val Y.val) (h : Admissible a b s) :=
  select X Y _ _ (ordered p h) (fun e _ => (stdSimplex.map (lastLower p h e) ▷ _) ≫ z)

def coherent (z : Family n X.val Y.val) : CoherentSimplex KanComplex false n where
  ob i := side X Y (p.toOrderHom i)
  act _ _ _ _ h := action p X Y z h
  inv _ _ _ _ _ e := by contradiction
  natural i j m s h l α k := by
    apply select_nat
    intro e v
    have w : lastLower p k e = α ≫ lastLower p h e := by
      ext t : 3
      exact (last_spec p k e t).unique (last_spec p h e _)
    rw [w, Functor.map_comp, comp_whiskerRight, Category.assoc]
  unit i m s h _ := by
    exact select_unit X Y _ _ _
  comp i j k m s t r h g d u := by
    apply select_comp
    · intro e v _
      rw [(last_union p h g d u e).2 v]
    · intro e v _
      rw [(last_union p h g d u e).1 v]

lemma coherent_restrict (z : Family n X.val Y.val) (f : l ⟶ n) :
    CoherentSimplex.restrict f (coherent p X Y z) =
    coherent (f ≫ p) X Y ((stdSimplex.map f ▷ _) ≫ z) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  change action p X Y z (admissible_image f h) = action (f ≫ p) X Y _ h
  unfold action
  congr 1
  funext e v
  erw [last_image p f h e,Functor.map_comp,comp_whiskerRight,Category.assoc]

abbrev lifted := SSet.uliftFunctor.{u+1,u}.obj (Mapping X.val Y.val)

def family (z : (Mapping X.val Y.val).obj (op n)) : Family n X.val Y.val :=
  (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm z)

lemma family_natural (z : (Mapping X.val Y.val).obj (op n)) (f : l ⟶ n) :
    family X Y ((Mapping X.val Y.val).map f.op z) =
    (stdSimplex.map f ▷ _) ≫ family X Y z := by
  unfold family
  rw [← yonedaEquiv_symm_naturality_left, uncurry_natural_left]
  rfl

def prism : Δ[1] ⊗ lifted X Y ⟶ Spaces.{u} where
  app n := ↾fun z => coherent (stdSimplex.objEquiv z.1) X Y (family X Y z.2.down)
  naturality := by
    intro n m f
    ext z
    exact (congrArg (coherent (f.unop ≫ stdSimplex.objEquiv z.1) X Y)
      (family_natural X Y z.2.down f.unop)).trans
      (coherent_restrict _ X Y _ f.unop).symm

lemma vertex_eq (x : Vertex Spaces.{u}) : x = spaceSimplex (x.ob 0) ⦋0⦌ := by
  apply LongHom.row_ext
  · funext i
    have e : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [e]; rfl
  intro a b m s h
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
  have e : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst a
  apply heq_of_eq
  funext t
  exact x.unit _ _ _ h (LongHom.singletonFlag h) t

def reverse (x y : Vertex Spaces.{u}) :
    lifted (x.ob 0) (y.ob 0) ⟶ mappingSpace x y := by
  refine makePath (SSet.const PUnit.unit) (prism (x.ob 0) (y.ob 0)) ⟨?_,?_⟩
  · ext n z
    change spaceSimplex (x.ob 0) n.unop =
      CoherentSimplex.restrict (n.unop.const ⦋0⦌ 0) x
    exact congrArg (CoherentSimplex.restrict (n.unop.const ⦋0⦌ 0)) (vertex_eq x).symm
  · ext n z
    change spaceSimplex (y.ob 0) n.unop =
      CoherentSimplex.restrict (n.unop.const ⦋0⦌ 0) y
    exact congrArg (CoherentSimplex.restrict (n.unop.const ⦋0⦌ 0)) (vertex_eq y).symm

open HomotopicalAlgebra GeoVolumeTwo.MotKan

lemma liftKan (A : SSet.{u}) [A.KanComplex] :
    (SSet.uliftFunctor.{u+1,u}.obj A).KanComplex := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {p _} _ => ?_⟩
  let q : (horn _ i : SSet.{u}) ⟶ A :=
    { app m := ↾fun z => (p.app m ⟨⟨z.val.down⟩,z.property⟩).down
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.down (NatTrans.naturality_apply p f ⟨⟨z.val.down⟩,z.property⟩) }
  obtain ⟨r,e⟩ := extendKan _ (anodyneExtensions.horn_ι i) q
  let R : Δ[_] ⟶ SSet.uliftFunctor.{u+1,u}.obj A :=
    { app m := ↾fun z => ⟨r.app m ⟨z.down⟩⟩
      naturality := by
        intro m l f
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply r f ⟨z.down⟩) }
  refine ⟨⟨R,?_,by subsingleton⟩⟩
  ext m z
  exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app e m)
    ⟨⟨z.val.down⟩,z.property⟩)

variable {A B : SSet.{u}}

lemma retractWeak [A.KanComplex] [B.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i)
    (r : B ⟶ A) (e : i ≫ r = 𝟙 _) : Mot.WeakEquivalence r := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData r
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht := liftComposite (i ≫ q.i) q.p (anodyneExtensions.comp_mem _ _ hi q.hi)
    (by rw [Category.assoc,q.fac,e]; exact anodyneIso _ (anodyneExtensions.of_isIso _))
  rw [← q.fac,weakIso]
  exact (anodyneIso _ q.hi).comp (trivialIso _ ht)

lemma invertWeak [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (hf : Mot.WeakEquivalence f) :
    ∃ g : B ⟶ A, Mot.WeakEquivalence g := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData f
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht := liftComposite q.i q.p q.hi (by rw [q.fac]; exact (weakIso f).mp hf)
  have : HasLiftingProperty (Limits.initial.to B) q.p :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to _) (Limits.initial.to B) q.p (𝟙 B) := ⟨by simp⟩
  obtain ⟨r,_,hr,_⟩ := deform q.i q.hi
  exact ⟨sq.lift ≫ r,(weakIso _).mpr ((sectionIso _ ht _ sq.fac_right).comp
    ((weakIso r).mp (retractWeak q.i q.hi r hr)))⟩

lemma liftedKan : (lifted X Y).KanComplex := by
  have : Y.val.KanComplex := Y.property
  exact liftKan _

lemma from_reverse (h : ∀ x y : Vertex Spaces.{u}, Mot.WeakEquivalence (reverse x y)) :
    MappingEnriched.Expected.homSpaces.{u} := by
  intro x y
  have := kan x y
  have := liftedKan (x.ob 0) (y.ob 0)
  exact ⟨kan x y, invertWeak _ (h x y)⟩

section Detect
variable (d : ℕ)

def cut : ⦋d+1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i.val ≤ d then 0 else 1, by
    intro i j ij
    change i.val ≤ j.val at ij
    dsimp only
    split <;> split <;> first | decide | omega⟩

def collapse : ⦋d+1⦌ ⟶ ⦋d⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min i.val d,by simp⟩,
    fun _ _ h => Fin.mk_le_mk.mpr (min_le_min_right _ h)⟩

def staircase : Flag ⦋d+1⦌ ⦋d⦌ :=
  fun i => {j | j.val ≤ i.val ∨ j = Fin.last (d+1)}

lemma stair_ok : Admissible 0 (Fin.last (d+1)) (staircase d) := by
  refine ⟨fun i j ij _ h => Or.imp (fun h => h.trans ij) id h,fun i =>
    ⟨Or.inl (Nat.zero_le _),Or.inr rfl,fun j _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

lemma cut_start : (cut d).toOrderHom 0 = 0 := ite_eq_left (e := 1) (Nat.zero_le d)
lemma cut_end : (cut d).toOrderHom (Fin.last (d+1)) = 1 :=
  ite_eq_right (Nat.not_succ_le_self _)

lemma recover : lastLower (cut d) (stair_ok d) (cut_start d) ≫ collapse d = 𝟙 _ := by
  ext i : 3
  have w := last_spec (cut d) (stair_ok d) (cut_start d) i
  have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have e := w.unique (b := i.castSucc) (by
    refine ⟨⟨Or.inl le_rfl,ite_eq_left hi⟩,?_⟩
    rintro j ⟨hj|hj,ej⟩
    · exact hj
    · rw [hj,cut_end] at ej
      contradiction)
  change (collapse d).toOrderHom _ = i
  rw [e]
  exact Fin.ext (min_eq_left hi)
end Detect

lemma select_inj {i j : Fin 2} {h : i ≤ j} {f g : Cross X Y i j m}
    (e : i = 0) (v : j = 1) (w : select X Y i j h f = select X Y i j h g) :
    f e v = g e v := by subst i; subst j; exact w

lemma act_heq {U V : CoherentSimplex KanComplex.{u} false n} (w : U = V)
    (h : Admissible a b s) : HEq (U.act _ _ _ _ h) (V.act _ _ _ _ h) := by
  subst V; rfl

lemma detect (d : ℕ) (z w : (Mapping X.val Y.val).obj (op ⦋d⦌))
    (e : coherent (cut d) X Y (family X Y ((Mapping X.val Y.val).map (collapse d).op z)) =
         coherent (cut d) X Y (family X Y ((Mapping X.val Y.val).map (collapse d).op w))) :
    z = w := by
  rw [family_natural,family_natural] at e
  have q := select_inj X Y (cut_start d) (cut_end d)
    (eq_of_heq (act_heq e (stair_ok d)))
  rw [← Category.assoc,← Category.assoc,← comp_whiskerRight,
    ← Functor.map_comp,recover] at q
  change family X Y z = family X Y w at q
  exact SSet.yonedaEquiv.symm.injective
    (uncurry_injective ((cancel_epi (β_ _ _).hom).mp q))

lemma reverse_mono (x y : Vertex Spaces.{u}) : Mono (reverse x y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro z w h
  let X := x.ob 0
  let Y := y.ob 0
  have e : SSet.yonedaEquiv.symm z ≫ reverse x y =
      SSet.yonedaEquiv.symm w ≫ reverse x y := by
    apply SSet.yonedaEquiv.injective
    simpa only [yonedaEquiv_comp,Equiv.apply_symm_apply] using h
  have q := congrArg (fun f => uncurry (f ≫ forgetEndpoints x y)) e
  dsimp only at q
  rw [Category.assoc,Category.assoc] at q
  have k : reverse x y ≫ forgetEndpoints x y = curry (prism X Y) := rfl
  rw [k,uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry] at q
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋m.unop.len+1⦌))
    (show (Δ[1] ⊗ stdSimplex.{u+1}.obj m.unop).obj (op ⦋m.unop.len+1⦌) from (stdSimplex.objEquiv.symm (cut m.unop.len),stdSimplex.objEquiv.symm (collapse m.unop.len)))
  apply ULift.ext
  exact detect X Y m.unop.len z.down w.down v

/-- For Kan targets it is enough to treat strictly commuting boundary squares. -/
lemma weak_of_boundary [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (h : Kan.WeakTest f) :
    Mot.WeakEquivalence f := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData f
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  obtain ⟨r,H,_,h₀,h₁,_⟩ := deform q.i q.hi
  rw [← q.fac, ← (homotopyFibers q.i q.p q.hi).2, ← (fibers q.p).2]
  intro n
  constructor
  intro a b sq
  suffices Good q.p a by
    obtain ⟨d,hd,hp⟩ := this b sq.w
    exact ⟨⟨d,hd,hp⟩⟩
  apply (goodPath (b := (a ≫ r) ≫ q.i) q.p ((a ▷ _) ≫ H) (by rw [ι₀_comp_assoc,h₀,Category.comp_id])
    (by rw [ι₁_comp_assoc,h₁,Category.assoc])).mpr
  intro c hc
  rw [Category.assoc,q.fac] at hc
  obtain ⟨d,K,l,k,m,j⟩ := h n (a ≫ r) c hc
  obtain ⟨L,_,w,v⟩ := MotKan.prism (SSet.boundary n) q.p 0 (d ≫ q.i)
    (fst _ _ ≫ (a ≫ r) ≫ q.i) K (by rw [Category.assoc,q.fac]; exact k.symm)
    (by rw [j,Category.assoc,Category.assoc,q.fac]) (by rw [← Category.assoc ∂Δ[n].ι,l]; rfl)
  exact ⟨ι₁ ≫ L,by rw [← ι₁_comp_assoc,w,ι₁_fst_assoc],by rw [Category.assoc,v,m]⟩

theorem from_boundary (h : ∀ x y : Vertex Spaces.{u}, Kan.WeakTest (reverse x y)) :
    MappingEnriched.Expected.homSpaces.{u} := by
  apply from_reverse
  intro x y
  have := kan x y
  have := liftedKan (x.ob 0) (y.ob 0)
  exact weak_of_boundary _ (h x y)

lemma family_surj (f : Family n X.val Y.val) : ∃ z, family X Y z = f := by
  refine ⟨SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ f)),?_⟩
  rw [family,Equiv.symm_apply_apply,uncurry_curry,Iso.hom_inv_id_assoc]

lemma edgeFlag (m : SimplexCategory) :
    Admissible (n := ⦋1⦌) (m := m) 0 1 (fun _ => Set.univ) := by
  refine ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun j _ => ?_⟩⟩
  exact ⟨Fin.zero_le _,Fin.le_last _⟩

lemma allFlag {s : Flag ⦋1⦌ m} (h : Admissible 0 1 s) :
    s = fun _ => Set.univ := by
  funext i
  apply Set.eq_univ_of_forall
  intro j
  change Fin 2 at j
  fin_cases j
  · exact (h.2 i).1
  · exact (h.2 i).2.1

lemma edge_form (E : CoherentSimplex KanComplex.{u} false ⦋1⦌)
    (hx : E.ob 0 = X) (hy : E.ob 1 = Y) :
    ∃ z : Vertex (Mapping X.val Y.val), E = coherent (𝟙 ⦋1⦌) X Y
      (family X Y ((Mapping X.val Y.val).map (⦋1⦌.const ⦋0⦌ 0).op z)) := by
  subst X Y
  obtain ⟨z,hz⟩ := family_surj (E.ob 0) (E.ob 1) (E.act _ _ _ _ (edgeFlag ⦋0⦌))
  refine ⟨z,?_⟩
  rw [family_natural,hz]
  apply LongHom.row_ext
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  intro i j l s h
  change Fin 2 at i j
  fin_cases i <;> fin_cases j
  · apply heq_of_eq
    funext x
    exact E.unit _ _ _ h (LongHom.singletonFlag h) x
  · have e : Admissible 0 1 s := h
    have hs := allFlag e
    subst s
    apply heq_of_eq
    unfold LongHom.row
    exact congrArg (fun f : Family l (E.ob 0).val (E.ob 1).val => run f)
      (E.natural _ _ _ _ (edgeFlag ⦋0⦌) _ (l.const ⦋0⦌ 0) (edgeFlag l))
  · have bad : (1 : Fin 2) ≤ 0 := ((h.2 0).2.2 (h.2 0).1).2
    contradiction
  · apply heq_of_eq
    funext x
    exact E.unit _ _ _ h (LongHom.singletonFlag h) x

def along : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)

lemma along_epi : Epi along.{u} := by
  have h : fst _ _ ≫ along.{u} = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [along]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact epi_of_epi_fac h

lemma edge_end (H : Δ[1] ⊗ Δ[0] ⟶ Spaces.{u}) (x : Vertex Spaces.{u}) (i : Fin 2)
    (e : MappingCore.atEnd i _ ≫ H = SSet.const x) :
    (SSet.yonedaEquiv (along ≫ H)).ob i = x.ob 0 := by
  let f := ⦋0⦌.const ⦋1⦌ i
  have q := SSet.yonedaEquiv_naturality f (along ≫ H)
  rw [← Category.assoc,show stdSimplex.map f ≫ along.{u+1} = MappingCore.atEnd i _ by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _,e,yonedaEquiv_const] at q
  exact congrArg (fun z : Vertex Spaces.{u} => z.ob 0) q

lemma zero_lift (x y : Vertex Spaces.{u}) (b : Δ[0] ⟶ mappingSpace x y) :
    ∃ d, d ≫ reverse x y = b := by
  let H := uncurry (b ≫ forgetEndpoints x y)
  obtain ⟨l,r⟩ := condition b
  rw [comp_const] at l r
  obtain ⟨z,e⟩ := edge_form (x.ob 0) (y.ob 0) (SSet.yonedaEquiv (along ≫ H))
    (edge_end H x 0 l) (edge_end H y 1 r)
  let d : Δ[0] ⟶ lifted (x.ob 0) (y.ob 0) := SSet.yonedaEquiv.symm ⟨z⟩
  refine ⟨d,?_⟩
  apply over_ext
  · ext n t; rfl
  apply uncurry_injective
  change uncurry ((d ≫ reverse x y) ≫ forgetEndpoints x y) = H
  rw [Category.assoc,show reverse x y ≫ forgetEndpoints x y =
    curry (prism (x.ob 0) (y.ob 0)) from rfl,uncurry_natural_left,uncurry_curry]
  have := along_epi.{u+1}
  apply (cancel_epi along).mp
  apply SSet.yonedaEquiv.injective
  exact e.symm

lemma reverse_vertices (x y : Vertex Spaces.{u}) :
    Function.Bijective ((reverse x y).app (op ⦋0⦌)) := by
  have := reverse_mono x y
  refine ⟨(mono_iff_injective _).mp inferInstance,fun b => ?_⟩
  obtain ⟨d,e⟩ := zero_lift x y (SSet.yonedaEquiv.symm b)
  refine ⟨SSet.yonedaEquiv d,?_⟩
  simpa only [yonedaEquiv_comp,Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv e

lemma reverse_components_surj (x y : Vertex Spaces.{u}) :
    Function.Surjective (mapπ₀ (reverse x y)) := by
  intro c
  obtain ⟨b,rfl⟩ := π₀.mk_surjective c
  obtain ⟨a,rfl⟩ := (reverse_vertices x y).2 b
  exact ⟨π₀.mk a,rfl⟩

/-- Cancel an anodyne inclusion on the source side of a monomorphism.
This allows an induction attaching the cylinders of proper faces. -/
lemma cancel_anodyne {T : SSet.{u}} (j : T ⟶ A) (i : A ⟶ B) [Mono i]
    (hj : anodyneExtensions j) (h : anodyneExtensions (j ≫ i)) :
    anodyneExtensions i := by
  intro E S p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  have := h p hp
  constructor
  intro a b sq
  let q : CommSq (j ≫ a) (j ≫ i) p b := ⟨by rw [Category.assoc,sq.w,Category.assoc]⟩
  let t := CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j ∂Δ[1].ι
  have : HasLiftingProperty t.ι p := anodyneExtensions_pushoutObjObjι' t hj p hp
  obtain ⟨K,k,l,_,w⟩ := relativePath j p t a (i ≫ q.lift) (j ≫ a)
    (fst _ _ ≫ i ≫ b) rfl (by rw [← Category.assoc,q.fac_left])
    (by rw [ι₀_fst_assoc,sq.w]) (by rw [ι₁_fst_assoc,Category.assoc,q.fac_right])
    (by rw [Category.assoc,sq.w]; rfl)
  let e := asIso (Subcomplex.toRange i)
  obtain ⟨L,_,s,v⟩ := MotKan.prism (Subcomplex.range i) p 1 q.lift
    ((e.inv ▷ _) ≫ K) (fst _ _ ≫ b) (by rw [q.fac_right]; rfl)
    (by
      rw [Category.assoc,w]
      apply (cancel_epi (e.hom ▷ Δ[1])).mp
      rw [← Category.assoc,← comp_whiskerRight,e.hom_inv_id,id_whiskerRight,Category.id_comp]
      rfl)
    (by
      change ι₁ ≫ _ = _
      rw [ι₁_comp_assoc,l]
      apply (cancel_epi e.hom).mp
      rw [e.hom_inv_id_assoc]; rfl)
  have eq : (i ▷ _) ≫ L = K := by
    change ((e.hom ≫ (Subcomplex.range i).ι) ▷ _) ≫ L = _
    rw [comp_whiskerRight,Category.assoc,s,← Category.assoc,← comp_whiskerRight,
      e.hom_inv_id,id_whiskerRight,Category.id_comp]
  exact ⟨⟨ι₀ ≫ L,by rw [← ι₀_comp_assoc,eq,k],by rw [Category.assoc,v,ι₀_fst_assoc]⟩⟩

lemma endpoint_anodyne (T : SSet.{u}) (i : Fin 2) : anodyneExtensions (endpoint T i) := by
  intro E S p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  obtain ⟨L,h,k⟩ := transport p T i a b sq.w
  exact ⟨⟨L,h,k⟩⟩

lemma vertex_anodyne (i : Fin 2) : anodyneExtensions
    (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.{u}.symm i)) := by
  let v : Δ[0] ⟶ (Λ[1,i] : SSet.{u}) := SSet.const (hornPoint i)
  let w := stdSimplex.isTerminalObj₀.from (Λ[1,i] : SSet.{u})
  have : IsIso v := by
    refine ⟨w,stdSimplex.isTerminalObj₀.hom_ext _ _,?_⟩
    ext m z
    apply Subtype.ext
    exact (horn_val i _).trans (horn_val i z).symm
  exact anodyneExtensions.comp_mem v _ (anodyneExtensions.of_isIso v)
    (anodyneExtensions.horn_ι i)

open CategoryTheory.Limits

/-- The free end of a mapping cylinder is anodyne if both spaces admit
compatible anodyne basepoints. -/
lemma cylinder_top {Q D W : SSet.{u}} (f : Q ⟶ D) (b : D ⟶ W) (c : Q ⊗ Δ[1] ⟶ W)
    (po : IsPushout f ι₀ b c) (v : Δ[0] ⟶ Q)
    (hv : anodyneExtensions v) (hd : anodyneExtensions (v ≫ f)) [Mono (ι₁ ≫ c)] :
    anodyneExtensions (ι₁ ≫ c) := by
  have hb : anodyneExtensions b :=
    anodyneExtensions.of_isPushout po (endpoint_anodyne Q 0)
  let time : W ⟶ Δ[1] := po.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (snd _ _) (by rw [comp_const]; rfl)
  let line : Δ[1] ⟶ W := lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ c
  have ht : line ≫ time = 𝟙 _ := by
    unfold line time
    rw [Category.assoc,po.inr_desc,lift_snd]
  have : Mono line := mono_of_mono_fac ht
  have e (i : Fin 2) :
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ line = v ≫ endpoint Q i ≫ c := by
    unfold line
    rw [← Category.assoc,← Category.assoc v]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _),Category.id_comp]
      rfl
    · rfl
  have hl : anodyneExtensions line := by
    apply cancel_anodyne _ _ (vertex_anodyne 0)
    rw [e]
    change anodyneExtensions (v ≫ ι₀ ≫ c)
    rw [← po.w,← Category.assoc]
    exact anodyneExtensions.comp_mem _ _ hd hb
  apply cancel_anodyne v _ hv
  exact (e 1) ▸ anodyneExtensions.comp_mem _ line (vertex_anodyne 1) hl

namespace Faces
open SSet.Subcomplex

variable {W : SSet.{u}} (T : W.Subcomplex)

def Inc (U V : W.Subcomplex) : Prop := ∃ h : U ≤ V, anodyneExtensions (homOfLE h)

def Covered (P : W.Subcomplex) : Prop :=
  Inc (T ⊓ P) P

lemma attach {U P : W.Subcomplex} (h : Covered U P) :
    Inc U (U ⊔ P) := by
  have sq : Subcomplex.BicartSq (U ⊓ P) U P (U ⊔ P) := ⟨rfl,rfl⟩
  exact ⟨le_sup_left,anodyneExtensions.of_isPushout (Subcomplex.BicartSq.isPushout sq) h.choose_spec⟩

lemma union (P Q : W.Subcomplex) (p : Covered T P) (q : Covered T Q)
    (r : Covered T (P ⊓ Q)) : Covered T (P ⊔ Q) := by
  let A := T ⊓ (P ⊔ Q)
  have h : Covered A P := by
    unfold Covered A
    rw [inf_assoc,inf_eq_right.mpr (show P ≤ P ⊔ Q from le_sup_left)]
    exact p
  have k : Covered (A ⊔ P) Q := by
    have w : Covered (T ⊓ Q) (P ⊓ Q) := by
      unfold Covered
      rw [inf_assoc,inf_eq_right.mpr inf_le_right]
      exact r
    have v := attach w
    have e : (T ⊓ Q) ⊔ (P ⊓ Q) = (A ⊔ P) ⊓ Q := by
      unfold A
      ext m z
      change (_ ∧ _) ∨ (_ ∧ _) ↔ ((_ ∧ (_ ∨ _)) ∨ _) ∧ _
      tauto
    rw [e] at v
    exact ⟨inf_le_right,cancel_anodyne _ _ v.choose_spec q.choose_spec⟩
  have l := attach k
  have e : A ⊔ P ⊔ Q = P ⊔ Q := by
    rw [sup_assoc,sup_eq_right.mpr (show A ≤ P ⊔ Q from inf_le_right)]
  rw [e] at l
  exact ⟨inf_le_right,anodyneExtensions.comp_mem _ _ (attach h).choose_spec l.choose_spec⟩

lemma finite_union {I : Type} (F : Set I → W.Subcomplex)
    (eq : ∀ s t, F (s ∩ t) = F s ⊓ F t)
    (J : Finset (Set I)) (h : ∀ s ∈ J, ∀ t ⊆ s, Covered T (F t)) :
    Covered T (J.sup F) := by
  classical
  induction J using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.sup_empty,Covered,inf_bot_eq]
    exact ⟨le_rfl,anodyneExtensions.of_isIso (𝟙 _)⟩
  | @insert s J hs ih =>
    rw [Finset.sup_insert]
    refine union T _ _ (h s (by simp) _ le_rfl)
      (ih F eq (fun t ht => h t (Finset.mem_insert_of_mem ht))) ?_
    have w : F s ⊓ J.sup F = J.sup (fun t => F (s ∩ t)) := by
      simp_rw [eq]
      clear h ih hs
      induction J using Finset.induction_on with
      | empty => simp
      | insert a U _ hu =>
        rw [Finset.sup_insert,Finset.sup_insert,← hu]
        ext m z
        change _ ∧ (_ ∨ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
        tauto
    rw [w]
    apply ih
    · intro a b
      rw [← eq]
      congr 1
      ext
      simp only [Set.mem_inter_iff]
      tauto
    · intro a _ t ht
      exact h s (by simp) _ Set.inter_subset_left

lemma relative {I : Type} (F : Set I → W.Subcomplex)
    (eq : ∀ s t, F (s ∩ t) = F s ⊓ F t)
    (J : Finset (Set I)) (h : ∀ s ∈ J, ∀ t ⊆ s, Covered T (F t))
    (ht : anodyneExtensions T.ι) : anodyneExtensions (T ⊔ J.sup F).ι :=
  cancel_anodyne _ _ (attach (finite_union T F eq J h)).choose_spec ht

end Faces

namespace Contraction

def Movable (v : Δ[0] ⟶ A) (f : A ⟶ A) : Prop :=
  ∀ {E S : SSet.{u}} (p : E ⟶ S) [Fibration p] (a : Δ[0] ⟶ E) (b : A ⟶ S),
    a ≫ p = v ≫ b → ∃ d : A ⟶ E, v ≫ d = a ∧ d ≫ p = f ≫ b

lemma start (v : Δ[0] ⟶ A) : Movable v (stdSimplex.isTerminalObj₀.from _ ≫ v) := by
  intro E S p _ a b h
  refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ a,?_,by rw [Category.assoc,h,Category.assoc]⟩
  rw [← Category.assoc,stdSimplex.isTerminalObj₀.hom_ext (v ≫ _) (𝟙 _),Category.id_comp]

lemma finish (v : Δ[0] ⟶ A) (h : Movable v (𝟙 _)) : anodyneExtensions v := by
  intro E S p hp
  have : Fibration p := (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro a b sq
  obtain ⟨d,e,w⟩ := h p a b sq.w
  rw [Category.id_comp] at w
  exact ⟨⟨d,e,w⟩⟩

lemma step (v : Δ[0] ⟶ A) (H : A ⊗ Δ[1] ⟶ A)
    (fix : (v ▷ _) ≫ H = fst _ _ ≫ v) (i j : Fin 2)
    (h : Movable v (endpoint A i ≫ H)) : Movable v (endpoint A j ≫ H) := by
  intro E S p hp a b sq
  obtain ⟨d,e,w⟩ := h p a b sq
  have : Mono v := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let u := asIso (Subcomplex.toRange v)
  have r : u.inv ≫ v = (Subcomplex.range v).ι := by
    rw [← cancel_epi u.hom,u.hom_inv_id_assoc]
    rfl
  obtain ⟨L,_,s,l⟩ := MotKan.prism (Subcomplex.range v) p i d (fst _ _ ≫ u.inv ≫ a)
    (H ≫ b) (by rw [w,Category.assoc]) (by
      rw [Category.assoc,Category.assoc,sq,← Category.assoc u.inv,r,
        ← Category.assoc ((Subcomplex.range v).ι ▷ _)]
      have z : ((Subcomplex.range v).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (Subcomplex.range v).ι := by
        rw [← r,comp_whiskerRight,Category.assoc,fix]; rfl
      rw [z,Category.assoc])
    (by rw [← r,Category.assoc,e]; rfl)
  refine ⟨endpoint _ j ≫ L,?_,by rw [Category.assoc,l,Category.assoc]⟩
  change u.hom ≫ (endpoint _ j ≫ ((Subcomplex.range v).ι ▷ _)) ≫ L = _
  rw [Category.assoc _ _ L,s]
  change u.hom ≫ u.inv ≫ a = _
  exact u.hom_inv_id_assoc _

lemma simplex (d : ℕ) : anodyneExtensions
    (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.{u} (n := d) |>.symm 0)) := by
  let v : Δ[0] ⟶ (Δ[d] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  apply finish v
  have h : Movable v (ι₀ ≫ shrink d) := by
    rw [shrink_zero]
    exact start v
  have t : Movable v (ι₁ ≫ shrink d) := step v (shrink d) (by
    ext m z
    apply stdSimplex.ext
    intro k
    change (if stdSimplex.asOrderHom z.2 k = 0 then (0 : Fin (d+1)) else 0) = 0
    simp) 0 1 h
  rwa [shrink_one] at t
end Contraction

namespace Resolution

/-- The vertices a crossing flag visits on either side of the prism. -/
structure Chain (I : Type) (m : SimplexCategory) where
  sets : Index m → Set I
  mono : Monotone sets
  inhabited : (sets 0).Nonempty

variable {I J : Type} [LinearOrder I] [LinearOrder J]

namespace Chain

/-- Chains sharing a persistent vertex agree beyond it. On the upper
side the order is reversed. -/
def trim (a b : Chain I m) : Prop :=
  ∃ k ∈ a.sets 0, k ∈ b.sets 0 ∧
    ∀ i j, k < j → (j ∈ a.sets i ↔ j ∈ b.sets i)

lemma trim_refl (a : Chain I m) : trim a a := by
  obtain ⟨k,h⟩ := a.inhabited
  exact ⟨k,h,h,fun _ _ _ => Iff.rfl⟩

def restrict (a : Chain I m) (f : l ⟶ m) : Chain I l where
  sets := a.sets ∘ f.toOrderHom
  mono := a.mono.comp f.toOrderHom.monotone
  inhabited := a.inhabited.mono (a.mono (Fin.zero_le _))

lemma trim.restrict {a b : Chain I m} (h : trim a b) (f : l ⟶ m) :
    trim (a.restrict f) (b.restrict f) := by
  obtain ⟨k,ha,hb,e⟩ := h
  exact ⟨k,a.mono (Fin.zero_le _) ha,b.mono (Fin.zero_le _) hb,fun _ => e _⟩

def map (a : Chain I m) (f : I →o J) : Chain J m where
  sets i := f '' a.sets i
  mono _ _ e := Set.image_mono (a.mono e)
  inhabited := a.inhabited.image f

lemma trim.map {a b : Chain I m} (h : trim a b) (f : I →o J) :
    trim (a.map f) (b.map f) := by
  obtain ⟨k,ha,hb,e⟩ := h
  refine ⟨f k,Set.mem_image_of_mem _ ha,Set.mem_image_of_mem _ hb,fun i j lt => ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,(e i x (lt_of_not_ge fun w => lt.not_ge (f.monotone w))).mp hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,(e i x (lt_of_not_ge fun w => lt.not_ge (f.monotone w))).mpr hx,rfl⟩

/-- Interpolate between two adjacent clamps by adjoining the other
image after the change of time coordinate. -/
def join (a : Chain I m) (f g : I →o I) (t : m ⟶ ⦋1⦌) : Chain I m where
  sets i := (f '' a.sets i) ∪ {x | t.toOrderHom i = 1 ∧ x ∈ g '' a.sets i}
  mono := by
    rintro i j h x (hx|⟨e,hx⟩)
    · exact Or.inl (Set.image_mono (a.mono h) hx)
    · have w := t.toOrderHom.monotone h
      rw [e] at w
      exact Or.inr ⟨le_antisymm (Fin.le_last _) w,Set.image_mono (a.mono h) hx⟩
  inhabited := (a.inhabited.image f).mono Set.subset_union_left

lemma trim.join {a b : Chain I m} (h : trim a b) (f g : I →o I)
    (adj : ∀ i j, i < j → g i ≤ f j ∨ g i = g j) (t : m ⟶ ⦋1⦌) :
    trim (a.join f g t) (b.join f g t) := by
  obtain ⟨k,ha,hb,e⟩ := h
  refine ⟨f k,Or.inl (Set.mem_image_of_mem _ ha),Or.inl (Set.mem_image_of_mem _ hb),
    fun i j lt => ?_⟩
  have aux (p : I →o I) (w : ∀ x, x < k → p x ≤ f k ∨ p x = p k) :
      j ∈ p '' a.sets i ↔ j ∈ p '' b.sets i := by
    by_cases v : j = p k
    · subst j
      exact iff_of_true (Set.mem_image_of_mem _ (a.mono (Fin.zero_le i) ha))
        (Set.mem_image_of_mem _ (b.mono (Fin.zero_le i) hb))
    have eq (x) (hx : p x = j) : x ∈ a.sets i ↔ x ∈ b.sets i := by
      apply e
      rcases lt_trichotomy x k with h'|rfl|h'
      · rcases w x h' with w'|w'
        · exact False.elim (lt.not_ge (hx ▸ w'))
        · exact False.elim (v (hx.symm.trans w'))
      · exact False.elim (v hx.symm)
      · exact h'
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,(eq x rfl).mp hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,(eq x rfl).mpr hx,rfl⟩
  exact or_congr (aux f (fun _ w => Or.inl (f.monotone w.le))) (and_congr_right fun _ => aux g (adj · k))
end Chain

structure Raw (n m : SimplexCategory) where
  lo : Chain (Index n) m
  hi : Chain (Index n)ᵒᵈ m
  sep : ∀ i j x y, x ∈ lo.sets i → y ∈ hi.sets j → x ≤ OrderDual.ofDual y

def Rel (a b : Raw n m) := a.lo.trim b.lo ∧ a.hi.trim b.hi

def Raw.restrict (a : Raw n m) (f : l ⟶ m) : Raw n l :=
  ⟨a.lo.restrict f,a.hi.restrict f,fun _ _ => a.sep _ _⟩

def Q (n : SimplexCategory) : SSet.{u} where
  obj m := ULift.{u} (Quot (Rel (n := n) (m := m.unop)))
  map f := ↾fun z => ⟨Quot.map (fun a => a.restrict f.unop)
    (fun _ _ h => ⟨h.1.restrict _,h.2.restrict _⟩) z.down⟩
  map_id := by
    intro m
    ext z
    obtain ⟨z⟩ := z
    induction z using Quot.ind with
    | _ a => rfl
  map_comp := by
    intro m l k f g
    ext z
    obtain ⟨z⟩ := z
    induction z using Quot.ind with
    | _ a => rfl

def low (n : SimplexCategory) (d : ℕ) : Index n →o Index n where
  toFun i := ⟨min i.val d, by omega⟩
  monotone' _ _ h := Fin.mk_le_mk.mpr (min_le_min_right _ h)

def high (n : SimplexCategory) (d : ℕ) : (Index n)ᵒᵈ →o (Index n)ᵒᵈ where
  toFun i := OrderDual.toDual ⟨max (OrderDual.ofDual i).val (n.len-d),by
    have := (OrderDual.ofDual i).isLt
    omega⟩
  monotone' _ _ h := Fin.mk_le_mk.mpr (max_le_max_right _ (show _ ≤ _ from Nat.le_of_succ_le_succ (Nat.succ_le_succ h)))

def Raw.move (a : Raw n m) (d : ℕ) : Raw n m where
  lo := a.lo.map (low n d)
  hi := a.hi.map (high n d)
  sep := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (show low n d x ≤ x from Nat.min_le_left _ _).trans
      ((a.sep _ _ _ _ hx hy).trans (Nat.le_max_left _ _))

def Raw.bridge (a : Raw n m) (d e : ℕ) (t : m ⟶ ⦋1⦌) : Raw n m where
  lo := a.lo.join (low n d) (low n e) t
  hi := a.hi.join (high n d) (high n e) t
  sep := by
    have aux (i j) (x y) (hx : x ∈ a.lo.sets i) (hy : y ∈ a.hi.sets j) (r s : ℕ) :
        low n r x ≤ OrderDual.ofDual (high n s y) :=
      (show low n r x ≤ x from Nat.min_le_left _ _).trans
        ((a.sep _ _ _ _ hx hy).trans (Nat.le_max_left _ _))
    rintro i j _ _ (⟨x,hx,rfl⟩|⟨_,x,hx,rfl⟩) (⟨y,hy,rfl⟩|⟨_,y,hy,rfl⟩) <;>
      exact aux i j x y hx hy _ _

def move (n : SimplexCategory) (d : ℕ) : Q.{u} n ⟶ Q n where
  app m := ↾fun z => ⟨Quot.map (fun a => Raw.move a d)
    (fun _ _ h => ⟨h.1.map _,h.2.map _⟩) z.down⟩
  naturality := by
    intro m l f
    ext z
    obtain ⟨z⟩ := z
    induction z using Quot.ind with
    | _ a => rfl

def bridge (n : SimplexCategory) (d e : ℕ) (h : e ≤ d+1) :
    Q.{u} n ⊗ Δ[1] ⟶ Q n where
  app m := ↾fun z => ⟨Quot.map (fun a => Raw.bridge a d e (stdSimplex.objEquiv z.2))
    (fun _ _ w => ⟨w.1.join _ _ (by
      intro i j ij
      change i.val < j.val at ij
      rw [Fin.ext_iff]
      change min i.val e ≤ min j.val d ∨ min i.val e = min j.val e
      omega) _,w.2.join _ _ (by
      intro i j ij
      change (OrderDual.ofDual j).val < (OrderDual.ofDual i).val at ij
      apply or_iff_not_imp_left.mpr
      intro w
      apply Fin.ext
      change ¬ (max (OrderDual.ofDual j).val (n.len-d) ≤ max (OrderDual.ofDual i).val (n.len-e)) at w
      change max (OrderDual.ofDual i).val (n.len-e) = max (OrderDual.ofDual j).val (n.len-e)
      omega) _⟩) z.1.down⟩
  naturality := by
    intro m l f
    ext z
    obtain ⟨⟨z⟩,t⟩ := z
    induction z using Quot.ind with
    | _ a => rfl

def corner (n m : SimplexCategory) : Raw n m where
  lo := ⟨fun _ => {0},monotone_const,Set.singleton_nonempty _⟩
  hi := ⟨fun _ => {OrderDual.toDual (Fin.last n.len)},monotone_const,Set.singleton_nonempty _⟩
  sep := by
    intro _ _ x y hx _
    have : x = 0 := hx
    rw [this]
    exact Fin.zero_le _

def point (n : SimplexCategory) : Δ[0] ⟶ Q.{u} n where
  app m := ↾fun _ => ⟨Quot.mk _ (corner n m.unop)⟩
  naturality := by intros; rfl

lemma raw_eq {x y : Raw n m} (a : x.lo.sets = y.lo.sets) (b : x.hi.sets = y.hi.sets) :
    x = y := by
  obtain ⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩ := x
  obtain ⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩ := y
  cases a; cases b; rfl

lemma bridge_zero (n : SimplexCategory) (d e : ℕ) (h : e ≤ d+1) :
    ι₀ ≫ bridge.{u} n d e h = move n d := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    suffices a.bridge d e (m.unop.const ⦋1⦌ 0) = a.move d by
      exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
    apply raw_eq <;> funext i <;> ext x <;>
      change (_ ∨ (0 : Fin 2) = 1 ∧ _) ↔ _ <;> simp [Raw.move,Chain.map]

lemma bridge_swap (n : SimplexCategory) (d e : ℕ) (h : e ≤ d+1) (k : d ≤ e+1) :
    ι₁ ≫ bridge.{u} n d e h = ι₁ ≫ bridge n e d k := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    suffices a.bridge d e (m.unop.const ⦋1⦌ 1) = a.bridge e d (m.unop.const ⦋1⦌ 1) by
      exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
    apply raw_eq <;> funext i <;> ext x <;>
      change (_ ∨ (1 : Fin 2) = 1 ∧ _) ↔ (_ ∨ (1 : Fin 2) = 1 ∧ _) <;> simp [or_comm]

lemma bridge_fix (n : SimplexCategory) (d e : ℕ) (h : e ≤ d+1) :
    (point.{u} n ▷ _) ≫ bridge n d e h = fst _ _ ≫ point n := by
  ext m z
  suffices (corner n m.unop).bridge d e (stdSimplex.objEquiv z.2) = corner n m.unop by
    exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
  have a (d) : low n d 0 = 0 := Fin.ext (Nat.zero_min d)
  have b (d) : high n d (OrderDual.toDual (Fin.last n.len)) = OrderDual.toDual (Fin.last n.len) :=
    Fin.ext (max_eq_left (Nat.sub_le _ _))
  apply raw_eq <;> funext i <;> ext x <;>
    simp [Raw.bridge,corner,Chain.join,a,b]

lemma move_zero (n : SimplexCategory) :
    move.{u} n 0 = stdSimplex.isTerminalObj₀.from _ ≫ point n := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    suffices a.move 0 = corner n m.unop by
      exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
    have l : (low n 0 : Index n → Index n) = fun _ => 0 := by
      funext i; exact Fin.ext (Nat.min_zero _)
    have r : (high n 0 : (Index n)ᵒᵈ → (Index n)ᵒᵈ) =
        fun _ => OrderDual.toDual (Fin.last n.len) := by
      funext i; exact Fin.ext (max_eq_right (Nat.le_of_lt_succ (OrderDual.ofDual i).isLt))
    apply raw_eq <;> funext i
    · exact (show low n 0 '' a.lo.sets i = {0} by
        rw [l,Set.Nonempty.image_const (a.lo.inhabited.mono (a.lo.mono (Fin.zero_le i)))])
    · change high n 0 '' a.hi.sets i = {_}
      rw [r,Set.Nonempty.image_const (a.hi.inhabited.mono (a.hi.mono (Fin.zero_le i)))]

lemma move_id (n : SimplexCategory) : move.{u} n n.len = 𝟙 _ := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    suffices a.move n.len = a by
      exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
    have l : (low n n.len : Index n → Index n) = id := by
      funext i; exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    have r : (high n n.len : (Index n)ᵒᵈ → (Index n)ᵒᵈ) = id := by
      funext i; exact Fin.ext (max_eq_left (by simp))
    apply raw_eq <;> funext i <;> simp [Raw.move,Chain.map,l,r]

theorem point_anodyne (n : SimplexCategory) : anodyneExtensions (point.{u} n) := by
  have aux (d : ℕ) : Contraction.Movable (point.{u} n) (move n d) := by
    induction d with
    | zero => rw [move_zero]; exact Contraction.start _
    | succ d ih =>
      have a : Contraction.Movable (point.{u} n) (ι₁ ≫ bridge n d (d+1) le_rfl) :=
        Contraction.step _ _ (bridge_fix n _ _ _) 0 1 (by
          change Contraction.Movable _ (ι₀ ≫ _)
          rw [bridge_zero]; exact ih)
      rw [bridge_swap _ _ _ _ (by omega)] at a
      rw [← bridge_zero n (d+1) d (by omega)]
      apply Contraction.step (point n) (bridge n (d+1) d (by omega)) (bridge_fix n _ _ _) 1 0
      exact a
  apply Contraction.finish
  rw [← move_id n]
  exact aux _

namespace Chain

lemma greatest [Finite I] (a : Chain I m) (i : Index m) :
    ∃ j, IsGreatest (a.sets i) j := by
  classical
  obtain ⟨x,hx⟩ := a.inhabited
  let F := (a.sets i).toFinite.toFinset
  have h : F.Nonempty := ⟨x,((a.sets i).toFinite.mem_toFinset).mpr (a.mono (Fin.zero_le i) hx)⟩
  exact ⟨F.max' h,((a.sets i).toFinite.mem_toFinset).mp (F.max'_mem _),
    fun j hj => F.le_max' j (((a.sets i).toFinite.mem_toFinset).mpr hj)⟩

variable [Finite I] [Finite J]

def peak (a : Chain I m) : Index m →o I where
  toFun i := (a.greatest i).choose
  monotone' i j e := (a.greatest j).choose_spec.2 (a.mono e (a.greatest i).choose_spec.1)

lemma peak_spec (a : Chain I m) (i : Index m) : IsGreatest (a.sets i) (a.peak i) :=
  (a.greatest i).choose_spec

lemma trim.peak_eq {a b : Chain I m} (h : trim a b) : a.peak = b.peak := by
  obtain ⟨k,ha,hb,e⟩ := h
  ext i
  apply le_antisymm
  · rcases le_or_gt (a.peak i) k with w|w
    · exact w.trans ((b.peak_spec i).2 (b.mono (Fin.zero_le _) hb))
    · exact (b.peak_spec i).2 ((e _ _ w).mp (a.peak_spec i).1)
  · rcases le_or_gt (b.peak i) k with w|w
    · exact w.trans ((a.peak_spec i).2 (a.mono (Fin.zero_le _) ha))
    · exact (a.peak_spec i).2 ((e _ _ w).mpr (b.peak_spec i).1)

lemma peak_map (a : Chain I m) (f : I →o J) (i : Index m) :
    (a.map f).peak i = f (a.peak i) := by
  apply ((a.map f).peak_spec i).unique
  refine ⟨Set.mem_image_of_mem _ (a.peak_spec i).1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact f.monotone ((a.peak_spec i).2 hx)

def support (a : Chain I m) : Set I := {x | a.peak 0 ≤ x ∧ ∃ i, x ∈ a.sets i}

lemma trim.support_eq {a b : Chain I m} (h : trim a b) : a.support = b.support := by
  have w := h.peak_eq
  obtain ⟨k,ha,hb,e⟩ := h
  unfold support
  rw [w]
  ext x
  refine and_congr_right fun hx => ?_
  rcases hx.eq_or_lt with eq|lt
  · subst x
    exact iff_of_true ⟨0,w ▸ (a.peak_spec 0).1⟩ ⟨0,(b.peak_spec 0).1⟩
  · exact exists_congr fun i => e i x (lt_of_le_of_lt ((b.peak_spec 0).2 hb) lt)

lemma peak_mem (a : Chain I m) (i : Index m) : a.peak i ∈ a.support :=
  ⟨a.peak.monotone (Fin.zero_le i),i,(a.peak_spec _).1⟩

lemma restrict_support (a : Chain I m) (f : l ⟶ m) :
    (a.restrict f).support ⊆ a.support := by
  rintro x ⟨h,i,hx⟩
  exact ⟨((a.restrict f).peak_spec 0).2 (a.mono (Fin.zero_le _) (a.peak_spec 0).1)
    |>.trans h,f.toOrderHom i,hx⟩

end Chain

def project (n : SimplexCategory) : Q.{u} n ⟶ stdSimplex.obj n where
  app m := ↾fun z => Quot.lift (fun a : Raw n m.unop =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk a.lo.peak))
      (fun a b h => by rw [h.1.peak_eq]) z.down
  naturality := by
    intro m l f
    ext z
    obtain ⟨z⟩ := z
    induction z using Quot.ind with
    | _ a =>
      apply stdSimplex.objEquiv.injective
      ext i : 3
      exact ((a.lo.restrict f.unop).peak_spec i).unique (a.lo.peak_spec _)

lemma point_project (d : ℕ) : point.{u} ⦋d⦌ ≫ project ⦋d⦌ =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m z
  apply stdSimplex.ext
  intro i
  exact ((corner ⦋d⦌ m.unop).lo.peak_spec i).1

def Raw.map (a : Raw n m) (f : n ⟶ l) : Raw l m where
  lo := a.lo.map f.toOrderHom
  hi := a.hi.map f.toOrderHom.dual
  sep := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact f.toOrderHom.monotone (a.sep i j x y hx hy)

def reindex (f : n ⟶ l) : Q.{u} n ⟶ Q l where
  app m := ↾fun z => ⟨Quot.map (fun a => Raw.map a f)
    (fun _ _ h => ⟨h.1.map _,h.2.map _⟩) z.down⟩
  naturality := by
    intro m k g
    ext z
    obtain ⟨z⟩ := z
    induction z using Quot.ind with
    | _ a => rfl

lemma reindex_project (f : n ⟶ l) :
    reindex.{u} f ≫ project l = project n ≫ stdSimplex.map f := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact a.lo.peak_map f.toOrderHom i

lemma reindex_id (n : SimplexCategory) : reindex.{u} (𝟙 n) = 𝟙 _ := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    suffices a.map (𝟙 n) = a by exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
    apply raw_eq <;> funext i <;> exact Set.image_id _

lemma reindex_comp {k : SimplexCategory} (f : n ⟶ l) (g : l ⟶ k) :
    reindex.{u} (f ≫ g) = reindex f ≫ reindex g := by
  ext m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    suffices a.map (f ≫ g) = (a.map f).map g by
      exact congrArg (fun x => ULift.up.{u} (Quot.mk Rel x)) this
    apply raw_eq <;> funext i
    · exact (Set.image_image g.toOrderHom f.toOrderHom (a.lo.sets i)).symm
    · exact (Set.image_image g.toOrderHom.dual f.toOrderHom.dual (a.hi.sets i)).symm

lemma Chain.fixed [Finite I] (a : Chain I m) (f : I →o I)
    (h : ∀ x ∈ a.support, f x = x) : (a.map f).trim a := by
  have e := h _ (a.peak_mem 0)
  refine ⟨a.peak 0,⟨_,(a.peak_spec 0).1,e⟩,(a.peak_spec 0).1,fun i j lt => ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    have k : a.peak 0 ≤ x := le_of_not_gt fun w => lt.not_ge ((f.monotone w.le).trans_eq e)
    rwa [h _ ⟨k,i,hx⟩]
  · exact fun hj => ⟨j,hj,h _ ⟨lt.le,i,hj⟩⟩

def support {m : SimplexCategoryᵒᵖ} (z : (Q.{u} n).obj m) : Set (Index n) :=
  Quot.lift (fun a : Raw n m.unop => a.lo.support ∪ OrderDual.ofDual '' a.hi.support)
    (fun a b h => by rw [h.1.support_eq,h.2.support_eq]) z.down

lemma support_restrict {m l : SimplexCategoryᵒᵖ} (z : (Q.{u} n).obj m) (f : m ⟶ l) :
    support ((Q n).map f z) ⊆ support z := by
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    exact Set.union_subset_union (a.lo.restrict_support f.unop)
      (Set.image_mono (a.hi.restrict_support f.unop))

lemma support_map {m : SimplexCategoryᵒᵖ} (z : (Q.{u} n).obj m) (f : n ⟶ l) :
    support ((reindex f).app m z) ⊆ Set.range f.toOrderHom := by
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    rintro _ (⟨_,i,x,_,rfl⟩|⟨_,⟨_,i,y,_,rfl⟩,rfl⟩)
    · exact ⟨x,rfl⟩
    · exact ⟨OrderDual.ofDual y,rfl⟩

lemma support_fixed {m : SimplexCategoryᵒᵖ} (z : (Q.{u} n).obj m) (f : n ⟶ n)
    (h : ∀ i ∈ support z, f.toOrderHom i = i) : (reindex f).app m z = z := by
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    apply ULift.ext
    exact Quot.sound (show Rel (a.map f) a from
      ⟨a.lo.fixed _ (fun x hx => h x (Or.inl hx)),
       a.hi.fixed f.toOrderHom.dual (fun x hx => h _ (Or.inr ⟨x,hx,rfl⟩))⟩)

lemma support_project {m : SimplexCategoryᵒᵖ} (z : (Q.{u} n).obj m) :
    Set.range (stdSimplex.objEquiv ((project n).app m z)).toOrderHom ⊆ support z := by
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ a =>
    rintro _ ⟨i,rfl⟩
    exact Or.inl (a.lo.peak_mem i)

namespace Cylinder

abbrev Piece (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :=
  (stdSimplex.{u}.obj n).obj m ⊕ (Q.{u} n ⊗ Δ[1]).obj m

inductive Glue (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    Piece.{u} n m → Piece.{u} n m → Prop where
  | base (z : (Q.{u} n).obj m) :
      Glue n m (.inl ((project n).app _ z)) (.inr (ι₀.app _ z))

def W (n : SimplexCategory) : SSet.{u} where
  obj m := Quot (Glue n m)
  map {m l} f := ↾fun z => Quot.map
    (Sum.map (fun x => (stdSimplex.obj n).map f x) (fun x => (Q n ⊗ Δ[1]).map f x))
    (by
      rintro _ _ ⟨x⟩
      simp only [Sum.map_inl,Sum.map_inr,← NatTrans.naturality_apply]
      exact Glue.base _) z
  map_id := by
    intro m
    ext z
    induction z using Quot.ind with
    | _ a => simp only [CategoryTheory.Functor.map_id]; cases a <;> rfl
  map_comp := by
    intro m l k f g
    ext z
    induction z using Quot.ind with
    | _ a => simp only [CategoryTheory.Functor.map_comp]; cases a <;> rfl

def base (n : SimplexCategory) : stdSimplex.{u}.obj n ⟶ W n where
  app _ := ↾fun x => Quot.mk _ (.inl x)
  naturality := by intros; rfl

def wall (n : SimplexCategory) : Q.{u} n ⊗ Δ[1] ⟶ W n where
  app _ := ↾fun x => Quot.mk _ (.inr x)
  naturality := by intros; rfl

lemma cases {m} (z : (W.{u} n).obj m) : (∃ a, z = (base n).app _ a) ∨
    (∃ a, z = (wall n).app _ a) := by
  induction z using Quot.ind with
  | _ a =>
    cases a with
    | inl b => exact Or.inl ⟨b,rfl⟩
    | inr b => exact Or.inr ⟨b,rfl⟩

lemma po (n : SimplexCategory) : IsPushout (project.{u} n) ι₀ (base n) (wall n) := by
  apply IsPushout.mk'
  · ext m z
    exact Quot.sound (Glue.base z)
  · intro T f g e h
    ext m z
    rcases cases z with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) a
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) a
  · intro T f g e
    let q : W n ⟶ T :=
      { app m := ↾fun z => Quot.lift (Sum.elim (fun x => f.app m x) (fun y => g.app m y))
          (by rintro _ _ ⟨x⟩; exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) x) z
        naturality := by
          intro m l α
          ext z
          rcases cases z with ⟨a,rfl⟩|⟨a,rfl⟩
          · exact NatTrans.naturality_apply f α a
          · exact NatTrans.naturality_apply g α a }
    exact ⟨q,rfl,rfl⟩

def free (n : SimplexCategory) : Q.{u} n ⟶ W n := ι₁ ≫ wall n

variable {m l : SimplexCategoryᵒᵖ}
def read (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    (W.{u} n).obj m → Option ((Q.{u} n).obj m) := by
  classical
  refine Quot.lift (Sum.elim (fun _ => none)
    (fun z => if z.2 = stdSimplex.const 1 1 m then some z.1 else none)) ?_
  rintro _ _ ⟨z⟩
  change none = if stdSimplex.const 1 0 m = stdSimplex.const 1 1 m then some z else none
  rw [ite_eq_right]
  intro e
  exact zero_ne_one (congrArg (fun v => stdSimplex.asOrderHom v 0) e)

lemma read_free (z : (Q.{u} n).obj m) : read n m ((free n).app _ z) = some z := by
  simp only [read,free,wall]
  exact ite_eq_left rfl

instance free_mono (n : SimplexCategory) : Mono (free.{u} n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y h
  exact Option.some.inj ((read_free x).symm.trans ((congrArg (read n m) h).trans (read_free y)))

lemma free_anodyne (n : SimplexCategory) : anodyneExtensions (free.{u} n) := by
  have : Mono (ι₁ ≫ wall.{u} n) := free_mono n
  apply cylinder_top (project n) (base n) (wall n) (po n) (point n) (point_anodyne n)
  cases n with
  | mk d => rw [point_project]; exact Contraction.simplex d

def act (f : n ⟶ n) : W.{u} n ⟶ W n :=
  (po n).desc (stdSimplex.map f ≫ base n) ((reindex f ▷ _) ≫ wall n) (by
    rw [← Category.assoc,← reindex_project,Category.assoc,(po n).w,ι₀_comp_assoc])

lemma act_base (f : n ⟶ n) : base.{u} n ≫ act f = stdSimplex.map f ≫ base n :=
  (po n).inl_desc _ _ _

lemma act_wall (f : n ⟶ n) : wall.{u} n ≫ act f = (reindex f ▷ _) ≫ wall n :=
  (po n).inr_desc _ _ _

lemma act_free (f : n ⟶ n) : free.{u} n ≫ act f = reindex f ≫ free n := by
  rw [free,Category.assoc,act_wall,ι₁_comp_assoc]

lemma zero_wall (z : (Q.{u} n).obj m) :
    (wall n).app m (z,stdSimplex.const 1 0 m) = (base n).app m ((project n).app m z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (po n).w.symm m) z

/-- On the glued end only the projected simplex counts towards support.
Elsewhere the support comes from both sides of the crossing flag. -/
def coords (z : (W.{u} n).obj m) : Set (Index n) := by
  classical
  refine Quot.lift (Sum.elim (fun x => Set.range (stdSimplex.objEquiv x).toOrderHom)
    (fun a => if a.2 = stdSimplex.const 1 0 m then
      Set.range (stdSimplex.objEquiv ((project n).app _ a.1)).toOrderHom else support a.1)) ?_ z
  rintro _ _ ⟨x⟩
  exact (ite_eq_left rfl).symm

lemma coords_base (x : (stdSimplex.{u}.obj n).obj m) :
    coords ((base n).app _ x) = Set.range (stdSimplex.objEquiv x).toOrderHom := rfl

lemma coords_wall (x : (Q.{u} n).obj m) (t : (Δ[1] : SSet.{u}).obj m)
    (h : t ≠ stdSimplex.const 1 0 m) : coords ((wall n).app _ (x,t)) = support x := by
  unfold coords
  exact ite_eq_right h

lemma coords_subset (x : (Q.{u} n).obj m) (t : (Δ[1] : SSet.{u}).obj m) :
    coords ((wall n).app _ (x,t)) ⊆ support x := by
  by_cases h : t = stdSimplex.const 1 0 m
  · rw [h,zero_wall,coords_base]
    exact support_project x
  · rw [coords_wall _ _ h]

lemma by_piece {P : (W.{u} n).obj m → Prop}
    (b : ∀ x, P ((base n).app _ x))
    (c : ∀ x t, t ≠ stdSimplex.const 1 0 m → P ((wall n).app _ (x,t))) :
    ∀ z, P z := by
  intro z
  rcases cases z with ⟨a,rfl⟩|⟨⟨x,t⟩,rfl⟩
  · exact b a
  by_cases h : t = stdSimplex.const 1 0 m
  · rw [h,zero_wall]; exact b _
  exact c x t h

lemma coords_map (f : m ⟶ l) (z : (W.{u} n).obj m) :
    coords ((W n).map f z) ⊆ coords z := by
  revert z
  apply by_piece
  · intro x
    rw [← NatTrans.naturality_apply,coords_base,coords_base]
    rintro _ ⟨i,rfl⟩
    exact ⟨f.unop.toOrderHom i,rfl⟩
  · intro x t h
    erw [← NatTrans.naturality_apply,coords_wall _ _ h]
    exact (coords_subset ((Q n).map f x) ((Δ[1] : SSet).map f t)).trans (support_restrict x f)

lemma coords_act (f : n ⟶ n) (z : (W.{u} n).obj m) :
    coords ((act f).app _ z) ⊆ Set.range f.toOrderHom := by
  revert z
  apply by_piece
  · intro x
    rw [← NatTrans.comp_app_apply,act_base,NatTrans.comp_app_apply,coords_base]
    rintro _ ⟨i,rfl⟩
    exact ⟨(stdSimplex.objEquiv x).toOrderHom i,rfl⟩
  · intro x t h
    erw [← NatTrans.comp_app_apply,act_wall,NatTrans.comp_app_apply]
    exact (coords_subset ((reindex f).app _ x) t).trans (support_map x f)

lemma coords_fixed (f : n ⟶ n) (z : (W.{u} n).obj m)
    (h : ∀ i ∈ coords z, f.toOrderHom i = i) : (act f).app _ z = z := by
  revert z
  apply by_piece
  · intro x h
    rw [← NatTrans.comp_app_apply,act_base,NatTrans.comp_app_apply]
    apply congrArg
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact h _ ⟨i,rfl⟩
  · intro x t e h
    rw [coords_wall x t e] at h
    erw [← NatTrans.comp_app_apply,act_wall,NatTrans.comp_app_apply]
    exact congrArg (fun y => (wall n).app _ (y,t)) (support_fixed x f h)

def face (s : Set (Index n)) : (W.{u} n).Subcomplex where
  obj _ := {z | coords z ⊆ s}
  map f z h := (coords_map f z).trans h

lemma face_inter (s t : Set (Index n)) :
    face.{u} (s ∩ t) = face s ⊓ face t := by
  ext m z
  exact Set.subset_inter_iff

def top (n : SimplexCategory) := Subcomplex.range (free.{u} n)

lemma top_anodyne (n : SimplexCategory) : anodyneExtensions (top.{u} n).ι := by
  unfold top
  exact cancel_anodyne (Subcomplex.toRange (free n)) _ (anodyneExtensions.of_isIso _) (free_anodyne n)

lemma retract_set (s : Set (Index n)) (h : s.Nonempty) :
    ∃ f : n ⟶ n, (∀ i ∈ s, f.toOrderHom i = i) ∧ Set.range f.toOrderHom ⊆ s := by
  classical
  have ne : s.toFinset.Nonempty := by simpa using h
  let a := s.toFinset.min' ne
  let b := s.toFinset.max' ne
  have ok : Admissible a b (m := ⦋0⦌) (fun _ => s) := by
    refine ⟨monotone_const,fun _ => ⟨Set.mem_toFinset.mp (Finset.min'_mem _ _),
      Set.mem_toFinset.mp (Finset.max'_mem _ _),fun i hi =>
      ⟨Finset.min'_le _ _ (Set.mem_toFinset.mpr hi),Finset.le_max' _ _ (Set.mem_toFinset.mpr hi)⟩⟩⟩
  obtain ⟨f,g,k⟩ := LongHom.retractFlag ok
  exact ⟨f,g 0,by rintro _ ⟨i,rfl⟩; exact (k i).choose_spec⟩

open SSet.Subcomplex

/-- Retract the whole cylinder onto a face by a monotone map fixing
its indices. This also preserves the free end. -/
lemma face_covered (s : Set (Index n)) : Faces.Covered (top.{u} n) (face s) := by
  by_cases h : s.Nonempty
  · obtain ⟨f,e,w⟩ := retract_set s h
    let P := face.{u} s
    let T := top.{u} n
    let r : W n ⟶ (P : SSet) :=
      { app m := ↾fun z => ⟨(act f).app _ z,(coords_act f z).trans w⟩
        naturality := by
          intro m l g
          ext z
          apply Subtype.ext
          exact NatTrans.naturality_apply (act f) g z }
    have fix : P.ι ≫ r = 𝟙 _ := by
      ext m z
      apply Subtype.ext
      exact coords_fixed f z.val (fun i hi => e _ (z.property hi))
    let k : (T : SSet) ⟶ ((T ⊓ P : (W n).Subcomplex) : SSet) :=
      { app m := ↾fun z => ⟨(act f).app _ z.val,by
          refine ⟨?_,(coords_act f _).trans w⟩
          obtain ⟨x,hx⟩ := z.property
          exact ⟨(reindex f).app _ x, by rw [← hx]; exact ConcreteCategory.congr_hom (NatTrans.congr_app (act_free f).symm m) x⟩⟩
        naturality := by
          intro m l g
          ext z
          apply Subtype.ext
          exact NatTrans.naturality_apply (act f) g z.val }
    refine ⟨inf_le_right,?_⟩
    intro E S p hp
    have := top_anodyne.{u} n p hp
    constructor
    intro a b sq
    let q : CommSq (k ≫ a) T.ι p (r ≫ b) :=
      ⟨by rw [Category.assoc,sq.w]; rfl⟩
    refine ⟨⟨P.ι ≫ q.lift,?_,by rw [Category.assoc,q.fac_right,← Category.assoc,fix,Category.id_comp]⟩⟩
    let l := Subcomplex.homOfLE (inf_le_left : T ⊓ P ≤ T)
    have lk : l ≫ k = 𝟙 _ := by
      ext m z
      apply Subtype.ext
      exact coords_fixed f z.val (fun i hi => e _ (z.property.2 hi))
    change (l ≫ T.ι) ≫ q.lift = _
    rw [Category.assoc,q.fac_left,← Category.assoc,lk,Category.id_comp]
  · have eq : face.{u} s = ⊥ := by
      apply le_bot_iff.mp
      intro m z
      revert z
      apply by_piece
      · intro x hx
        exact False.elim (h ⟨_,hx ⟨0,rfl⟩⟩)
      · intro x t ht hx
        change coords _ ⊆ s at hx
        rw [coords_wall _ _ ht] at hx
        obtain ⟨x⟩ := x
        induction x using Quot.ind with
        | _ a => exact False.elim (h ⟨_,hx (Or.inl (a.lo.peak_mem 0))⟩)
    rw [eq]
    simp only [Faces.Covered,inf_bot_eq]
    exact ⟨le_rfl,anodyneExtensions.of_isIso (𝟙 _)⟩

def sides (n : SimplexCategory) : (W.{u} n).Subcomplex where
  obj _ := {z | coords z ≠ Set.univ}
  map f z h := fun e => h (Set.eq_univ_of_univ_subset (e ▸ coords_map f z))

lemma side_anodyne (n : SimplexCategory) : anodyneExtensions (top.{u} n ⊔ sides n).ι := by
  classical
  let F := Finset.univ.filter (fun s : Set (Index n) => s ≠ Set.univ)
  have e : sides.{u} n = F.sup face := by
    apply le_antisymm
    · intro m z h
      have w := Finset.le_sup (f := face.{u}) (show coords z ∈ F by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact w m (show z ∈ (face (coords z)).obj m from fun _ h => h)
    · apply Finset.sup_le
      intro s hs m z hz
      exact fun h => (Finset.mem_filter.mp hs).2 (Set.eq_univ_of_univ_subset (h ▸
        (show coords z ⊆ s from hz)))
  rw [e]
  exact Faces.relative _ _ face_inter F (fun _ _ t _ => face_covered t) (top_anodyne n)

def flat (n : SimplexCategory) : W.{u} n ⟶ stdSimplex.obj n :=
  (po n).desc (𝟙 _) (fst _ _ ≫ project n) (by rw [Category.comp_id,ι₀_fst_assoc])

lemma base_flat (n : SimplexCategory) : base.{u} n ≫ flat n = 𝟙 _ := (po n).inl_desc _ _ _
lemma wall_flat (n : SimplexCategory) : wall.{u} n ≫ flat n = fst _ _ ≫ project n :=
  (po n).inr_desc _ _ _

lemma flat_subset (z : (W.{u} n).obj m) :
    Set.range (stdSimplex.objEquiv ((flat n).app m z)).toOrderHom ⊆ coords z := by
  revert z
  apply by_piece
  · intro x
    rw [← NatTrans.comp_app_apply,base_flat,coords_base]
    exact le_rfl
  · intro x t h
    erw [← NatTrans.comp_app_apply,wall_flat,coords_wall _ _ h]
    exact support_project x

variable (d : ℕ)

lemma flat_mem (z : (W.{u} ⦋d⦌).obj m) (h : coords z ≠ Set.univ) :
    (flat ⦋d⦌).app m z ∈ (SSet.boundary d).obj m := by
  apply mem_boundary_iff_notMem_range _ |>.mpr
  by_contra! e
  exact h (Set.eq_univ_of_forall (fun i => flat_subset z (e i)))

def restrictFlat : (sides ⦋d⦌ : SSet.{u}) ⟶ (∂Δ[d] : SSet) where
  app m := ↾fun z => ⟨(flat _).app _ z.val,flat_mem _ _ z.property⟩
  naturality := by
    intro m l g
    ext z
    apply Subtype.ext
    exact NatTrans.naturality_apply (flat _) g z.val

def proper (n : SimplexCategory) : (Q.{u} n).Subcomplex where
  obj _ := {z | support z ≠ Set.univ}
  map f z h := fun e => h (Set.eq_univ_of_univ_subset (e ▸ support_restrict z f))

def sideWall : (proper ⦋d⦌ : SSet.{u}) ⊗ Δ[1] ⟶ (sides ⦋d⦌ : SSet) where
  app m := ↾fun z => ⟨(wall _).app _ (z.1.val,z.2),fun e =>
    z.1.property (Set.eq_univ_of_univ_subset (e ▸ coords_subset z.1.val z.2))⟩
  naturality := by intros; rfl

def sideBase : (∂Δ[d] : SSet.{u}) ⟶ (sides ⦋d⦌ : SSet) where
  app m := ↾fun z => ⟨(base _).app _ z.val,by
    change coords _ ≠ _
    rw [coords_base]
    obtain ⟨i,hi⟩ := (mem_boundary_iff_notMem_range _).mp z.property
    exact fun e => hi (Set.eq_univ_iff_forall.mp e i)⟩
  naturality := by intros; rfl

def sideProject : (proper ⦋d⦌ : SSet.{u}) ⟶ (∂Δ[d] : SSet) :=
  ι₁ ≫ sideWall d ≫ restrictFlat d

lemma sideProject_ι : sideProject.{u} d ≫ ∂Δ[d].ι = (proper ⦋d⦌).ι ≫ project ⦋d⦌ := by
  change ((proper ⦋d⦌).ι ≫ ι₁ ≫ wall ⦋d⦌ ≫ flat ⦋d⦌) = _
  rw [wall_flat,ι₁_fst_assoc]

lemma sideWall_flat : sideWall.{u} d ≫ restrictFlat d = fst _ _ ≫ sideProject d := by
  rw [← cancel_mono ∂Δ[d].ι,Category.assoc,Category.assoc,sideProject_ι]
  change (((proper ⦋d⦌).ι ▷ _) ≫ wall ⦋d⦌ ≫ flat ⦋d⦌) = _
  rw [wall_flat]; rfl

lemma sideBase_flat : sideBase.{u} d ≫ restrictFlat d = 𝟙 _ := by
  rw [← cancel_mono ∂Δ[d].ι,Category.assoc,Category.id_comp]
  change ∂Δ[d].ι ≫ base ⦋d⦌ ≫ flat ⦋d⦌ = _
  rw [base_flat,Category.comp_id]

lemma extend (K : SSet.{u}) [K.KanComplex] (a : (∂Δ[d] : SSet) ⟶ K) (b : Q ⦋d⦌ ⟶ K)
    (h : (proper ⦋d⦌).ι ≫ b = sideProject d ≫ a) :
    ∃ (g : Δ[d] ⟶ K) (H : Q ⦋d⦌ ⊗ Δ[1] ⟶ K),
      ∂Δ[d].ι ≫ g = a ∧ ι₀ ≫ H = project _ ≫ g ∧ ι₁ ≫ H = b ∧
      ((proper ⦋d⦌).ι ▷ _) ≫ H = fst _ _ ≫ sideProject d ≫ a := by
  let T := Subcomplex.range (free.{u} ⦋d⦌)
  let P := sides.{u} ⦋d⦌
  let e := asIso (toRange (free.{u} ⦋d⦌))
  have sq : Subcomplex.BicartSq (T ⊓ P) T P (T ⊔ P) := ⟨rfl,rfl⟩
  let po' := Subcomplex.BicartSq.isPushout sq
  have w : Subcomplex.homOfLE sq.le₁₂ ≫ e.inv ≫ b =
      Subcomplex.homOfLE sq.le₁₃ ≫ restrictFlat d ≫ a := by
    ext m z
    obtain ⟨x,hx⟩ := z.property.1
    have t : support x ≠ Set.univ := by
      have v : coords z.val ≠ Set.univ := z.property.2
      rw [← hx] at v
      change coords ((wall _).app _ (x,stdSimplex.const 1 1 m)) ≠ _ at v
      rw [coords_wall _ _ (by
        intro eq
        exact one_ne_zero (congrArg (fun v => stdSimplex.asOrderHom v 0) eq))] at v
      exact v
    have r : (Subcomplex.homOfLE sq.le₁₂).app _ z = e.hom.app m x := Subtype.ext hx.symm
    have s : (Subcomplex.homOfLE sq.le₁₃).app _ z =
        (ι₁ ≫ sideWall d).app m ⟨x,t⟩ := Subtype.ext hx.symm
    change b.app m (e.inv.app m ((Subcomplex.homOfLE sq.le₁₂).app m z)) = (restrictFlat d ≫ a).app m ((Subcomplex.homOfLE sq.le₁₃).app m z)
    rw [r,s]
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply] at k
    rw [k]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) ⟨x,t⟩
  obtain ⟨L,r⟩ := extendKan _ (side_anodyne _) (po'.desc _ _ w)
  have s : P.ι ≫ L = restrictFlat d ≫ a := by
    change (Subcomplex.homOfLE sq.le₃₄ ≫ (T ⊔ P).ι) ≫ L = _
    erw [Category.assoc,r,po'.inr_desc]
  refine ⟨base _ ≫ L,wall _ ≫ L,?_,?_,?_,?_⟩
  · change sideBase d ≫ P.ι ≫ L = _
    rw [s,← Category.assoc,sideBase_flat,Category.id_comp]
  · rw [← Category.assoc,← (po _).w,Category.assoc]
  · change e.hom ≫ Subcomplex.homOfLE sq.le₂₄ ≫ (T ⊔ P).ι ≫ L = _
    erw [r,po'.inl_desc,e.hom_inv_id_assoc]
  · change sideWall d ≫ P.ι ≫ L = _
    rw [s,← Category.assoc,sideWall_flat,Category.assoc]

end Cylinder

variable (f : n ⟶ l)

def record (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    Raw l m where
  lo := ⟨fun i => f.toOrderHom '' lower p (s i),
    fun _ _ w => Set.image_mono (fun _ h' => ⟨h.1 w h'.1,h'.2⟩),
    ⟨_,a,⟨(h.2 0).1,e⟩,rfl⟩⟩
  hi := ⟨fun i => (fun x => OrderDual.toDual (f.toOrderHom x)) ''
      {x ∈ s i | p.toOrderHom x = 1},
    fun _ _ w => Set.image_mono (fun _ h' => ⟨h.1 w h'.1,h'.2⟩),
    ⟨_,b,⟨(h.2 0).2.1,v⟩,rfl⟩⟩
  sep := by
    rintro i j _ _ ⟨x,⟨_,hx⟩,rfl⟩ ⟨y,⟨_,hy⟩,rfl⟩
    apply f.toOrderHom.monotone
    by_contra! w
    have u := p.toOrderHom.monotone w.le
    rw [hx,hy] at u
    contradiction

lemma record_image {k : SimplexCategory} (g : k ⟶ n) {a b : Index k} {s : Flag k m}
    (h : Admissible a b s) (e : (g ≫ p).toOrderHom a = 0) (v : (g ≫ p).toOrderHom b = 1) :
    record p f (admissible_image g h) e v = record (g ≫ p) (g ≫ f) h e v := by
  apply raw_eq <;> funext i <;> ext x <;> constructor
  all_goals first
    | (rintro ⟨_,⟨⟨j,hj,rfl⟩,hj'⟩,rfl⟩; exact ⟨j,⟨hj,hj'⟩,rfl⟩)
    | (rintro ⟨j,⟨hj,hj'⟩,rfl⟩; exact ⟨_,⟨⟨j,hj,rfl⟩,hj'⟩,rfl⟩)

lemma record_peak (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    SimplexCategory.Hom.mk (record p f h e v).lo.peak = lastLower p h e ≫ f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply ((record p f h e v).lo.peak_spec i).unique
  refine ⟨⟨_,(last_spec p h e i).1,rfl⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact f.toOrderHom.monotone ((last_spec p h e i).2 hj)

lemma record_right (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (u : ∀ i, r i = s i ∪ t i)
    (e : p.toOrderHom a = 0) (w : p.toOrderHom b = 0) (v : p.toOrderHom c = 1) :
    Rel (record p f d e v) (record p f g w v) := by
  constructor
  · refine ⟨f.toOrderHom b,⟨b,⟨?_,w⟩,rfl⟩,⟨b,⟨(g.2 0).1,w⟩,rfl⟩,?_⟩
    · rw [u]; exact Or.inr (g.2 0).1
    intro i j lt
    constructor
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      rw [u] at hx
      exact ⟨x,⟨hx.resolve_left fun l => lt.not_ge (f.toOrderHom.monotone ((h.2 i).2.2 l).2),k⟩,rfl⟩
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      exact ⟨x,⟨by rw [u]; exact Or.inr hx,k⟩,rfl⟩
  · refine ⟨_,⟨c,⟨(d.2 0).2.1,v⟩,rfl⟩,⟨c,⟨(g.2 0).2.1,v⟩,rfl⟩,?_⟩
    intro i j _
    constructor
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      rw [u] at hx
      refine ⟨x,⟨hx.resolve_left fun l => ?_,k⟩,rfl⟩
      have z := p.toOrderHom.monotone ((h.2 i).2.2 l).2
      rw [k,w] at z; contradiction
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      exact ⟨x,⟨by rw [u]; exact Or.inr hx,k⟩,rfl⟩

lemma record_left (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (u : ∀ i, r i = s i ∪ t i)
    (e : p.toOrderHom a = 0) (w : p.toOrderHom b = 1) (v : p.toOrderHom c = 1) :
    Rel (record p f d e v) (record p f h e w) := by
  constructor
  · refine ⟨_,⟨a,⟨(d.2 0).1,e⟩,rfl⟩,⟨a,⟨(h.2 0).1,e⟩,rfl⟩,?_⟩
    intro i j _
    constructor
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      rw [u] at hx
      refine ⟨x,⟨hx.resolve_right fun l => ?_,k⟩,rfl⟩
      have z := p.toOrderHom.monotone ((g.2 i).2.2 l).1
      rw [k,w] at z; contradiction
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      exact ⟨x,⟨by rw [u]; exact Or.inl hx,k⟩,rfl⟩
  · refine ⟨OrderDual.toDual (f.toOrderHom b),⟨b,⟨?_,w⟩,rfl⟩,⟨b,⟨(h.2 0).2.1,w⟩,rfl⟩,?_⟩
    · rw [u]; exact Or.inl (h.2 0).2.1
    intro i j lt
    constructor
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      rw [u] at hx
      exact ⟨x,⟨hx.resolve_right fun l => lt.not_ge (f.toOrderHom.monotone ((g.2 i).2.2 l).1),k⟩,rfl⟩
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      exact ⟨x,⟨by rw [u]; exact Or.inl hx,k⟩,rfl⟩

def cls (a : Raw l m) : (Q.{u} l).obj (op m) := ⟨Quot.mk _ a⟩

def sample (B : Q l ⊗ Δ[1] ⟶ lifted X Y) (τ : n ⟶ ⦋1⦌) (h : Admissible a b s)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) : Family m X.val Y.val :=
  family X Y (B.app _ (cls (record p f h e v),
    stdSimplex.objEquiv.symm (lastLower p h e ≫ τ))).down

def realize (B : Q l ⊗ Δ[1] ⟶ lifted X Y) (τ : n ⟶ ⦋1⦌) :
    CoherentSimplex KanComplex false n where
  ob i := side X Y (p.toOrderHom i)
  act _ _ _ _ h := select X Y _ _ (ordered p h) (sample p X Y f B τ h)
  inv _ _ _ _ _ e := by contradiction
  natural i j m s h k α g := by
    apply select_nat
    intro e v
    have w : lastLower p g e = α ≫ lastLower p h e := by
      ext t : 3
      exact (last_spec p g e t).unique (last_spec p h e _)
    unfold sample
    rw [w,← family_natural]
    have q := NatTrans.naturality_apply B α.op
      (show (Q l ⊗ Δ[1]).obj (op m) from
        (cls (record p f h e v),stdSimplex.objEquiv.symm (lastLower p h e ≫ τ)))
    exact congrArg (fun z : (lifted X Y).obj (op k) => family X Y z.down) q
  unit _ _ _ h _ := select_unit X Y _ _ _
  comp i j k m s t r h g d u := by
    apply select_comp
    · intro e w v
      have q : cls.{u+1} (record p f d e v) = cls (record p f h e w) :=
        congrArg ULift.up (Quot.sound (record_left p f h g d u e w v))
      unfold sample
      rw [q,(last_union p h g d u e).2 w]
    · intro e w v
      have q : cls.{u+1} (record p f d e v) = cls (record p f g w v) :=
        congrArg ULift.up (Quot.sound (record_right p f h g d u e w v))
      unfold sample
      rw [q,(last_union p h g d u e).1 w]

lemma realize_restrict {k : SimplexCategory} (B : Q l ⊗ Δ[1] ⟶ lifted X Y)
    (τ : n ⟶ ⦋1⦌) (α : k ⟶ n) :
    CoherentSimplex.restrict α (realize p X Y f B τ) =
      realize (α ≫ p) X Y (α ≫ f) B (α ≫ τ) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  dsimp only [CoherentSimplex.restrict,realize]
  congr 1
  funext e v
  unfold sample
  erw [record_image p f α h e v,last_image p α h e,Category.assoc]

def square (B : Q l ⊗ Δ[1] ⟶ lifted X Y) :
    Δ[1] ⊗ (stdSimplex.obj l ⊗ Δ[1]) ⟶ Spaces.{u} where
  app m := ↾fun z => realize (stdSimplex.objEquiv z.1) X Y
    (stdSimplex.objEquiv z.2.1) B (stdSimplex.objEquiv z.2.2)
  naturality := by
    intro m k α
    ext z
    exact (realize_restrict _ _ _ _ _ _ _).symm

def path (x y : Vertex Spaces.{u}) (B : Q l ⊗ Δ[1] ⟶ lifted (x.ob 0) (y.ob 0)) :
    stdSimplex.obj l ⊗ Δ[1] ⟶ mappingSpace x y := by
  refine makePath (SSet.const PUnit.unit) (square _ _ B) ⟨?_,?_⟩
  · ext m z
    exact congrArg (CoherentSimplex.restrict (m.unop.const ⦋0⦌ 0)) (vertex_eq x).symm
  · ext m z
    exact congrArg (CoherentSimplex.restrict (m.unop.const ⦋0⦌ 0)) (vertex_eq y).symm

abbrev Panel (l : SimplexCategory) := Δ[1] ⊗ stdSimplex.{u+1}.obj l

structure Grid (l : SimplexCategory) (X Y : Space.{u}) where
  H : Panel.{u} l ⟶ Spaces.{u}
  bottom : MappingCore.atEnd 0 _ ≫ H = SSet.const (spaceSimplex X ⦋0⦌)
  upper : MappingCore.atEnd 1 _ ≫ H = SSet.const (spaceSimplex Y ⦋0⦌)

variable {X Y}

def tile (G : Grid l X Y) : CoherentSimplex KanComplex.{u} false n :=
  G.H.app _ (stdSimplex.objEquiv.symm p,stdSimplex.objEquiv.symm f)

lemma tile_nat (G : Grid l X Y) {k : SimplexCategory} (α : k ⟶ n) :
    tile (α ≫ p) (α ≫ f) G = CoherentSimplex.restrict α (tile p f G) :=
  by
    let z : (Panel.{u} l).obj (op n) := (stdSimplex.objEquiv.symm p,stdSimplex.objEquiv.symm f)
    exact NatTrans.naturality_apply G.H α.op z

lemma tile_side (G : Grid l X Y) (i : Fin 2) :
    tile (n.const ⦋1⦌ i) f G = spaceSimplex (side X Y i) n := by
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app G.bottom (op n)) (stdSimplex.objEquiv.symm f)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app G.upper (op n)) (stdSimplex.objEquiv.symm f)

lemma tile_ob (G : Grid l X Y) (i : Index n) : (tile p f G).ob i = side X Y (p.toOrderHom i) := by
  let α := ⦋0⦌.const n i
  have e : α ≫ p = ⦋0⦌.const ⦋1⦌ (p.toOrderHom i) := rfl
  have w := tile_nat p f G α
  rw [e,tile_side] at w
  exact congrArg (fun z => z.ob 0) w.symm

open LongHom

lemma tile_image (G : Grid l X Y) {k : SimplexCategory} (α : k ⟶ n)
    {a b : Index k} {s : Flag k m} (h : Admissible a b s) :
    HEq (row (tile (α ≫ p) (α ≫ f) G) h) (row (tile p f G) (admissible_image α h)) := by
  rw [tile_nat]; rfl

lemma same_tile (G : Grid l X Y) (h : Admissible a b s)
    (p' : n ⟶ ⦋1⦌) (f' : n ⟶ l)
    (e : ∀ t, ∀ i ∈ s t, p.toOrderHom i = p'.toOrderHom i)
    (v : ∀ t, ∀ i ∈ s t, f.toOrderHom i = f'.toOrderHom i) :
    HEq (row (tile p f G) h) (row (tile p' f' G) h) := by
  obtain ⟨r,u,k⟩ := retractFlag h
  have eq : r ≫ p = r ≫ p' := by
    ext i : 3
    obtain ⟨t,hx⟩ := k i
    exact e t _ hx
  have eq' : r ≫ f = r ≫ f' := by
    ext i : 3
    obtain ⟨t,hx⟩ := k i
    exact v t _ hx
  have aux (p : n ⟶ ⦋1⦌) (f : n ⟶ l) :
      HEq (row (tile (r ≫ p) (r ≫ f) G) h) (row (tile p f G) h) :=
    (tile_image p f G r h).trans (row_congr _ _ rfl (u 0 _ (h.2 0).1)
      (u 0 _ (h.2 0).2.1) (fix_image u))
  have w := aux p f
  rw [eq,eq'] at w
  exact w.symm.trans (aux p' f')

lemma side_row (G : Grid l X Y) (h : Admissible a b s)
    (e : p.toOrderHom a = p.toOrderHom b) :
    HEq (row (tile p f G) h) (id : Row (side X Y (p.toOrderHom a)) (side X Y (p.toOrderHom a)) m) := by
  have u := same_tile p f G h (n.const ⦋1⦌ (p.toOrderHom a)) f
    (fun t i hi => le_antisymm ((p.toOrderHom.monotone ((h.2 t).2.2 hi).2).trans_eq e.symm)
      (p.toOrderHom.monotone ((h.2 t).2.2 hi).1)) (fun _ _ _ => rfl)
  rw [tile_side] at u
  exact u

lemma drop_front {U V W Z : Space.{u}} (x : Row U V m) (y : Row V W m) (z : Row U W m)
    (e : U = Z) (d : V = Z) (h : HEq x (id : Row Z Z m)) (c : ∀ a, z a = y (x a)) :
    HEq z y := by
  subst U V
  have := eq_of_heq h
  subst x
  exact heq_of_eq (funext c)

lemma drop_back {U V W Z : Space.{u}} (x : Row U V m) (y : Row V W m) (z : Row U W m)
    (e : V = Z) (d : W = Z) (h : HEq y (id : Row Z Z m)) (c : ∀ a, z a = y (x a)) :
    HEq z x := by
  subst V W
  have := eq_of_heq h
  subst y
  exact heq_of_eq (funext c)

lemma middle (G : Grid l X Y) (h : Admissible a b s) (i j : Index n)
    (hi : i ∈ s 0) (hj : j ∈ s 0) (e : p.toOrderHom a = p.toOrderHom i)
    (d : p.toOrderHom j = p.toOrderHom b)
    (w : Admissible i j (part s i j)) :
    HEq (row (tile p f G) h) (row (tile p f G) w) := by
  have ai := ((h.2 0).2.2 hi).1
  have ib := ((h.2 0).2.2 hi).2
  have jb := ((h.2 0).2.2 hj).2
  have ij := ((w.2 0).2.2 (w.2 0).1).2
  have ha := part_ok h.1 (fun t => (h.2 t).1) (fun t => h.1 (Fin.zero_le t) hi) ai
  have hb := part_ok h.1 (fun t => h.1 (Fin.zero_le t) hi) (fun t => (h.2 t).2.1) ib
  have hc := part_ok h.1 (fun t => h.1 (Fin.zero_le t) hj) (fun t => (h.2 t).2.1) jb
  have eq (t) : s t = part s a i t ∪ part s i b t := by
    rw [← part_join s ai ib]
    exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm
  exact (drop_front (row (tile p f G) ha) (row _ hb) (row _ h) (tile_ob p f G a)
      (by rw [tile_ob, e]) (side_row p f G ha e)
      ((tile p f G).comp _ _ _ _ _ _ _ ha hb h eq)).trans
    (drop_back (row (tile p f G) w) (row _ hc) (row _ hb) (tile_ob p f G j)
      (by rw [tile_ob,d]) (side_row p f G hc d)
      ((tile p f G).comp _ _ _ _ _ _ _ w hc hb (part_join s ij jb)))

abbrev big (l : SimplexCategory) := ⦋l.len+1⦌

/-- Number a vertex by its horizontal coordinate plus its height.
On a crossing flag this embeds the distinct labels into the staircase
which changes height at the greatest lower coordinate. -/
def code : n ⟶ big l :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨(f.toOrderHom i).val + (p.toOrderHom i).val,by
    have u := (p.toOrderHom i).isLt
    change _ < 2 at u
    change _ < l.len+1+1
    omega⟩,by
    intro i j h
    exact Nat.add_le_add (f.toOrderHom.monotone h) (p.toOrderHom.monotone h)⟩

def level (k : Index l) : big l ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => if x.val ≤ k.val then 0 else 1,by
    intro x y h
    change x.val ≤ y.val at h
    dsimp only
    split <;> split <;> first | decide | omega⟩

def foldAt (k : Index l) : big l ⟶ l :=
  SimplexCategory.Hom.mk ⟨fun x => ⟨if x.val ≤ k.val then x.val else x.val - 1,by
    have u : x.val < l.len+1+1 := x.isLt
    split <;> omega⟩,by
    intro x y h
    change x.val ≤ y.val at h
    apply Fin.mk_le_mk.mpr
    dsimp only
    split <;> split <;> omega⟩

def pivot (a : Raw l m) := a.lo.peak (Fin.last m.len)

lemma record_code (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (t : Index m) (i : Index n) (hi : i ∈ s t) :
    let k := pivot (record p f h e v)
    (code p f ≫ level k).toOrderHom i = p.toOrderHom i ∧
    (code p f ≫ foldAt k).toOrderHom i = f.toOrderHom i := by
  let R := record p f h e v
  let k := pivot R
  have aux : p.toOrderHom i = 0 ∨ p.toOrderHom i = 1 := by
    exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) _
  change (if (f.toOrderHom i).val + (p.toOrderHom i).val ≤ k.val then 0 else 1) =
    p.toOrderHom i ∧ _
  constructor
  · rcases aux with w|w
    · have u : f.toOrderHom i ≤ k :=
        (R.lo.peak_spec _).2 ⟨i,⟨h.1 (Fin.le_last t) hi,w⟩,rfl⟩
      rw [w]; exact ite_eq_left u
    · have u : k ≤ f.toOrderHom i := R.sep _ t _ _ (R.lo.peak_spec _).1 ⟨i,⟨hi,w⟩,rfl⟩
      rw [w]; exact ite_eq_right (Nat.not_succ_le_self _ ∘ fun h => Nat.le_trans h u)
  · apply Fin.ext
    change (if (f.toOrderHom i).val + (p.toOrderHom i).val ≤ k.val then
      (f.toOrderHom i).val + (p.toOrderHom i).val else
      (f.toOrderHom i).val + (p.toOrderHom i).val - 1) = _
    rcases aux with w|w
    · have u : f.toOrderHom i ≤ k :=
        (R.lo.peak_spec _).2 ⟨i,⟨h.1 (Fin.le_last t) hi,w⟩,rfl⟩
      rw [w]; exact ite_eq_left u
    · have u : k ≤ f.toOrderHom i := R.sep _ t _ _ (R.lo.peak_spec _).1 ⟨i,⟨hi,w⟩,rfl⟩
      rw [w]; exact ite_eq_right (Nat.not_succ_le_self _ ∘ fun h => Nat.le_trans h u)

namespace Raw
variable (R : Raw l m)

def flag : Flag (big l) m := fun t =>
  Fin.castSucc '' R.lo.sets t ∪ (fun i => (OrderDual.ofDual i).succ) '' R.hi.sets t

def left : Index (big l) := (R.lo.peak 0).castSucc
def right : Index (big l) := (OrderDual.ofDual (R.hi.peak 0)).succ

lemma flag_mono : Monotone R.flag :=
  fun _ _ ij => Set.union_subset_union (Set.image_mono (R.lo.mono ij)) (Set.image_mono (R.hi.mono ij))

lemma left_mem (i) : R.left ∈ R.flag i :=
  Or.inl ⟨_,R.lo.mono (Fin.zero_le _) (R.lo.peak_spec 0).1,rfl⟩

lemma right_mem (i) : R.right ∈ R.flag i :=
  Or.inr ⟨_,R.hi.mono (Fin.zero_le _) (R.hi.peak_spec 0).1,rfl⟩

lemma left_le : R.left ≤ R.right :=
  Nat.le_succ_of_le (R.sep _ _ _ _ (R.lo.peak_spec 0).1 (R.hi.peak_spec 0).1)

def normal := part R.flag R.left R.right

lemma ok : Admissible R.left R.right R.normal :=
  part_ok R.flag_mono R.left_mem R.right_mem R.left_le

lemma low_le (t) (i) (h : i ∈ R.lo.sets t) : i ≤ pivot R :=
  (R.lo.peak_spec _).2 (R.lo.mono (Fin.le_last t) h)

lemma high_le (t) (i) (h : i ∈ R.hi.sets t) : pivot R ≤ OrderDual.ofDual i :=
  R.sep _ _ _ _ (R.lo.peak_spec _).1 h

lemma start : (level (pivot R)).toOrderHom R.left = 0 :=
  ite_eq_left (R.low_le _ _ (R.lo.peak_spec 0).1)

lemma stop : (level (pivot R)).toOrderHom R.right = 1 :=
  ite_eq_right (Nat.not_succ_le_self _ ∘ fun h => Nat.le_trans h (R.high_le _ _ (R.hi.peak_spec 0).1))

lemma normal_eq {S : Raw l m} (h : Rel R S) : R.normal = S.normal := by
  have leq : R.left = S.left := by unfold left; rw [h.1.peak_eq]
  have r : R.right = S.right := by unfold right; rw [h.2.peak_eq]
  have sub (U V : Raw l m) (w : Rel U V) (t) : U.normal t ⊆ V.flag t := by
    obtain ⟨i,hi,ki,e⟩ := w.1
    obtain ⟨j,hj,kj,d⟩ := w.2
    rintro _ ⟨(⟨x,hx,rfl⟩|⟨y,hy,rfl⟩),a,b⟩
    · refine Or.inl ⟨x,?_,rfl⟩
      have u : i ≤ x := ((U.lo.peak_spec 0).2 hi).trans (show U.lo.peak 0 ≤ x from a)
      rcases u.eq_or_lt with rfl|lt
      · exact V.lo.mono (Fin.zero_le _) ki
      · exact (e t x lt).mp hx
    · refine Or.inr ⟨y,?_,rfl⟩
      have u : j ≤ y := ((U.hi.peak_spec 0).2 hj).trans (Nat.le_of_succ_le_succ b)
      rcases u.eq_or_lt with rfl|lt
      · exact V.hi.mono (Fin.zero_le _) kj
      · exact (d t y lt).mp hy
  have sym {I : Type} [LinearOrder I] {a b : Chain I m} (e : a.trim b) : b.trim a := by
    obtain ⟨j,h,k,w⟩ := e
    exact ⟨j,k,h,fun _ _ t => (w _ _ t).symm⟩
  funext t
  exact Set.Subset.antisymm (fun i hi => ⟨sub R S h t hi,by rw [← leq,← r]; exact hi.2⟩)
    (fun i hi => ⟨sub S R ⟨sym h.1,sym h.2⟩ t hi,by rw [leq,r]; exact hi.2⟩)

end Raw

lemma flag_record (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    imageFlag (code p f) s = (record p f h e v).flag := by
  funext t
  ext j
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (p.toOrderHom i) with w|w
    · exact Or.inl ⟨_,⟨i,⟨hi,w⟩,rfl⟩,Fin.ext (by change _ = _ + (p.toOrderHom i).val; rw [w]; rfl)⟩
    · exact Or.inr ⟨_,⟨i,⟨hi,w⟩,rfl⟩,Fin.ext (by change _ = _ + (p.toOrderHom i).val; rw [w]; rfl)⟩
  · rintro (⟨_,⟨i,⟨hi,w⟩,rfl⟩,rfl⟩|⟨_,⟨i,⟨hi,w⟩,rfl⟩,rfl⟩) <;>
      exact ⟨i,hi,Fin.ext (by change _ + (p.toOrderHom i).val = _; rw [w]; rfl)⟩

def standard (G : Grid l X Y) (R : Raw l m) :=
  tile (level (pivot R)) (foldAt (pivot R)) G

lemma row_record (G : Grid l X Y) (h : Admissible a b s)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    let R := record p f h e v
    HEq (row (tile p f G) h) (row (standard G R) R.ok) := by
  let R := record p f h e v
  let k := pivot R
  let P := level k
  let F := foldAt k
  have q := record_code p f h e v
  have w := same_tile p f G h (code p f ≫ P) (code p f ≫ F)
    (fun t i hi => (q t i hi).1.symm) (fun t i hi => (q t i hi).2.symm)
  refine (w.trans (tile_image P F G (code p f) h)).trans ?_
  have ok : Admissible ((code p f).toOrderHom a) ((code p f).toOrderHom b) R.flag := by
    rw [show R.flag = _ from (flag_record p f h e v).symm]
    exact admissible_image _ h
  refine (row_congr _ ok rfl rfl rfl (flag_record p f h e v)).trans ?_
  exact middle P F G ok R.left R.right (R.left_mem _) (R.right_mem _)
    (((q 0 a (h.2 0).1).1.trans e).trans R.start.symm)
    (R.stop.trans ((q 0 b (h.2 0).2.1).1.trans v).symm) R.ok

lemma raw_move (G : Grid l X Y) (R : Raw l m) :
    ∃ g : Row X Y m, HEq g (row (standard G R) R.ok) :=
  moveRow (by unfold standard; rw [tile_ob,R.start]; rfl)
    (by unfold standard; rw [tile_ob,R.stop]; rfl) _

def value (G : Grid l X Y) (R : Raw l m) := (raw_move G R).choose

lemma value_eq (G : Grid l X Y) {R S : Raw l m} (h : Rel R S) :
    value G R = value G S := by
  have w : pivot R = pivot S := by unfold pivot; rw [h.1.peak_eq]
  exact eq_of_heq ((raw_move G R).choose_spec.trans
    ((row_congr R.ok S.ok (by unfold standard; rw [w])
      (by unfold Raw.left; rw [h.1.peak_eq]) (by unfold Raw.right; rw [h.2.peak_eq])
      (R.normal_eq h)).trans (raw_move G S).choose_spec.symm))

lemma value_record (G : Grid l X Y) (h : Admissible a b s)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    HEq (value G (record p f h e v)) (row (tile p f G) h) :=
  (raw_move _ _).choose_spec.trans (row_record p f G h e v).symm

lemma record_standard (R : Raw l m) :
    Rel (record (level (pivot R)) (foldAt (pivot R)) R.ok R.start R.stop) R := by
  let P := level (pivot R)
  let F := foldAt (pivot R)
  have lo (i : Index m) (x) (h : x ∈ R.lo.sets i) :
      P.toOrderHom x.castSucc = 0 ∧ F.toOrderHom x.castSucc = x :=
    ⟨ite_eq_left (R.low_le i x h),Fin.ext (ite_eq_left (R.low_le i x h))⟩
  have hi (i : Index m) (y) (h : y ∈ R.hi.sets i) :
      P.toOrderHom (OrderDual.ofDual y).succ = 1 ∧ F.toOrderHom (OrderDual.ofDual y).succ =
        OrderDual.ofDual y := by
    have w : ¬ (OrderDual.ofDual y).val + 1 ≤ (pivot R).val :=
      Nat.not_succ_le_self _ ∘ fun h' => Nat.le_trans h' (R.high_le i y h)
    exact ⟨ite_eq_right w,Fin.ext (ite_eq_right w)⟩
  constructor
  · refine ⟨R.lo.peak 0,⟨R.left,⟨(R.ok.2 0).1,R.start⟩,(lo 0 _ (R.lo.peak_spec _).1).2⟩,
      (R.lo.peak_spec _).1,fun i x lt => ?_⟩
    constructor
    · rintro ⟨_,⟨⟨(⟨j,hj,rfl⟩|⟨j,hj,rfl⟩),_⟩,e⟩,rfl⟩
      · exact (lo i j hj).2.symm ▸ hj
      · exact False.elim (zero_ne_one (e.symm.trans (hi i j hj).1))
    · intro hx
      refine ⟨x.castSucc,⟨⟨Or.inl ⟨x,hx,rfl⟩,lt.le,?_⟩,(lo i x hx).1⟩,(lo i x hx).2⟩
      exact Nat.le_succ_of_le (R.sep _ _ _ _ hx (R.hi.peak_spec 0).1)
  · refine ⟨R.hi.peak 0,⟨R.right,⟨(R.ok.2 0).2.1,R.stop⟩,
      congrArg OrderDual.toDual (hi 0 _ (R.hi.peak_spec _).1).2⟩,
      (R.hi.peak_spec _).1,fun i y lt => ?_⟩
    constructor
    · rintro ⟨_,⟨⟨(⟨j,hj,rfl⟩|⟨j,hj,rfl⟩),_⟩,e⟩,rfl⟩
      · exact False.elim (one_ne_zero (e.symm.trans (lo i j hj).1))
      · change OrderDual.toDual (F.toOrderHom (OrderDual.ofDual j).succ) ∈ R.hi.sets i
        rw [(hi i j hj).2]; exact hj
    · intro hy
      refine ⟨(OrderDual.ofDual y).succ,⟨⟨Or.inr ⟨y,hy,rfl⟩,?_,Nat.succ_le_succ lt.le⟩,
        (hi i y hy).1⟩,congrArg OrderDual.toDual (hi i y hy).2⟩
      exact Nat.le_succ_of_le (R.sep _ _ _ _ (R.lo.peak_spec 0).1 hy)

lemma value_nat (G : Grid l X Y) (R : Raw l m) {k : SimplexCategory} (α : k ⟶ m) :
    ∀ x, value G (R.restrict α) (X.val.map α.op x) = Y.val.map α.op (value G R x) := by
  let h : Admissible R.left R.right (R.normal ∘ α.toOrderHom) :=
    ⟨R.ok.1.comp α.toOrderHom.monotone,fun _ => R.ok.2 _⟩
  have e := record_standard R
  have w : Rel (record (level (pivot R)) (foldAt (pivot R)) h R.start R.stop)
      (R.restrict α) := ⟨e.1.restrict α,e.2.restrict α⟩
  have d := value_record (level (pivot R)) (foldAt (pivot R)) G h R.start R.stop
  rw [value_eq G w] at d
  exact moveNat α (by unfold standard; rw [tile_ob,R.start]; rfl)
    (by unfold standard; rw [tile_ob,R.stop]; rfl) (raw_move G R).choose_spec d
    (row_nat (standard G R) R.ok α h)

def readRows (G : Grid l X Y) (R : Raw l m) : Family m X.val Y.val where
  app k := ↾fun x => value G (R.restrict (stdSimplex.objEquiv x.1)) x.2
  naturality := by
    intro k j α
    ext x
    exact value_nat G (R.restrict (stdSimplex.objEquiv x.1)) α.unop x.2

lemma readRows_nat (G : Grid l X Y) (R : Raw l m) {k : SimplexCategory} (α : k ⟶ m) :
    readRows G (R.restrict α) = (stdSimplex.map α ▷ _) ≫ readRows G R := rfl

def pack (X Y : Space.{u}) (z : Family m X.val Y.val) : (lifted X Y).obj (op m) :=
  ⟨SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ z))⟩

lemma unpack (z : Family m X.val Y.val) : family X Y (pack X Y z).down = z := by
  change family X Y (SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ z))) = _
  rw [family,Equiv.symm_apply_apply,uncurry_curry,Iso.hom_inv_id_assoc]

lemma family_inj (m : SimplexCategory) (X Y : Space.{u}) :
    Function.Injective (fun z : (lifted X Y).obj (op m) => family X Y z.down) := by
  intro x y h
  apply ULift.ext
  exact SSet.yonedaEquiv.symm.injective (uncurry_injective ((cancel_epi (β_ _ _).hom).mp h))

def decode (G : Grid l X Y) : Q l ⟶ lifted X Y where
  app m := ↾fun z => Quot.lift (fun R : Raw l m.unop => pack X Y (readRows G R))
    (by
      intro a b h
      apply congrArg
      ext k x
      exact congrFun (value_eq G (show Rel (a.restrict (stdSimplex.objEquiv x.1))
        (b.restrict (stdSimplex.objEquiv x.1)) from ⟨h.1.restrict _,h.2.restrict _⟩)) x.2) z.down
  naturality := by
    intro m k α
    ext z
    obtain ⟨z⟩ := z
    induction z using Quot.ind with
    | _ a =>
      apply family_inj k.unop X Y
      change family X Y (pack X Y (readRows G (a.restrict α.unop))).down =
        family X Y ((Mapping X.val Y.val).map α (pack X Y (readRows G a)).down)
      rw [unpack]
      exact ((family_natural X Y (pack X Y (readRows G a)).down α.unop).trans
        (congrArg (stdSimplex.map α.unop ▷ X.val ≫ ·) (unpack (readRows G a)))).symm

lemma run_decode (G : Grid l X Y) (h : Admissible a b s)
    (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    HEq (run (family X Y ((decode G).app _ (cls (record p f h e v))).down))
      (row (tile p f G) h) := by
  change HEq (run (family X Y (pack X Y (readRows G (record p f h e v))).down)) _
  rw [unpack]
  exact value_record p f G h e v

lemma family_app (z : (lifted X Y).obj (op m)) {k : SimplexCategory} (α : k ⟶ m)
    (x : X.val.obj (op k)) :
    (family X Y z.down).app (op k) (stdSimplex.objEquiv.symm α,x) =
    run (family X Y ((lifted X Y).map α.op z).down) x := by
  change _ = run (family X Y ((Mapping X.val Y.val).map α.op z.down)) x
  rw [family_natural]
  rfl

lemma lifted_ext {T : SSet.{u+1}} {g h : T ⟶ lifted X Y}
    (w : ∀ (m : SimplexCategory) (z : T.obj (op m)),
      run (family X Y (g.app _ z).down) = run (family X Y (h.app _ z).down)) : g = h := by
  ext m z
  apply family_inj m.unop X Y
  ext k x
  let α := stdSimplex.objEquiv x.1
  have r := congrFun (w k.unop (T.map α.op z)) x.2
  rw [NatTrans.naturality_apply g,NatTrans.naturality_apply h,
    ← family_app,← family_app] at r
  exact r

lemma select_cross (X Y : Space.{u}) (i j : Fin 2) (w : i ≤ j) (f : Cross X Y i j m)
    (e : i = 0) (v : j = 1) :
    HEq (run (select X Y i j w f)) (run (f e v)) := by subst i j; rfl

lemma record_map (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1)
    (g : l ⟶ l) :
    (record p f h e v).map g = record p (f ≫ g) h e v := by
  apply raw_eq <;> funext i
  · exact Set.image_image g.toOrderHom f.toOrderHom (lower p (s i))
  · exact Set.image_image g.toOrderHom.dual (fun x => OrderDual.toDual (f.toOrderHom x))
      {x ∈ s i | p.toOrderHom x = 1}

lemma decode_matching (G : Grid l X Y) (g : l ⟶ l) (d : stdSimplex.obj l ⟶ lifted X Y)
    (w : ∀ {n : SimplexCategory} (p : n ⟶ ⦋1⦌) (f : n ⟶ l),
      tile p (f ≫ g) G = coherent p X Y (family X Y (d.app _ (stdSimplex.objEquiv.symm f)).down)) :
    reindex g ≫ decode G = project _ ≫ d := by
  apply lifted_ext
  intro m z
  obtain ⟨z⟩ := z
  induction z using Quot.ind with
  | _ R =>
    have aux {n : SimplexCategory} (p : n ⟶ ⦋1⦌) (f : n ⟶ l)
        {a b : Index n} {s : Flag n m} (h : Admissible a b s)
        (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
        run (family X Y ((reindex g ≫ decode G).app _ (cls (record p f h e v))).down) =
        run (family X Y ((project _ ≫ d).app _ (cls (record p f h e v))).down) := by
      change run (family X Y ((decode G).app _ (cls ((record p f h e v).map g))).down) =
        run (family X Y (d.app _ (stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk (record p f h e v).lo.peak))).down)
      rw [record_map,record_peak]
      have r := run_decode p (f ≫ g) G h e v
      rw [w] at r
      have t := r.trans (select_cross X Y _ _ (ordered p h)
        (fun i _ => (stdSimplex.map (lastLower p h i) ▷ X.val) ≫
          family X Y (d.app _ (stdSimplex.objEquiv.symm f)).down) e v)
      have k := NatTrans.naturality_apply d (lastLower p h e).op (stdSimplex.objEquiv.symm f)
      change d.app _ (stdSimplex.objEquiv.symm (lastLower p h e ≫ f)) = _ at k
      rw [k]
      erw [← family_natural] at t
      exact eq_of_heq t
    have q : cls.{u+1} (record (level (pivot R)) (foldAt (pivot R)) R.ok R.start R.stop) =
        cls R := congrArg ULift.up (Quot.sound (record_standard R))
    have z := aux (level (pivot R)) (foldAt (pivot R)) R.ok R.start R.stop
    rw [q] at z
    exact z

lemma select_same (X Y : Space.{u}) (i j : Fin 2) (w : i ≤ j) (f : Cross X Y i j m)
    (e : i = j) : HEq (run (select X Y i j w f)) (id : Row (side X Y i) (side X Y i) m) := by
  subst j
  fin_cases i <;> rfl

lemma realize_end (G : Grid l X Y) (B : Q l ⊗ Δ[1] ⟶ lifted X Y)
    (w : ι₁ ≫ B = decode G) :
    realize p X Y f B (n.const ⦋1⦌ 1) = tile p f G := by
  apply row_ext
  · exact funext fun i => (tile_ob p f G i).symm
  intro i j m s h
  by_cases k : p.toOrderHom i = p.toOrderHom j
  · exact (select_same X Y _ _ (ordered p h) _ k).trans (side_row p f G h k).symm
  have lt := lt_of_le_of_ne (ordered p h) k
  have aux := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) _ _ lt
  obtain ⟨e,v⟩ := aux
  refine (select_cross X Y _ _ (ordered p h) (sample p X Y f B _ h) e v).trans ?_
  have r := run_decode p f G h e v
  rw [← w] at r
  exact r

lemma realize_std (B : Q l ⊗ Δ[1] ⟶ lifted X Y) (τ : n ⟶ ⦋1⦌)
    (z : (lifted X Y).obj (op n))
    (w : ∀ {m : SimplexCategory} {i j : Index n} {s : Flag n m} (h : Admissible i j s)
      (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1),
      B.app (op m) (cls (record p f h e v),stdSimplex.objEquiv.symm (lastLower p h e ≫ τ)) =
        (lifted X Y).map (lastLower p h e).op z) :
    realize p X Y f B τ = coherent p X Y (family X Y z.down) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  dsimp only [realize,coherent,action]
  congr 1
  funext e v
  unfold sample
  erw [w h e v]
  exact family_natural X Y z.down (lastLower p h e)

lemma realize_start (B : Q l ⊗ Δ[1] ⟶ lifted X Y) (d : stdSimplex.obj l ⟶ lifted X Y)
    (w : ι₀ ≫ B = project _ ≫ d) :
    realize p X Y f B (n.const ⦋1⦌ 0) =
      coherent p X Y (family X Y (d.app _ (stdSimplex.objEquiv.symm f)).down) := by
  apply realize_std p f B _ (d.app _ (stdSimplex.objEquiv.symm f))
  intro m i j s h e v
  have t := ConcreteCategory.congr_hom (NatTrans.congr_app w (op m)) (cls (record p f h e v))
  refine t.trans ?_
  change d.app _ (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (record p f h e v).lo.peak)) = _
  rw [record_peak]
  exact NatTrans.naturality_apply d (lastLower p h e).op (stdSimplex.objEquiv.symm f)

variable (x y : Vertex Spaces.{u})

def gridOf (b : stdSimplex.obj l ⟶ mappingSpace x y) : Grid l (x.ob 0) (y.ob 0) where
  H := uncurry (b ≫ forgetEndpoints _ _)
  bottom := (condition b).1.trans (by rw [comp_const]; exact congrArg SSet.const (vertex_eq x))
  upper := (condition b).2.trans (by rw [comp_const]; exact congrArg SSet.const (vertex_eq y))

lemma map_ext {T : SSet.{u+1}} {a b : T ⟶ mappingSpace x y}
    (e : uncurry (a ≫ forgetEndpoints _ _) = uncurry (b ≫ forgetEndpoints _ _)) : a = b := by
  apply over_ext
  · ext m z; rfl
  exact uncurry_injective e

lemma map_pre {T U : SSet.{u+1}} (a : U ⟶ T) (b : T ⟶ mappingSpace x y) :
    uncurry ((a ≫ b) ≫ forgetEndpoints _ _) = (Δ[1] ◁ a) ≫ uncurry (b ≫ forgetEndpoints _ _) := by
  rw [Category.assoc,uncurry_natural_left]

lemma map_reverse {T : SSet.{u+1}} (a : T ⟶ lifted (x.ob 0) (y.ob 0)) :
    uncurry ((a ≫ reverse x y) ≫ forgetEndpoints _ _) = (Δ[1] ◁ a) ≫ prism _ _ := by
  rw [map_pre,show reverse x y ≫ forgetEndpoints _ _ = curry (prism (x.ob 0) (y.ob 0)) from rfl,
    uncurry_curry]

lemma map_path (B : Q l ⊗ Δ[1] ⟶ lifted (x.ob 0) (y.ob 0)) :
    uncurry (path x y B ≫ forgetEndpoints _ _) = square _ _ B :=
  uncurry_curry _

lemma on_retract (b : stdSimplex.obj l ⟶ mappingSpace x y)
    (g : l ⟶ l) (d : stdSimplex.obj l ⟶ lifted (x.ob 0) (y.ob 0))
    (w : stdSimplex.map g ≫ b = d ≫ reverse x y) :
    reindex g ≫ decode (gridOf x y b) = project l ≫ d := by
  apply decode_matching
  intro n p f
  have h := congrArg (fun k => uncurry (k ≫ forgetEndpoints x y)) w
  dsimp only at h
  rw [map_pre,map_reverse] at h
  let z : (Panel.{u} l).obj (op n) := (stdSimplex.objEquiv.symm p,stdSimplex.objEquiv.symm f)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) z

open Cylinder

lemma decode_boundary (d : ℕ) (a : (∂Δ[d] : SSet) ⟶ lifted (x.ob 0) (y.ob 0))
    (b : Δ[d] ⟶ mappingSpace x y) (w : a ≫ reverse x y = ∂Δ[d].ι ≫ b) :
    (proper ⦋d⦌).ι ≫ decode (gridOf x y b) = sideProject d ≫ a := by
  ext m z
  have ne : (support z.val).Nonempty := by
    obtain ⟨⟨q⟩,_⟩ := z
    induction q using Quot.ind with
    | _ r => exact ⟨_,Or.inl (r.lo.peak_mem 0)⟩
  obtain ⟨g,h,k⟩ := retract_set (support z.val) ne
  have pr : stdSimplex.objEquiv.{u+1}.symm g ∈ (SSet.boundary d).obj (op ⦋d⦌) := by
    apply (mem_boundary_iff_notMem_range _).mpr
    by_contra! all
    exact z.property (Set.eq_univ_of_forall (fun i => k (all i)))
  let j : Δ[d] ⟶ (∂Δ[d] : SSet.{u+1}) :=
    SSet.yonedaEquiv.symm ⟨stdSimplex.objEquiv.symm g,pr⟩
  have je : j ≫ ∂Δ[d].ι = stdSimplex.map g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    unfold j
    rw [Equiv.apply_symm_apply]
    exact (SSet.yonedaEquiv_map g).symm
  have e := on_retract x y b g (j ≫ a) (by rw [Category.assoc,w,← Category.assoc,je])
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app e m) z.val
  have l : j.app m ((project _).app m z.val) = (sideProject d).app m z := by
    apply Subtype.ext
    change (j ≫ ∂Δ[d].ι).app m _ = (sideProject d ≫ ∂Δ[d].ι).app m z
    rw [je,sideProject_ι]
    change (project _ ≫ stdSimplex.map g).app m z.val = (project _).app m z.val
    rw [← reindex_project,NatTrans.comp_app_apply,support_fixed _ _ h]
  change (decode _).app m ((reindex g).app m z.val) =
    a.app m (j.app m ((project _).app m z.val)) at q
  rw [support_fixed _ _ h,l] at q
  exact q

lemma record_support (h : Admissible a b s) (e : p.toOrderHom a = 0) (v : p.toOrderHom b = 1) :
    support (cls.{u} (record p f h e v)) ⊆ Set.range f.toOrderHom := by
  rintro _ (⟨_,_,i,_,rfl⟩|⟨_,⟨_,_,i,_,rfl⟩,rfl⟩)
  · exact ⟨i,rfl⟩
  · exact ⟨i,rfl⟩

lemma realize_boundary (d : ℕ) (a : (∂Δ[d] : SSet) ⟶ lifted X Y)
    (B : Q ⦋d⦌ ⊗ Δ[1] ⟶ lifted X Y)
    (w : ((proper ⦋d⦌).ι ▷ _) ≫ B = fst _ _ ≫ sideProject d ≫ a)
    (z : (∂Δ[d] : SSet).obj (op n)) (τ : n ⟶ ⦋1⦌) :
    realize p X Y (stdSimplex.objEquiv z.val) B τ =
      coherent p X Y (family X Y (a.app _ z).down) := by
  let f := stdSimplex.objEquiv z.val
  apply realize_std p f B τ (a.app _ z)
  intro m i j s h e v
  let q := cls.{u+1} (record p f h e v)
  have eq : support q ≠ Set.univ := by
    intro he
    obtain ⟨k,hk⟩ := (mem_boundary_iff_notMem_range _).mp z.property
    exact hk (record_support p f h e v (Set.eq_univ_iff_forall.mp he k))
  let r : (proper ⦋d⦌ : SSet.{u+1}).obj (op m) := ⟨q,eq⟩
  have k : (sideProject d).app _ r = (∂Δ[d] : SSet).map (lastLower p h e).op z := by
    apply Subtype.ext
    change (sideProject d ≫ ∂Δ[d].ι).app _ r = _
    rw [sideProject_ι]
    change stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (record p f h e v).lo.peak) =
      stdSimplex.objEquiv.symm (lastLower p h e ≫ f)
    rw [record_peak]
  let t : ((proper ⦋d⦌ : SSet.{u+1}) ⊗ Δ[1]).obj (op m) :=
    (r,stdSimplex.objEquiv.symm (lastLower p h e ≫ τ))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app w _) t).trans ?_
  change a.app _ ((sideProject d).app _ r) = _
  rw [k,NatTrans.naturality_apply]

theorem reverse_test : Kan.WeakTest (reverse x y) := by
  intro d a b w
  have := liftedKan (x.ob 0) (y.ob 0)
  obtain ⟨g,B,r,s,t,k⟩ := Cylinder.extend d _ a (decode (gridOf x y b))
    (decode_boundary x y d a b w)
  refine ⟨g,path x y B,r,?_,?_,?_⟩
  · apply map_ext
    rw [map_pre,map_path,map_reverse]
    ext m z
    exact realize_start (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2) B g s
  · apply map_ext
    rw [map_pre,map_path]
    ext m z
    exact realize_end (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2) (gridOf x y b) B t
  · apply map_ext
    rw [map_pre,map_path,map_pre,map_reverse]
    ext m z
    exact realize_boundary (stdSimplex.objEquiv z.1) d a B k z.2.1 (stdSimplex.objEquiv z.2.2)

end Resolution

/-- The endpoint fiber of the coherent nerve of Kan complexes computes
the simplicial internal hom, with the universe change made explicit. -/
theorem homSpaces : MappingEnriched.Expected.homSpaces.{u} :=
  from_boundary Resolution.reverse_test

end GeoVolumeTwo.MotMappingEnriched
