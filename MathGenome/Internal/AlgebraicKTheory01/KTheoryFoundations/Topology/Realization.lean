import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Metrizable.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleTriangulation

noncomputable section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite
  Convexity Set Topology
open scoped CategoryTheory Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.Topology

theorem realizedSkeletonPushout : TopologyRealizationSpec.realizedSkeletonPushout.{u} := by
  intro X Y i hi n
  exact realization.map_isPushout (SSet.relativeCellComplexOfMono.isPushout i n)

theorem realizationWhitehead_of_CW (hCW : TopologyRealizationSpec.realizationCW.{u})
    (hCW' : TopologyRealizationSpec.realizationCW.{v}) :
    TopologyRealizationSpec.realizationWhitehead.{u,v} := by
  intro X Y f hf
  let := (hCW X).choose
  let := (hCW' Y).choose
  exact P202.Topology.whitehead f ((whiteheadCompatibility f).mp hf)

private def classifyingMap {D E : Type u} [Category.{v} D] [Category.{v} E] (F : D ⥤ E) :
    C(classifyingSpace.obj (Cat.of D), classifyingSpace.obj (Cat.of E)) :=
  (classifyingSpace.map F.toCatHom).hom

private theorem classifyingMap_comp {D E A : Type u} [Category.{v} D] [Category.{v} E]
    [Category.{v} A] (F : D ⥤ E) (G : E ⥤ A) :
    classifyingMap (F ⋙ G) = (classifyingMap G).comp (classifyingMap F) := by
  unfold classifyingMap
  change (classifyingSpace.map (F.toCatHom ≫ G.toCatHom)).hom = _
  rw [Functor.map_comp]
  rfl

private theorem classifyingMap_id {D : Type u} [Category.{v} D] :
    classifyingMap (𝟭 D) = ContinuousMap.id _ := by
  unfold classifyingMap
  change (classifyingSpace.map (𝟙 (Cat.of D))).hom = _
  have hi := CategoryTheory.Functor.map_id classifyingSpace (Cat.of D)
  exact congrArg TopCat.Hom.hom hi

private def natTransCylinderFunctor {D E : Type u} [Category.{v} D] [Category.{v} E]
    {F G : D ⥤ E} (α : F ⟶ G) : Fin 2 × D ⥤ E :=
  Functor.uncurry.obj (ComposableArrows.mk₁ α)

private def natTransSimplicialCylinder {D E : Type u} [Category.{v} D] [Category.{v} E]
    {F G : D ⥤ E} (α : F ⟶ G) : nerve D ⊗ Δ[1] ⟶ nerve E where
  app _n := ↾fun x ↦ ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone.functor.prod' x.1) ⋙
    natTransCylinderFunctor α
  naturality _ _ _ := rfl

private theorem natTransSimplicialCylinder_zero {D E : Type u}
    [Category.{v} D] [Category.{v} E] {F G : D ⥤ E} (α : F ⟶ G) :
    SSet.ι₀ ≫ natTransSimplicialCylinder α = nerveMap F := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  change (_ ⋙ natTransCylinderFunctor α) = x ⋙ F
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  change (natTransCylinderFunctor α).map (CategoryTheory.Prod.mkHom (𝟙 (0 : Fin 2)) (x.map f)) = _
  simp only [natTransCylinderFunctor, CategoryTheory.Functor.uncurry_obj_map,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  change F.map (x.map f) =
    eqToHom (_ : F.obj (x.obj i) = F.obj (x.obj i)) ≫
      F.map (x.map f) ≫ eqToHom (_ : F.obj (x.obj j) = F.obj (x.obj j))
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem natTransSimplicialCylinder_one {D E : Type u}
    [Category.{v} D] [Category.{v} E] {F G : D ⥤ E} (α : F ⟶ G) :
    SSet.ι₁ ≫ natTransSimplicialCylinder α = nerveMap G := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  change (_ ⋙ natTransCylinderFunctor α) = x ⋙ G
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  change (natTransCylinderFunctor α).map (CategoryTheory.Prod.mkHom (𝟙 (1 : Fin 2)) (x.map f)) = _
  simp only [natTransCylinderFunctor, CategoryTheory.Functor.uncurry_obj_map,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  change G.map (x.map f) =
    eqToHom (_ : G.obj (x.obj i) = G.obj (x.obj i)) ≫
      G.map (x.map f) ≫ eqToHom (_ : G.obj (x.obj j) = G.obj (x.obj j))
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem classifyingNatTrans_of_simplicialCylinder
    (h : TopologyRealizationSpec.simplicialCylinderHomotopy.{max u v}) :
    TopologyRealizationSpec.classifyingNatTrans.{u,v} := by
  intro D E _ _ F G α
  exact h (natTransSimplicialCylinder α) (natTransSimplicialCylinder_zero α)
    (natTransSimplicialCylinder_one α)

theorem classifyingEquivalence_of_natTrans (h : TopologyRealizationSpec.classifyingNatTrans.{u,v}) :
    TopologyRealizationSpec.classifyingEquivalence.{u,v} := by
  intro D E _ _ e
  refine ⟨classifyingMap e.inverse, ?_, ?_⟩
  · have H : (classifyingMap (e.functor ⋙ e.inverse)).Homotopic (classifyingMap (𝟭 D)) :=
      h e.unitIso.inv
    rw [classifyingMap_comp, classifyingMap_id] at H
    exact H
  · have H : (classifyingMap (e.inverse ⋙ e.functor)).Homotopic (classifyingMap (𝟭 E)) :=
      h e.counitIso.hom
    rw [classifyingMap_comp, classifyingMap_id] at H
    exact H

/-- Continuity may be tested on the characteristic simplex maps. -/
theorem realization_continuous_iff (X : SSet.{u}) {T : Type v} [TopologicalSpace T]
    (f : realization.obj X → T) :
    Continuous f ↔
      ∀ (n : SimplexCategory) (a : X.obj (op n)), Continuous (f ∘ simplexMap a) := by
  refine (TopCat.continuous_iff_of_isColimit _ (realizationCoconeIsColimit X) f).trans ?_
  constructor
  · intro h n a
    exact h (op (X.elementsMk (op n) a))
  · intro h j
    exact h j.unop.1.unop j.unop.2

/-- Every point of the realization is represented by a point of a labelled simplex. -/
theorem exists_simplexMap_eq (X : SSet.{u}) (x : realization.obj X) :
    ∃ (n : SimplexCategory) (a : X.obj (op n)) (t : SimplexCategory.toTop.{u}.obj n),
      simplexMap a t = x := by
  let e := realizationQuotientIso X
  obtain ⟨⟨j, t⟩, ht⟩ := Quot.exists_rep (e.inv x)
  have h := congrArg (fun f : _ ⟶ realization.obj X ↦ f t)
    (realizationQuotientIso_ι X j)
  refine ⟨j.unop.1.unop, j.unop.2, t, h.symm.trans ?_⟩
  change e.hom (Quot.mk _ ⟨j, t⟩) = x
  rw [ht]
  exact e.inv_hom_id_apply x

/-! Barycentric representatives of the simplex quotient. -/

private abbrev Barycentric (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

private def Positive {n : SimplexCategory} (t : Barycentric n) : Prop :=
  ∀ i, 0 < t.weights i

private theorem support_eq_range_of_positive {m n : SimplexCategory} (a : m ⟶ n)
    {t : Barycentric m} (ht : Positive t) :
    ((t.map a).weights.support : Set (Fin (n.len + 1))) = Set.range a.toOrderHom := by
  classical
  have hs : t.weights.support = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ Finsupp.mem_support_iff.mpr (ht i).ne'
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg t.nonneg, hs,
    Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

private theorem positive_map_of_epi {m n : SimplexCategory} (a : m ⟶ n) [Epi a]
    {t : Barycentric m} (ht : Positive t) : Positive (t.map a) := by
  intro j
  apply lt_of_le_of_ne ((t.map a).nonneg j)
  symm
  apply Finsupp.mem_support_iff.mp
  change j ∈ ((t.map a).weights.support : Set _)
  rw [support_eq_range_of_positive a ht]
  exact (SimplexCategory.epi_iff_surjective.mp (inferInstanceAs (Epi a))) j

private theorem exists_support_face {n : SimplexCategory} (t : Barycentric n) :
    ∃ (m : SimplexCategory) (a : m ⟶ n) (_ : Mono a) (s : Barycentric m),
      Positive s ∧ s.map a = t := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr t.support_weights_nonempty)
  let emb := t.weights.support.orderEmbOfFin hk
  let a : ⦋k⦌ ⟶ n := SimplexCategory.Hom.mk emb.toOrderHom
  have ha : Set.range a.toOrderHom = ↑t.weights.support :=
    t.weights.support.range_orderEmbOfFin hk
  have hm : Mono a := SimplexCategory.mono_iff_injective.mpr emb.injective
  obtain ⟨s, hs⟩ := (StdSimplex.mem_range_map_iff a t).mpr (by
    intro j hj
    apply Finsupp.notMem_support_iff.mp
    change j ∉ (↑t.weights.support : Set _)
    rw [← ha]
    exact hj)
  refine ⟨⦋k⦌, a, hm, s, ?_, hs⟩
  intro i
  have hi : a.toOrderHom i ∈ t.weights.support := by
    change a.toOrderHom i ∈ (↑t.weights.support : Set _)
    rw [← ha]
    exact Set.mem_range_self i
  rw [← hs, StdSimplex.weights_map, Finsupp.mem_support_iff] at hi
  change Finsupp.mapDomain emb s.weights (emb i) ≠ 0 at hi
  rw [Finsupp.mapDomain_apply_of_injective emb.injective] at hi
  exact lt_of_le_of_ne (s.nonneg i) hi.symm

private theorem support_face_unique {m m' n : SimplexCategory}
    (a : m ⟶ n) (a' : m' ⟶ n) [Mono a] [Mono a']
    {s : Barycentric m} {s' : Barycentric m'} (hs : Positive s) (hs' : Positive s')
    (h : s.map a = s'.map a') :
    ∃ e : m = m', a = eqToHom e ≫ a' ∧ s.map (eqToHom e : m ⟶ m') = s' := by
  classical
  have hr : Set.range a.toOrderHom = Set.range a'.toOrderHom := by
    rw [← support_eq_range_of_positive a hs, ← support_eq_range_of_positive a' hs', h]
  have hi : Function.Injective a.toOrderHom := SimplexCategory.mono_iff_injective.mp inferInstance
  have hi' : Function.Injective a'.toOrderHom := SimplexCategory.mono_iff_injective.mp inferInstance
  let e₁ := Equiv.ofInjective a.toOrderHom hi
  let e₂ := Equiv.ofInjective a'.toOrderHom hi'
  have e : m = m' := by
    have hf := Fintype.card_congr (e₁.trans ((Equiv.cast (congrArg (fun s : Set _ ↦ ↥s) hr)).trans e₂.symm))
    exact SimplexCategory.ext (by simpa using hf)
  subst m'
  have he : a = a' := by
    apply SimplexCategory.Hom.ext
    have hm : StrictMono a.toOrderHom := a.toOrderHom.monotone.strictMono_of_injective hi
    have hm' : StrictMono a'.toOrderHom := a'.toOrderHom.monotone.strictMono_of_injective hi'
    exact DFunLike.ext' ((StrictMono.range_inj_of_wellFoundedLT hm hm').mp hr)
  subst a'
  refine ⟨rfl, by simp, ?_⟩
  change s.map id = s'
  rw [StdSimplex.map_id]
  ext i
  have hw := congrArg (fun t : Barycentric n ↦ t.weights (a.toOrderHom i)) h
  change Finsupp.mapDomain a.toOrderHom s.weights (a.toOrderHom i) =
    Finsupp.mapDomain a.toOrderHom s'.weights (a.toOrderHom i) at hw
  simpa only [Finsupp.mapDomain_apply_of_injective hi] using hw

private theorem barycentric_map_comp {k m n : SimplexCategory} (a : k ⟶ m) (b : m ⟶ n)
    (t : Barycentric k) : t.map (a ≫ b) = (t.map a).map b :=
  StdSimplex.map_comp t a b

/-- A point in the interior of a nondegenerate simplex. -/
private structure InteriorRepresentative (X : SSet.{u}) where
  dim : ℕ
  simplex : X.nonDegenerate dim
  point : Barycentric ⦋dim⦌
  positive : Positive point

private def ReducesTo {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n))
    (t : Barycentric n) (q : InteriorRepresentative X) : Prop :=
  ∃ (m : SimplexCategory) (a : m ⟶ n) (_ : Mono a) (b : m ⟶ ⦋q.dim⦌) (_ : Epi b)
    (s : Barycentric m), Positive s ∧ s.map a = t ∧
      X.map a.op x = X.map b.op q.simplex.val ∧ s.map b = q.point

private theorem reducesTo_exists {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n))
    (t : Barycentric n) : ∃ q, ReducesTo x t q := by
  obtain ⟨⟨m⟩, a, _, s, hs, rfl⟩ := exists_support_face t
  obtain ⟨k, b, _, y, hy⟩ := X.exists_nonDegenerate (X.map a.op x)
  exact ⟨⟨k, y, s.map b, positive_map_of_epi b hs⟩,
    ⟨⦋m⦌, a, inferInstance, b, inferInstance, s, hs, rfl, hy, rfl⟩⟩

private theorem reducesTo_unique {X : SSet.{u}} {n : SimplexCategory} {x : X.obj (op n)}
    {t : Barycentric n} {p q : InteriorRepresentative X}
    (hp : ReducesTo x t p) (hq : ReducesTo x t q) : p = q := by
  obtain ⟨⟨m⟩, a, _, b, _, s, hs, hsa, hxb, hsb⟩ := hp
  obtain ⟨⟨m'⟩, a', _, b', _, s', hs', hsa', hxb', hsb'⟩ := hq
  obtain ⟨he, ha, hss⟩ := support_face_unique a a' hs hs' (hsa.trans hsa'.symm)
  obtain rfl : m = m' := congrArg SimplexCategory.len he
  have haa : a = a' := by simpa using ha
  subst a'
  change s.map id = s' at hss
  rw [StdSimplex.map_id] at hss
  subst s'
  obtain ⟨j, y, t, ht⟩ := p
  obtain ⟨k, z, w, hw⟩ := q
  simp only at b b' hxb hxb' hsb hsb'
  obtain rfl : j = k := X.unique_nonDegenerate_dim _ b y hxb b' z hxb'
  obtain rfl : y = z := X.unique_nonDegenerate_simplex _ b y hxb b' z hxb'
  obtain rfl : b = b' := X.unique_nonDegenerate_map _ b y hxb b' y hxb'
  obtain rfl : t = w := hsb.symm.trans hsb'
  rfl

private theorem reducesTo_map {X : SSet.{u}} {m n : SimplexCategory} (a : m ⟶ n)
    (x : X.obj (op n)) (t : Barycentric m) {q : InteriorRepresentative X}
    (hq : ReducesTo (X.map a.op x) t q) : ReducesTo x (t.map a) q := by
  obtain ⟨⟨k⟩, i, _, b, _, s, hs, rfl, hxb, hsb⟩ := hq
  let e := factorThruImage (i ≫ a)
  let j := image.ι (i ≫ a)
  have hej : e ≫ j = i ≫ a := image.fac _
  -- Express the restriction to the image face via its nondegenerate simplex.
  let d := (Limits.image (i ≫ a)).len
  have himage : ⦋d⦌ = Limits.image (i ≫ a) := SimplexCategory.ext rfl
  let e' : ⦋k⦌ ⟶ ⦋d⦌ := e ≫ eqToHom himage.symm
  let j' : ⦋d⦌ ⟶ n := eqToHom himage ≫ j
  have he' : Epi e' := inferInstance
  have hj' : Mono j' := inferInstance
  have hfac : e' ≫ j' = i ≫ a := by simp [e', j', hej]
  obtain ⟨p, c, _, y, hy⟩ := X.exists_nonDegenerate (X.map j'.op x)
  have hc : X.map i.op (X.map a.op x) = X.map (e' ≫ c).op y := by
    rw [← Functor.map_comp_apply, ← op_comp, ← hfac, op_comp, Functor.map_comp_apply,
      hy, ← Functor.map_comp_apply, ← op_comp]
  obtain rfl : p = q.dim := X.unique_nonDegenerate_dim _ (e' ≫ c) y hc b q.simplex hxb
  obtain rfl : y = q.simplex :=
    X.unique_nonDegenerate_simplex _ (e' ≫ c) y hc b q.simplex hxb
  have hb : e' ≫ c = b := X.unique_nonDegenerate_map _ (e' ≫ c) _ hc b _ hxb
  refine ⟨⦋d⦌, j', hj', c, inferInstance, s.map e', positive_map_of_epi e' hs, ?_, hy, ?_⟩
  · rw [← barycentric_map_comp, hfac, barycentric_map_comp]
  · rw [← barycentric_map_comp, hb, hsb]

private def reduceSimplex {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n))
    (t : Barycentric n) : InteriorRepresentative X :=
  (reducesTo_exists x t).choose

private theorem reduceSimplex_reducesTo {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n))
    (t : Barycentric n) : ReducesTo x t (reduceSimplex x t) :=
  (reducesTo_exists x t).choose_spec

private theorem reduceSimplex_map {X : SSet.{u}} {m n : SimplexCategory} (a : m ⟶ n)
    (x : X.obj (op n)) (t : Barycentric m) :
    reduceSimplex (X.map a.op x) t = reduceSimplex x (t.map a) :=
  reducesTo_unique (reducesTo_map a x t (reduceSimplex_reducesTo _ _))
    (reduceSimplex_reducesTo _ _)

private theorem reduceSimplex_interior {X : SSet.{u}} (p : InteriorRepresentative X) :
    reduceSimplex p.simplex.val p.point = p :=
  reducesTo_unique (reduceSimplex_reducesTo _ _)
    ⟨⦋p.dim⦌, 𝟙 _, inferInstance, 𝟙 _, inferInstance, p.point, p.positive,
      by exact StdSimplex.map_id _, rfl, by exact StdSimplex.map_id _⟩

private def realizationChart {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n)) :
    C(Barycentric n, realization.obj X) :=
  (simplexMap x).hom.comp ⟨ULift.up, continuous_uliftUp⟩

private theorem realizationChart_zero {X : SSet.{u}} (a : X _⦋0⦌)
    (t : Barycentric ⦋0⦌) : realizationChart a t = vertex a :=
  congrArg (realization.map (SSet.yonedaEquiv.symm a)) (Subsingleton.elim _ _)

private theorem realizationChart_map {X : SSet.{u}} {m n : SimplexCategory} (a : m ⟶ n)
    (x : X.obj (op n)) (t : Barycentric m) :
    realizationChart (X.map a.op x) t = realizationChart x (t.map a) :=
  (congrArg (fun f : _ ⟶ realization.obj X ↦ f (ULift.up t)) (simplexOperators a x)).symm

private theorem reducesTo_chart {X : SSet.{u}} {n : SimplexCategory} {x : X.obj (op n)}
    {t : Barycentric n} {q : InteriorRepresentative X} (h : ReducesTo x t q) :
    realizationChart q.simplex.val q.point = realizationChart x t := by
  obtain ⟨m, a, _, b, _, s, _, rfl, hx, hs⟩ := h
  rw [← hs, ← realizationChart_map, ← hx, realizationChart_map]

private def realizationLift (X : SSet.{u}) {T : Type v}
    (g : ∀ {n : SimplexCategory}, X.obj (op n) → Barycentric n → T)
    (hg : ∀ {n m : SimplexCategory} (a : m ⟶ n) x t,
      g (X.map a.op x) t = g x (t.map a)) :
    realization.obj X → T :=
  fun x ↦ Quot.lift (fun p : Σ j : X.Elementsᵒᵖ, (simplexDiagram X).obj j ↦
    g p.1.unop.val p.2.down) (by
      rintro ⟨j, t⟩ ⟨k, t'⟩ ⟨f, hf⟩
      let a := f.unop.hom.unop
      have h₁ : X.map a.op k.unop.val = j.unop.val := f.unop.map_val
      have h₂ : t'.down = t.down.map a := congrArg ULift.down hf
      rw [← h₁, h₂]
      exact hg a k.unop.val t.down)
    ((realizationQuotientIso X).inv x)

private theorem realizationLift_chart {X : SSet.{u}} {T : Type v}
    (g : ∀ {n : SimplexCategory}, X.obj (op n) → Barycentric n → T) (hg)
    {n : SimplexCategory} (x : X.obj (op n)) (t : Barycentric n) :
    realizationLift X g hg (realizationChart x t) = g x t := by
  let j := op (X.elementsMk (op n) x)
  have h := congrArg (fun f : _ ⟶ realization.obj X ↦ f (ULift.up t))
    (realizationQuotientIso_ι X j)
  change (realizationQuotientIso X).hom (Quot.mk _ ⟨j, ULift.up t⟩) =
    realizationChart x t at h
  rw [← h]
  unfold realizationLift
  erw [(realizationQuotientIso X).hom_inv_id_apply]

private def realizationNormalForm (X : SSet.{u}) :
    realization.obj X → InteriorRepresentative X :=
  realizationLift X (fun x t ↦ reduceSimplex x t) (fun a x t ↦ reduceSimplex_map a x t)

private theorem realizationNormalForm_chart {X : SSet.{u}} {n : SimplexCategory}
    (x : X.obj (op n)) (t : Barycentric n) :
    realizationNormalForm X (realizationChart x t) = reduceSimplex x t :=
  realizationLift_chart _ _ x t

private def interiorRealizationEquiv (X : SSet.{u}) :
    InteriorRepresentative X ≃ realization.obj X where
  toFun q := realizationChart q.simplex.val q.point
  invFun := realizationNormalForm X
  left_inv q := (realizationNormalForm_chart q.simplex.val q.point).trans
    (reduceSimplex_interior q)
  right_inv x := by
    obtain ⟨n, a, ⟨t⟩, rfl⟩ := exists_simplexMap_eq X x
    change realizationChart (realizationNormalForm X (realizationChart a t)).simplex.val
      (realizationNormalForm X (realizationChart a t)).point = realizationChart a t
    rw [realizationNormalForm_chart]
    exact reducesTo_chart (reduceSimplex_reducesTo a t)

private theorem realizationChart_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    {n : SimplexCategory} (x : X.obj (op n)) (t : Barycentric n) :
    realization.map f (realizationChart x t) = realizationChart (f.app _ x) t :=
  congrArg (fun g : _ ⟶ realization.obj Y ↦ g (ULift.up t)) (simplexMapNaturality f x)

private theorem realizationChart_continuous_iff (X : SSet.{u}) {Z : Type v}
    [TopologicalSpace Z] (f : realization.obj X → Z) :
    Continuous f ↔ ∀ (n : SimplexCategory) (x : X.obj (op n)),
      Continuous (f ∘ realizationChart x) := by
  rw [realization_continuous_iff X f]
  constructor
  · intro h n x
    exact (h n x).comp continuous_uliftUp
  · intro h n x
    exact (h n x).comp continuous_uliftDown

private theorem realizationChart_isClosed_iff (X : SSet.{u}) (B : Set (realization.obj X)) :
    IsClosed B ↔ ∀ (n : SimplexCategory) (x : X.obj (op n)),
      IsClosed (realizationChart x ⁻¹' B) := by
  refine (TopCat.isClosed_iff_of_isColimit _ (realizationCoconeIsColimit X) B).trans ?_
  constructor
  · intro h n x
    exact (h (op (X.elementsMk (op n) x))).preimage continuous_uliftUp
  · intro h j
    exact (h j.unop.obj.unop j.unop.val).preimage continuous_uliftDown

private def mapInteriorRepresentative {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (p : InteriorRepresentative X) : InteriorRepresentative Y :=
  ⟨p.dim, ⟨f.app _ p.simplex.val, (SSet.nonDegenerate_iff_of_mono f _).mpr p.simplex.property⟩,
    p.point, p.positive⟩

private theorem realizationNormalForm_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (x : realization.obj X) :
    realizationNormalForm Y (realization.map f x) =
      mapInteriorRepresentative f (realizationNormalForm X x) := by
  obtain ⟨p, rfl⟩ := (interiorRealizationEquiv X).surjective x
  change realizationNormalForm Y (realization.map f (realizationChart p.simplex.val p.point)) =
    mapInteriorRepresentative f ((interiorRealizationEquiv X).symm ((interiorRealizationEquiv X) p))
  rw [Equiv.symm_apply_apply, realizationChart_naturality, realizationNormalForm_chart]
  exact reduceSimplex_interior (mapInteriorRepresentative f p)

private theorem range_realization_subcomplex {X : SSet.{u}} (A : X.Subcomplex)
    (x : realization.obj X) :
    x ∈ range (realization.map A.ι) ↔
      (realizationNormalForm X x).simplex.val ∈ A.obj _ := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [realizationNormalForm_map A.ι]
    exact (realizationNormalForm (A : SSet) y).simplex.val.property
  · intro hx
    let p := realizationNormalForm X x
    refine ⟨realizationChart (X := (A : SSet)) ⟨p.simplex.val, hx⟩ p.point, ?_⟩
    rw [realizationChart_naturality]
    exact (interiorRealizationEquiv X).apply_symm_apply x

private theorem face_mem_subcomplex_of_reduction {X : SSet.{u}} (A : X.Subcomplex)
    {m n : SimplexCategory} (a : m ⟶ n) (x : X.obj (op n))
    {q : InteriorRepresentative X} (b : m ⟶ ⦋q.dim⦌) [Epi b]
    (h : X.map a.op x = X.map b.op q.simplex.val)
    (hq : q.simplex.val ∈ A.obj _) : X.map a.op x ∈ A.obj _ := by
  rw [h]
  exact A.map b.op hq

/-- Simplicial subcomplex inclusions become closed embeddings. -/
theorem realizationSubcomplexClosedEmbedding {X : SSet.{u}} (A : X.Subcomplex) :
    IsClosedEmbedding (realization.map A.ι) := by
  classical
  let f := realization.map A.ι
  have hf : Function.Injective f := by
    intro x y h
    apply (interiorRealizationEquiv (A : SSet)).symm.injective
    change realizationNormalForm (A : SSet) x = realizationNormalForm (A : SSet) y
    have h' := congrArg (realizationNormalForm X) h
    rw [realizationNormalForm_map A.ι, realizationNormalForm_map A.ι] at h'
    generalize realizationNormalForm (A : SSet) x = p at *
    generalize realizationNormalForm (A : SSet) y = q at *
    obtain ⟨n, ⟨⟨a, ha⟩, hna⟩, t, ht⟩ := p
    obtain ⟨m, ⟨⟨b, hb⟩, hnb⟩, s, hs⟩ := q
    obtain rfl : n = m := congrArg InteriorRepresentative.dim h'
    have hab := congrArg (fun p : InteriorRepresentative X ↦
      (⟨p.dim, p.simplex.val⟩ : Σ k, X _⦋k⦌)) h'
    change (⟨n, a⟩ : Σ k, X _⦋k⦌) = ⟨n, b⟩ at hab
    obtain rfl : a = b := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hts : t = s := by
      have hp := congrArg (fun p : InteriorRepresentative X ↦
        (⟨p.dim, p.point⟩ : Σ k : ℕ, Barycentric ⦋k⦌)) h'
      change (⟨n, t⟩ : Σ k : ℕ, Barycentric ⦋k⦌) = ⟨n, s⟩ at hp
      exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    subst s
    rfl
  have hfclosed : IsClosedMap f := by
    intro B hB
    apply (realizationChart_isClosed_iff X _).mpr
    intro n x
    let Face := Σ m : Fin (n.len + 1),
      {a : ⦋m.val⦌ ⟶ n // Mono a ∧ X.map a.op x ∈ A.obj _}
    let Lift (c : Face) : (A : SSet) _⦋c.1.val⦌ :=
      ⟨X.map c.2.val.op x, c.2.property.2⟩
    let S (c : Face) : Set (Barycentric n) :=
      StdSimplex.map c.2.val '' (realizationChart (Lift c) ⁻¹' B)
    have hS : realizationChart x ⁻¹' (f '' B) = ⋃ c : Face, S c := by
      ext t
      constructor
      · rintro ⟨z, hz, he⟩
        let q := reduceSimplex x t
        have hq : q.simplex.val ∈ A.obj _ := by
          have hmem := (range_realization_subcomplex A (realizationChart x t)).mp ⟨z, he⟩
          rwa [realizationNormalForm_chart] at hmem
        obtain ⟨⟨m⟩, a, ma, b, eb, s, _, hst, hab, _⟩ :=
          reduceSimplex_reducesTo x t
        have hdim : m < n.len + 1 :=
          Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono a)
        let c : Face := ⟨⟨m, hdim⟩, a, ma,
          face_mem_subcomplex_of_reduction A a x b hab hq⟩
        apply Set.mem_iUnion.mpr
        refine ⟨c, s, ?_, hst⟩
        have hh : f (realizationChart (Lift c) s) = f z := by
          rw [he, realizationChart_naturality]
          exact (realizationChart_map a x s).trans (congrArg (realizationChart x) hst)
        change realizationChart (Lift c) s ∈ B
        rwa [hf hh]
      · intro ht
        obtain ⟨c, s, hs, rfl⟩ := Set.mem_iUnion.mp ht
        refine ⟨realizationChart (Lift c) s, hs, ?_⟩
        rw [realizationChart_naturality]
        exact realizationChart_map c.2.val x s
    let : T2Space (Barycentric n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    rw [hS]
    apply isClosed_iUnion_of_finite
    intro c
    exact ((hB.preimage (realizationChart (Lift c)).continuous).isCompact.image
      (StdSimplex.continuous_map ℝ c.2.val)).isClosed
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap f.hom.continuous hf hfclosed

open SSet.relativeCellComplexOfMono in
private theorem realizedSkeleton_desc {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ)
    {Z : TopCat.{u}} (g : realization.obj (SSet.skeletonOfMono i n : SSet) ⟶ Z)
    (d : ∀ _ : Cell i n, realization.obj Δ[n] ⟶ Z)
    (hd : ∀ c, realization.map (∂Δ[n]).ι ≫ d c =
      realization.map (c.ιSigmaBoundary ≫ t i n) ≫ g) :
    ∃ h : realization.obj (SSet.skeletonOfMono i (n + 1) : SSet) ⟶ Z,
      realization.map (r i n) ≫ h = g ∧
      ∀ c, realization.map (c.ιSigmaStdSimplex ≫ b i n) ≫ h = d c := by
  let ct : IsColimit (realization.mapCocone
      (Cofan.mk (sigmaStdSimplex i n) (fun c : Cell i n ↦ c.ιSigmaStdSimplex))) :=
    isColimitOfPreserves realization (coproductIsCoproduct _)
  let cB : IsColimit (realization.mapCocone
      (Cofan.mk (sigmaBoundary i n) (fun c : Cell i n ↦ c.ιSigmaBoundary))) :=
    isColimitOfPreserves realization (coproductIsCoproduct _)
  let dc : Cocone ((Discrete.functor (fun _ : Cell i n ↦ Δ[n])) ⋙ realization) :=
    { pt := Z
      ι := { app := fun c ↦ d c.as
             naturality := by rintro ⟨c⟩ ⟨c'⟩ f; cases Discrete.eq_of_hom f; simp } }
  let D := ct.desc dc
  have hD (c : Cell i n) : realization.map c.ιSigmaStdSimplex ≫ D = d c :=
    ct.fac _ ⟨c⟩
  have hcomm : realization.map (t i n) ≫ g = realization.map (l i n) ≫ D := by
    apply cB.hom_ext
    rintro ⟨c⟩
    change realization.map c.ιSigmaBoundary ≫ realization.map (t i n) ≫ g =
      realization.map c.ιSigmaBoundary ≫ realization.map (l i n) ≫ D
    have hl : c.ιSigmaBoundary ≫ l i n = (∂Δ[n]).ι ≫ c.ιSigmaStdSimplex :=
      Sigma.ι_map _ _
    calc
      _ = realization.map (c.ιSigmaBoundary ≫ t i n) ≫ g := by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = realization.map (∂Δ[n]).ι ≫ d c := (hd c).symm
      _ = _ := by
        rw [← hD c, ← Category.assoc, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hl]
  let hP := realizedSkeletonPushout i n
  refine ⟨hP.desc g D hcomm, hP.inl_desc _ _ _, ?_⟩
  intro c
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hP.inr_desc, hD]

open SSet.relativeCellComplexOfMono in
private theorem realizedSkeleton_extend {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ)
    (g : realization.obj (SSet.skeletonOfMono i n : SSet) ⟶ TopCat.of (ULift.{u} ℝ)) :
    ∃ h : realization.obj (SSet.skeletonOfMono i (n + 1) : SSet) ⟶ TopCat.of (ULift.{u} ℝ),
      realization.map (r i n) ≫ h = g := by
  let e : realization.obj Δ[n] ≃ₜ (Barycentric ⦋n⦌) := SimplexCategory.toTopHomeo ⦋n⦌
  let : TopologicalSpace.MetrizableSpace (realization.obj (Δ[n] : SSet.{u})) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _ |>.comp e.isEmbedding).metrizableSpace
  have hExt (c : Cell i n) : ∃ h : realization.obj Δ[n] ⟶ TopCat.of (ULift.{u} ℝ),
      realization.map (∂Δ[n]).ι ≫ h = realization.map (c.ιSigmaBoundary ≫ t i n) ≫ g := by
    let F := (realization.map (c.ιSigmaBoundary ≫ t i n) ≫ g).hom
    obtain ⟨h, hh⟩ := ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} ℝ, ℝ)).comp F).exists_extension'
      (realizationSubcomplexClosedEmbedding (∂Δ[n]))
    refine ⟨TopCat.ofHom (ContinuousMap.comp ⟨ULift.up, continuous_uliftUp⟩ h), ?_⟩
    ext x : 1
    exact congrArg ULift.up (congrFun hh x)
  choose d hd using hExt
  obtain ⟨h, hh, _⟩ := realizedSkeleton_desc i n g d hd
  exact ⟨h, hh⟩

open SSet.relativeCellComplexOfMono in
private theorem realizedSubcomplex_extend {X : SSet.{u}} (A : X.Subcomplex)
    (g : realization.obj (A : SSet) ⟶ TopCat.of (ULift.{u} ℝ)) :
    ∃ h : realization.obj X ⟶ TopCat.of (ULift.{u} ℝ), realization.map A.ι ≫ h = g := by
  let K := SSet.relativeCellComplexOfMono A.ι
  let stage (n : ℕ) : realization.obj (K.F.obj n) ⟶ TopCat.of (ULift.{u} ℝ) :=
    Nat.rec (realization.map K.isoBot.hom ≫ g)
      (fun n g₀ ↦ (realizedSkeleton_extend A.ι n g₀).choose) n
  have hstep (n : ℕ) : realization.map (K.F.map (homOfLE (Nat.le_succ n))) ≫
      stage (n + 1) = stage n :=
    (realizedSkeleton_extend A.ι n (stage n)).choose_spec
  have hnat (m n : ℕ) (f : m ⟶ n) :
      realization.map (K.F.map f) ≫ stage n = stage m := by
    have hmn := leOfHom f
    induction n, hmn using Nat.le_induction with
    | base =>
      have : f = 𝟙 _ := Subsingleton.elim _ _
      rw [this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    | succ n hn ih =>
      have hfac : f = homOfLE hn ≫ homOfLE (Nat.le_succ n) := Subsingleton.elim _ _
      rw [hfac, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        Category.assoc, hstep]
      exact ih _
  let F : ℕ ⥤ TopCat.{u} := K.F ⋙ realization
  let hcol := isColimitOfPreserves realization K.isColimit
  let C : Cocone F := ⟨_, ⟨stage, hnat⟩⟩
  refine ⟨hcol.desc C, ?_⟩
  have hf := hcol.fac C 0
  change realization.map (K.incl.app 0) ≫ hcol.desc C = stage 0 at hf
  have h₀ : K.isoBot.inv ≫ K.incl.app 0 = A.ι := K.fac
  calc
    _ = realization.map (K.isoBot.inv ≫ K.incl.app 0) ≫ hcol.desc C :=
      congrArg (fun f ↦ realization.map f ≫ hcol.desc C) h₀.symm
    _ = realization.map K.isoBot.inv ≫ stage 0 := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hf]
    _ = g := by
      change realization.map K.isoBot.inv ≫ realization.map K.isoBot.hom ≫ g = g
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]

private theorem standardSimplex_boundary_range (n : ℕ) :
    Set.range (SimplexCategory.toTopHomeo ⦋n⦌ ∘ realization.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) =
      {p | ¬ Positive p} := by
  classical
  let a₀ : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.stdSimplex.objMk (m := op ⦋n⦌) .id
  have ha₀ (t : Barycentric ⦋n⦌) :
      realizationChart a₀ t = (SimplexCategory.toTopHomeo ⦋n⦌).symm t := by
    change realization.map (SSet.yonedaEquiv.symm a₀)
      ((SSet.toTopSimplex.inv.app ⦋n⦌) (ULift.up t)) = _
    have he : SSet.yonedaEquiv.symm a₀ = 𝟙 Δ[n] := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact SSet.stdSimplex.objEquiv.injective
        (SSet.stdSimplex.objEquiv_yonedaEquiv_id.{u} n).symm
    rw [he, CategoryTheory.Functor.map_id]
    rfl
  ext t
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨m⟩, a, ⟨s⟩, rfl⟩ :=
      exists_simplexMap_eq ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet) y
    change ¬ Positive (SimplexCategory.toTopHomeo ⦋n⦌
      (realization.map (∂Δ[n]).ι (realizationChart a s)))
    let b := SSet.stdSimplex.objEquiv a.val
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range a.val).mp a.property
    rw [realizationChart_naturality]
    change ¬ Positive (SimplexCategory.toTopHomeo ⦋n⦌ (realizationChart a.val s))
    have hb : (Δ[n] : SSet.{u}).map b.op a₀ = a.val := by
      apply SSet.stdSimplex.objEquiv.injective
      change (b ≫ 𝟙 _) = b
      exact Category.comp_id _
    rw [← hb, realizationChart_map, ha₀, Homeomorph.apply_symm_apply]
    intro hp
    exact (hp j).ne' (Finsupp.mapDomain_of_notMem_range s.weights j hj)
  · intro ht
    obtain ⟨⟨m⟩, b, mb, s, hs, rfl⟩ := exists_support_face t
    have hb : (Δ[n] : SSet.{u}).map b.op a₀ ∈ (∂Δ[n]).obj _ := by
      apply (SSet.mem_boundary_iff_notMem_range _).mpr
      change ¬ (∀ i, 0 < (s.map b).weights i) at ht
      push Not at ht
      obtain ⟨j, hj⟩ := ht
      have hj' : j ∉ (↑((s.map b).weights.support) : Set _) :=
        Finsupp.notMem_support_iff.mpr (le_antisymm hj ((s.map b).nonneg _))
      rw [support_eq_range_of_positive b hs] at hj'
      exact ⟨j, hj'⟩
    refine ⟨realizationChart (X := (∂Δ[n] : SSet)) ⟨_, hb⟩ s, ?_⟩
    change SimplexCategory.toTopHomeo ⦋n⦌
      (realization.map (∂Δ[n]).ι (realizationChart _ s)) = _
    rw [realizationChart_naturality]
    change SimplexCategory.toTopHomeo ⦋n⦌
      (realizationChart ((Δ[n] : SSet.{u}).map b.op a₀) s) = _
    rw [realizationChart_map, ha₀, Homeomorph.apply_symm_apply]

private theorem reducesTo_dim_lt_of_boundary {X : SSet.{u}} {n : SimplexCategory}
    {a : X.obj (op n)} {t : Barycentric n} {p : InteriorRepresentative X}
    (h : ReducesTo a t p) (ht : ¬ Positive t) : p.dim < n.len := by
  obtain ⟨m, i, _, e, _, z, hz, rfl, _, _⟩ := h
  have hi := SimplexCategory.len_le_of_mono i
  have he := SimplexCategory.len_le_of_epi e
  apply lt_of_le_of_lt he
  by_contra! hn
  have : IsIso i := (SimplexCategory.isIso_iff_of_mono i).mpr (le_antisymm hi hn)
  exact ht (positive_map_of_epi i hz)

private theorem chart_fiber_interior {X : SSet.{u}} {n : ℕ} (a : X.nonDegenerate n)
    {t s : Barycentric ⦋n⦌} (ht : Positive t)
    (h : realizationChart a.val s = realizationChart a.val t) : s = t := by
  have hn : reduceSimplex a.val s = (⟨n, a, t, ht⟩ : InteriorRepresentative X) := by
    rw [← realizationNormalForm_chart, h, realizationNormalForm_chart]
    exact reduceSimplex_interior ⟨n, a, t, ht⟩
  have hs : Positive s := by
    by_contra hn'
    have hlt := reducesTo_dim_lt_of_boundary (reduceSimplex_reducesTo a.val s) hn'
    rw [hn] at hlt
    exact (Nat.lt_irrefl n) hlt
  have hs' : reduceSimplex a.val s = (⟨n, a, s, hs⟩ : InteriorRepresentative X) :=
    reduceSimplex_interior ⟨n, a, s, hs⟩
  have hst := congrArg (fun p : InteriorRepresentative X ↦
    (⟨p.dim, p.point⟩ : Σ k : ℕ, Barycentric ⦋k⦌)) (hs'.symm.trans hn)
  exact eq_of_heq (Sigma.mk.inj_iff.mp hst).2

private theorem realizationInteriorEmbedding {X : SSet.{u}} [T2Space (realization.obj X)]
    {n : ℕ} (a : X.nonDegenerate n) :
    IsEmbedding (fun t : {t : Barycentric ⦋n⦌ // Positive t} ↦ realizationChart a.val t.val) := by
  let F := realizationChart a.val
  let P := {t | Positive (n := ⦋n⦌) t}
  let V := F '' P
  let f : P → V := fun t ↦ ⟨F t.val, ⟨t.val, t.property, rfl⟩⟩
  have hf : Continuous f := (F.continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := by
    intro t s h
    exact Subtype.ext (chart_fiber_interior a s.property (congrArg Subtype.val h))
  have hc : IsClosedMap f := by
    intro S hS
    obtain ⟨T, hT, hTS⟩ := IsInducing.subtypeVal.isClosed_iff.mp hS
    have h : f '' S = Subtype.val ⁻¹' (F '' T) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.val, ?_, rfl⟩
        change x ∈ Subtype.val ⁻¹' T
        rwa [hTS]
      · rintro ⟨t, ht, he⟩
        obtain ⟨s, hs, hsy⟩ := y.property
        have ht_s := chart_fiber_interior a hs (he.trans hsy.symm)
        subst t
        refine ⟨⟨s, hs⟩, ?_, Subtype.ext hsy⟩
        rw [← hTS]
        exact ht
    rw [h]
    exact ((hT.isCompact.image F.continuous).isClosed).preimage continuous_subtype_val
  exact IsEmbedding.subtypeVal.comp
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hf hi hc).isEmbedding

private def realizationDiskHomeomorph (n : ℕ) :
    P202.Cellular.Disk n ≃ₜ Barycentric ⦋n⦌ :=
  (P202.Topology.diskSimplexParametrization n).choose

private theorem realizationDiskHomeomorph_positive (n : ℕ) (p : P202.Cellular.Disk n) :
    Positive (realizationDiskHomeomorph n p) ↔ ‖p.val‖ < 1 :=
  (P202.Topology.diskSimplexParametrization n).choose_spec p

@[instance_reducible] private def realizationCells (X : SSet.{u}) : P202.Cellular.CellStructure (realization.obj X) where
  Cell n := X.nonDegenerate n
  characteristic n a :=
    (realizationChart a.val).comp ⟨realizationDiskHomeomorph n, (realizationDiskHomeomorph n).continuous⟩

open P202.Cellular in
private theorem realizationOpenCell_eq (X : SSet.{u}) (n : ℕ) (a : X.nonDegenerate n)
    (z : realization.obj X) :
    let := realizationCells X
    z ∈ openCell (realization.obj X) n a ↔
      ∃ t : Barycentric ⦋n⦌, Positive t ∧ realizationChart a.val t = z := by
  let := realizationCells X
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨realizationDiskHomeomorph n (interiorInclusion n p), ?_, rfl⟩
    exact (realizationDiskHomeomorph_positive n _).mpr
      (by
        change ‖p.val‖ < 1
        simpa only [Metric.mem_ball, dist_zero_right] using p.property)
  · rintro ⟨t, ht, rfl⟩
    let p := (realizationDiskHomeomorph n).symm t
    have h : ‖p.val‖ < 1 :=
      (realizationDiskHomeomorph_positive n p).mp (by simpa [p] using ht)
    refine ⟨⟨p.val, by simpa only [Metric.mem_ball, dist_zero_right] using h⟩, ?_⟩
    change realizationChart a.val (realizationDiskHomeomorph n p) = _
    rw [(realizationDiskHomeomorph n).apply_symm_apply]

open P202.Cellular in
@[instance_reducible] private def realizationCWOfHausdorff (X : SSet.{u})
    [T2Space (realization.obj X)] : CWStructure (realization.obj X) := by
  classical
  let := realizationCells X
  have hemb (n : ℕ) (a : Cell (realization.obj X) n) : IsEmbedding (interiorMap _ n a) := by
    let e := realizationDiskHomeomorph n
    have he : ∀ p : OpenDisk n, Positive (e (interiorInclusion n p)) := fun p ↦
      (realizationDiskHomeomorph_positive n _).mpr
        (by
        change ‖p.val‖ < 1
        simpa only [Metric.mem_ball, dist_zero_right] using p.property)
    have he₀ : IsEmbedding (fun p : OpenDisk n ↦ e (interiorInclusion n p)) :=
      e.isEmbedding.comp (IsEmbedding.inclusion Metric.ball_subset_closedBall)
    have h := he₀.codRestrict ({t | Positive t} : Set (Barycentric ⦋n⦌)) he
    exact (realizationInteriorEmbedding a).comp h
  have hdis : (univ : Set (Σ n, Cell (realization.obj X) n)).PairwiseDisjoint
      (fun a ↦ openCell (realization.obj X) a.1 a.2) := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro z hza hzb
    obtain ⟨t, ht, ht'⟩ := (realizationOpenCell_eq X a.1 a.2 z).mp hza
    obtain ⟨s, hs, hs'⟩ := (realizationOpenCell_eq X b.1 b.2 z).mp hzb
    have h' : interiorRealizationEquiv X ⟨a.1, a.2, t, ht⟩ =
        interiorRealizationEquiv X ⟨b.1, b.2, s, hs⟩ := ht'.trans hs'.symm
    have h := (interiorRealizationEquiv X).injective h'
    exact hab (congrArg (fun q : InteriorRepresentative X ↦
      (⟨q.dim, q.simplex⟩ : Σ n, Cell (realization.obj X) n)) h)
  have hcov : ⋃ (n : ℕ) (a : Cell (realization.obj X) n), openCell (realization.obj X) n a =
      univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨p, rfl⟩ := (interiorRealizationEquiv X).surjective z
    exact mem_iUnion₂.mpr ⟨p.dim, p.simplex,
      (realizationOpenCell_eq X _ _ _).mpr ⟨p.point, p.positive, rfl⟩⟩
  have hbd (n : ℕ) (a : Cell (realization.obj X) n) :
      MapsTo (boundaryMap (realization.obj X) n a) univ (skeletonLT (realization.obj X) n) := by
    intro p _
    let t := realizationDiskHomeomorph n (boundaryInclusion n p)
    have ht : ¬ Positive t := by
      intro ht
      have hlt := (realizationDiskHomeomorph_positive n _).mp ht
      have he : ‖p.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
      exact hlt.ne he
    let q := reduceSimplex a.val t
    have hl : q.dim < n := reducesTo_dim_lt_of_boundary (reduceSimplex_reducesTo a.val t) ht
    exact mem_iUnion₂.mpr ⟨q.dim, hl, mem_iUnion.mpr ⟨q.simplex,
      (realizationOpenCell_eq X _ _ _).mpr ⟨q.point, q.positive,
        reducesTo_chart (reduceSimplex_reducesTo a.val t)⟩⟩⟩
  have hfin (n : ℕ) (a : Cell (realization.obj X) n) :
      ∃ F : Finset (Σ m, Cell (realization.obj X) m),
        closedCell (realization.obj X) n a ⊆ ⋃ d ∈ F, openCell (realization.obj X) d.1 d.2 := by
    let A := SSet.Subcomplex.range (SSet.yonedaEquiv.symm a.val)
    let toCell (q : (A : SSet).N) : Σ m, Cell (realization.obj X) m :=
      ⟨q.dim, ⟨q.simplex.val, (SSet.Subcomplex.mem_nonDegenerate_iff A _).mp q.nonDegenerate⟩⟩
    let : Fintype (A : SSet).N := Fintype.ofFinite _
    refine ⟨Finset.univ.image toCell, ?_⟩
    rintro z ⟨p, rfl⟩
    let t := realizationDiskHomeomorph n p
    let q := reduceSimplex a.val t
    have hq : q.simplex.val ∈ A.obj _ := by
      have ha : a.val ∈ A.obj _ := ⟨SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})),
        SSet.yonedaEquiv_symm_app_id a.val⟩
      have hy : realizationChart a.val t ∈ range (realization.map A.ι) :=
        ⟨realizationChart (X := (A : SSet)) ⟨a.val, ha⟩ t,
          realizationChart_naturality A.ι _ t⟩
      have h := (range_realization_subcomplex A _).mp hy
      rwa [realizationNormalForm_chart] at h
    let d : (A : SSet).N := SSet.N.mk ⟨q.simplex.val, hq⟩
      ((SSet.Subcomplex.mem_nonDegenerate_iff A _).mpr q.simplex.property)
    exact mem_iUnion₂.mpr ⟨toCell d, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩,
      (realizationOpenCell_eq X _ _ _).mpr
        ⟨q.point, q.positive, reducesTo_chart (reduceSimplex_reducesTo a.val t)⟩⟩
  have hweak (B : Set (realization.obj X)) :
      IsClosed B ↔ ∀ n (a : Cell (realization.obj X) n),
        IsClosed (characteristic (realization.obj X) n a ⁻¹' B) := by
    refine ⟨fun h n a ↦ h.preimage (characteristic (realization.obj X) n a).continuous, ?_⟩
    intro h
    apply (realizationChart_isClosed_iff X B).mpr
    rintro ⟨n⟩ a
    obtain ⟨m, f, _, q, rfl⟩ := X.exists_nonDegenerate a
    have hc : IsClosed (realizationChart q.val ⁻¹' B) :=
      (realizationDiskHomeomorph m).isQuotientMap.isCoinducing.isClosed_preimage.mp (h m q)
    have he : realizationChart (X.map f.op q.val) ⁻¹' B =
        StdSimplex.map f ⁻¹' (realizationChart q.val ⁻¹' B) := by
      ext t
      exact Iff.of_eq (congrArg (fun z ↦ z ∈ B) (realizationChart_map f q.val t))
    rw [he]
    exact hc.preimage (StdSimplex.continuous_map ℝ f)
  exact P202.Topology.cwStructureOfWeak hemb hdis hcov hbd hfin hweak

open SSet.relativeCellComplexOfMono in
private theorem cell_chart_to_realization {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] {n : ℕ}
    (c : Cell i n) :
    c.ιSigmaStdSimplex ≫ b i n ≫ (SSet.skeletonOfMono i (n + 1)).ι = c.map := by
  rw [← Category.assoc]
  have hc : c.ιSigmaStdSimplex ≫ b i n =
      SSet.Subcomplex.lift c.map c.range_map_le := Sigma.ι_comp_desc _ _
  rw [hc, SSet.Subcomplex.lift_ι]

private theorem simplex_bump (X : SSet.{u}) {n : ℕ} (a : X.nonDegenerate n)
    (t : Barycentric ⦋n⦌) (ht : Positive t) (y : realization.obj X)
    (h : realizationChart a.val t ≠ y) :
    ∃ b : C(Barycentric ⦋n⦌, ℝ), b t = 1 ∧
      (∀ s, ¬ Positive s → b s = 0) ∧
      (∀ s, Positive s → realizationChart a.val s = y → b s = 0) := by
  let : TopologicalSpace.MetrizableSpace (Barycentric ⦋n⦌) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).metrizableSpace
  let S : Set (Barycentric ⦋n⦌) := {s | ¬ Positive s}
  let T : Set (Barycentric ⦋n⦌) := {s | Positive s ∧ realizationChart a.val s = y}
  have hS : IsClosed S := by
    apply isOpen_compl_iff.mp
    change IsOpen {s | ¬ ¬ Positive s}
    have he : ({s | ¬ ¬ Positive s} : Set (Barycentric ⦋n⦌)) =
        ⋂ j : Fin (n + 1), ({s | 0 < s.weights j} : Set (Barycentric ⦋n⦌)) := by
      ext s
      simp [Positive]
    rw [he]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt continuous_const (StdSimplex.continuous_weights_apply ℝ j)
  have hT : IsClosed T := by
    by_cases hT : T.Nonempty
    · obtain ⟨s, hs, hsy⟩ := hT
      have he : T = {s} := by
        ext z
        constructor
        · rintro ⟨_, hzy⟩
          exact Set.mem_singleton_iff.mpr (chart_fiber_interior a hs (hzy.trans hsy.symm))
        · rintro hz
          obtain rfl := Set.mem_singleton_iff.mp hz
          exact ⟨hs, hsy⟩
      rw [he]
      exact isClosed_singleton
    · rw [Set.not_nonempty_iff_eq_empty.mp hT]
      exact isClosed_empty
  have hd : Disjoint (S ∪ T) {t} := by
    rw [Set.disjoint_singleton_right]
    rintro (ht' | ⟨_, h'⟩)
    · exact ht' ht
    · exact h h'
  obtain ⟨b, hb, hbt, _⟩ := exists_continuous_zero_one_of_isClosed
    (hS.union hT) isClosed_singleton hd
  exact ⟨b, hbt (Set.mem_singleton t),
    fun s hs ↦ hb (Or.inl hs), fun s hs hsy ↦ hb (Or.inr ⟨hs, hsy⟩)⟩

open SSet.relativeCellComplexOfMono in
private theorem realization_scalar_separation (X : SSet.{u}) (p q : InteriorRepresentative X)
    (hle : q.dim ≤ p.dim) (hne : interiorRealizationEquiv X p ≠ interiorRealizationEquiv X q) :
    ∃ f : C(realization.obj X, ℝ), f (interiorRealizationEquiv X p) ≠
      f (interiorRealizationEquiv X q) := by
  classical
  let n := p.dim
  let i : ((⊥ : X.Subcomplex) : SSet) ⟶ X := (⊥ : X.Subcomplex).ι
  let A := SSet.skeletonOfMono i (n + 1)
  let A₀ := SSet.skeletonOfMono i n
  let Z := TopCat.of (ULift.{u} ℝ)
  let c (p : X.nonDegenerate n) : Cell i n := ⟨p.val, p.property, by simp [i]⟩
  let g₀ : realization.obj (A₀ : SSet) ⟶ Z := TopCat.ofHom (ContinuousMap.const _ (ULift.up 0))
  obtain ⟨ψ, hψ, hψbd, hψq⟩ := simplex_bump X p.simplex p.point p.positive
    (interiorRealizationEquiv X q) hne
  let D (a : Cell i n) : realization.obj Δ[n] ⟶ Z :=
    if a = c p.simplex then TopCat.ofHom ⟨fun z ↦ ULift.up (ψ (SimplexCategory.toTopHomeo ⦋n⦌ z)),
      continuous_uliftUp.comp (ψ.continuous.comp (SimplexCategory.toTopHomeo ⦋n⦌).continuous)⟩
    else TopCat.ofHom (ContinuousMap.const _ (ULift.up 0))
  have hD (a : Cell i n) : realization.map (∂Δ[n]).ι ≫ D a =
      realization.map (a.ιSigmaBoundary ≫ t i n) ≫ g₀ := by
    ext z : 1
    change D a (realization.map (∂Δ[n]).ι z) = ULift.up 0
    by_cases ha : a = c p.simplex
    · simp only [D, ite_eq_left ha]
      apply congrArg ULift.up
      apply hψbd
      have hh := Set.mem_range_self (f := SimplexCategory.toTopHomeo ⦋n⦌ ∘
        realization.map (∂Δ[n]).ι) z
      rw [standardSimplex_boundary_range] at hh
      exact hh
    · simp [D, ha]
  obtain ⟨g, hg₀, hgD⟩ := realizedSkeleton_desc i n g₀ D hD
  obtain ⟨h, hh⟩ := realizedSubcomplex_extend A g
  have heval (a : X.nonDegenerate n) (s : Barycentric ⦋n⦌) :
      h (realizationChart a.val s) = D (c a) ((SimplexCategory.toTopHomeo ⦋n⦌).symm s) := by
    let z := (SimplexCategory.toTopHomeo ⦋n⦌).symm s
    change (realization.map (c a).map ≫ h) z = _
    have hfac : ((c a).ιSigmaStdSimplex ≫ b i n) ≫ A.ι = (c a).map :=
      (Category.assoc _ _ _).trans (cell_chart_to_realization i (c a))
    rw [← hfac, CategoryTheory.Functor.map_comp realization
      ((c a).ιSigmaStdSimplex ≫ b i n) A.ι, Category.assoc, hh, hgD]
  have hep : h (interiorRealizationEquiv X p) = ULift.up 1 := by
    change h (realizationChart p.simplex.val p.point) = _
    rw [heval]
    simp only [D, ite_eq_left rfl]
    change ULift.up (ψ (SimplexCategory.toTopHomeo ⦋n⦌
      ((SimplexCategory.toTopHomeo ⦋n⦌).symm p.point))) = _
    rw [Homeomorph.apply_symm_apply, hψ]
  have heq : h (interiorRealizationEquiv X q) = ULift.up 0 := by
    rcases Nat.lt_or_eq_of_le hle with hlt | he
    · have hq : q.simplex.val ∈ A₀.obj _ :=
        SSet.skeleton_le_skeletonOfMono i n _ (by
          exact (X.mem_skeleton_obj_iff_of_nonDegenerate q.simplex n).mpr hlt)
      obtain ⟨z, hz⟩ := (range_realization_subcomplex A₀ (interiorRealizationEquiv X q)).mpr
        (by
          change ((interiorRealizationEquiv X).symm ((interiorRealizationEquiv X) q)).simplex.val ∈
            A₀.obj _
          rw [Equiv.symm_apply_apply]
          exact hq)
      rw [← hz]
      have hfac : A₀.ι = r i n ≫ A.ι := rfl
      rw [hfac, CategoryTheory.Functor.map_comp]
      change (realization.map (r i n) ≫ realization.map A.ι ≫ h) z = _
      rw [hh, hg₀]
      rfl
    · obtain ⟨m, a, s, hs⟩ := q
      change m = n at he
      subst m
      change h (realizationChart a.val s) = _
      rw [heval]
      by_cases ha : c a = c p.simplex
      · have ha' : a = p.simplex := Subtype.ext (congrArg Cell.simplex ha)
        subst a
        simp only [D, ite_eq_left rfl]
        change ULift.up (ψ (SimplexCategory.toTopHomeo ⦋n⦌
          ((SimplexCategory.toTopHomeo ⦋n⦌).symm s))) = _
        rw [Homeomorph.apply_symm_apply, hψq s hs rfl]
      · simp [D, ha]
  refine ⟨⟨fun x ↦ (h x).down, continuous_uliftDown.comp h.hom.continuous⟩, ?_⟩
  change (h (interiorRealizationEquiv X p)).down ≠ (h (interiorRealizationEquiv X q)).down
  rw [hep, heq]
  exact one_ne_zero

private theorem realizationT2 (X : SSet.{u}) : T2Space (realization.obj X) := by
  apply P202.Topology.t2Space_of_continuous_scalar_separation
  intro x y h
  obtain ⟨p, rfl⟩ := (interiorRealizationEquiv X).surjective x
  obtain ⟨q, rfl⟩ := (interiorRealizationEquiv X).surjective y
  rcases le_total q.dim p.dim with hle | hle
  · exact realization_scalar_separation X p q hle h
  · obtain ⟨f, hf⟩ := realization_scalar_separation X q p hle h.symm
    exact ⟨f, hf.symm⟩

/-- The CW structure on the given realization, indexed by its nondegenerate simplices. -/
@[instance_reducible] def realizationCWStructure (X : SSet.{u}) :
    P202.Cellular.CWStructure (realization.obj X) := by
  let := realizationT2 X
  exact realizationCWOfHausdorff X

section SimplicialSubcomplex

open P202.Cellular
variable {X : SSet.{u}}

local instance : CWStructure (realization.obj X) := realizationCWStructure X

private theorem mem_realizationSubcomplex_iff (A : X.Subcomplex) (z : realization.obj X) :
    z ∈ range (realization.map A.ι) ↔ ∃ (n : ℕ) (a : X.nonDegenerate n),
      a.val ∈ A.obj (op ⦋n⦌) ∧ z ∈ openCell (realization.obj X) n a := by
  obtain ⟨p, rfl⟩ := (interiorRealizationEquiv X).surjective z
  rw [range_realization_subcomplex]
  change ((interiorRealizationEquiv X).symm ((interiorRealizationEquiv X) p)).simplex.val ∈
    A.obj _ ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · intro hp
    exact ⟨p.dim, p.simplex, hp, (realizationOpenCell_eq X _ _ _).mpr ⟨p.point, p.positive, rfl⟩⟩
  · rintro ⟨n, a, ha, h⟩
    obtain ⟨t, ht, htp⟩ := (realizationOpenCell_eq X n a _).mp h
    have hrep : interiorRealizationEquiv X ⟨n, a, t, ht⟩ = interiorRealizationEquiv X p := htp
    obtain rfl := (interiorRealizationEquiv X).injective hrep
    exact ha

/-- A simplicial subcomplex determines the CW subcomplex with those same cells. -/
def realizationCWSubcomplex (A : X.Subcomplex) : Subcomplex (realization.obj X) where
  cells n := {a | a.val ∈ A.obj (op ⦋n⦌)}
  contains_closures n a ha := by
    have hc : closure (openCell (realization.obj X) n a) ⊆ range (realization.map A.ι) := by
      apply closure_minimal _ (realizationSubcomplexClosedEmbedding A).isClosed_range
      intro z hz
      exact (mem_realizationSubcomplex_iff A z).mpr ⟨n, a, ha, hz⟩
    intro z hz
    obtain ⟨m, b, hb, hzb⟩ := (mem_realizationSubcomplex_iff A z).mp (hc hz)
    exact Set.mem_iUnion₂.mpr ⟨m, ⟨b, hb⟩, hzb⟩

theorem realizationCWSubcomplex_carrier (A : X.Subcomplex) :
    (realizationCWSubcomplex A).carrier = range (realization.map A.ι) := by
  ext z
  rw [mem_realizationSubcomplex_iff]
  change (z ∈ ⋃ (n : ℕ) (a : {b : X.nonDegenerate n // b.val ∈ A.obj (op ⦋n⦌)}),
    openCell (realization.obj X) n a.val) ↔ _
  simp only [Set.mem_iUnion, Subtype.exists, exists_prop]

/-- The realized simplicial skeleton has the same carrier as the CW skeleton. -/
theorem realizationSkeletonRange (X : SSet.{u}) (n : ℕ) :
    range (realization.map (X.skeleton n).ι) = skeletonLT (realization.obj X) n := by
  ext z
  rw [mem_realizationSubcomplex_iff]
  simp only [skeletonLT, Set.mem_iUnion, SSet.mem_skeleton_obj_iff_of_nonDegenerate]
  constructor
  · rintro ⟨m, a, ha, hz⟩
    exact ⟨m, ha, a, hz⟩
  · rintro ⟨m, ha, a, hz⟩
    exact ⟨m, a, ha, hz⟩

/-- Each simplicial vertex is a one-point CW subcomplex of its realization. -/
theorem realizationVertexSubcomplex (a : X _⦋0⦌) :
    ∃ A : Subcomplex (realization.obj X), A.carrier = {vertex a} := by
  let c : X.nonDegenerate 0 := ⟨a, by simp⟩
  have hc : openCell (realization.obj X) 0 c = {vertex a} := by
    ext z
    rw [Set.mem_singleton_iff]
    refine (realizationOpenCell_eq X 0 c z).trans ?_
    constructor
    · rintro ⟨t, _, rfl⟩
      exact realizationChart_zero a t
    · rintro rfl
      refine ⟨StdSimplex.single 0, ?_, realizationChart_zero a _⟩
      intro j
      have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
      rw [hj]
      simp
  let cells (n : ℕ) : Set (Cell (realization.obj X) n) :=
    {b | (⟨n, b⟩ : Σ m, Cell (realization.obj X) m) = ⟨0, c⟩}
  have hlabel (n : ℕ) (b : Cell (realization.obj X) n) (hb : b ∈ cells n) :
      openCell (realization.obj X) n b = {vertex a} := by
    change (⟨n, b⟩ : Σ m, Cell (realization.obj X) m) = ⟨0, c⟩ at hb
    obtain rfl : n = 0 := congrArg Sigma.fst hb
    obtain rfl : b = c := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
    exact hc
  have hcarrier : ⋃ (n : ℕ) (b : cells n), openCell (realization.obj X) n b.val =
      {vertex a} := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, b, hzb⟩ := Set.mem_iUnion₂.mp hz
      rwa [← hlabel n b.val b.property]
    · intro hz
      exact Set.mem_iUnion₂.mpr ⟨0, ⟨c, rfl⟩, hc ▸ hz⟩
  refine ⟨{ cells := cells, contains_closures := ?_ }, hcarrier⟩
  intro n b hb
  rw [hlabel n b hb, hcarrier, isClosed_singleton.closure_eq]

end SimplicialSubcomplex

theorem realizationCW : TopologyRealizationSpec.realizationCW.{u} := by
  intro X
  refine ⟨realizationCWStructure X, ?_, realizationSkeletonRange X⟩
  intro n
  refine ⟨Equiv.refl _, fun a ↦ ?_⟩
  exact ⟨(realizationDiskHomeomorph n).trans Homeomorph.ulift.symm, fun _ ↦ rfl⟩

theorem realizationWhitehead : TopologyRealizationSpec.realizationWhitehead.{u,v} :=
  realizationWhitehead_of_CW realizationCW realizationCW

/-! Product of two representable simplicial sets via the shuffle triangulation. -/

open P202Specs.ShuffleModel in
private def shuffleSimplexLabel {p q : ℕ} (s : LatticePath p q) :
    (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋p + q⦌ :=
  SSet.prodStdSimplex.objEquiv.symm (s.horizontal.prod s.vertical)

open P202Specs.ShuffleModel in
private theorem exists_shuffleChart (p q : ℕ) (x : realization.obj (Δ[p] ⊗ Δ[q] : SSet.{u})) :
    ∃ (s : LatticePath p q) (t : Barycentric ⦋p + q⦌),
      realizationChart (shuffleSimplexLabel s) t = x := by
  obtain ⟨⟨m⟩, a, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (Δ[p] ⊗ Δ[q]) x
  obtain ⟨k, f, _, z₀, hz₀⟩ := (Δ[p] ⊗ Δ[q] : SSet.{u}).exists_nonDegenerate a
  obtain ⟨z, hz⟩ := SSet.prodStdSimplex.exists_nonDegenerate_max_dim z₀ rfl
  obtain ⟨w, hw⟩ := (SSet.stdSimplex.mem_ofSimplex_obj_iff z.val z₀.val).mp hz
  let c := SSet.prodStdSimplex.objEquiv z.val
  let s : LatticePath p q :=
    ⟨⟨OrderHom.fst.comp c, OrderHom.snd.comp c⟩, fun j ↦ by
      have h := (SSet.prodStdSimplex.nonDegenerate_max_dim_iff z.val rfl).mp z.property
      exact congrArg Fin.val (DFunLike.congr_fun h j)⟩
  have hs : shuffleSimplexLabel s = z.val := by
    apply SSet.prodStdSimplex.objEquiv.injective
    exact SSet.prodStdSimplex.objEquiv_apply_symm_apply _
  refine ⟨s, (t.map f).map (SSet.stdSimplex.objEquiv w), ?_⟩
  change _ = realizationChart a t
  rw [hs, hz₀, realizationChart_map f]
  refine (realizationChart_map (SSet.stdSimplex.objEquiv w) z.val _).symm.trans ?_
  exact congrArg (fun a ↦ realizationChart a (t.map f)) hw.symm

private theorem standardSimplex_chart {m n : ℕ} (a : (Δ[n] : SSet.{u}) _⦋m⦌)
    (t : Barycentric ⦋m⦌) :
    SimplexCategory.toTopHomeo ⦋n⦌ (realizationChart a t) =
      t.map (SSet.stdSimplex.objEquiv a) := by
  have h : SSet.yonedaEquiv.symm a = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv a) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SSet.stdSimplex.objEquiv.injective
    have hn := SSet.yonedaEquiv_naturality (SSet.stdSimplex.objEquiv a) (𝟙 (Δ[n] : SSet.{u}))
    rw [Category.comp_id] at hn
    rw [← hn]
    change _ = SSet.stdSimplex.objEquiv a ≫ SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (𝟙 _))
    rw [SSet.stdSimplex.objEquiv_yonedaEquiv_id.{u}, Category.comp_id]
  change SimplexCategory.toTopHomeo ⦋n⦌ (realization.map (SSet.yonedaEquiv.symm a)
    ((SimplexCategory.toTopHomeo ⦋m⦌).symm t)) = _
  rw [h, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]

private def standardProductMap (p q : ℕ) :
    realization.obj (Δ[p] ⊗ Δ[q] : SSet.{u}) → Barycentric ⦋p⦌ × Barycentric ⦋q⦌ :=
  fun x ↦ (SimplexCategory.toTopHomeo ⦋p⦌ (realization.map (fst Δ[p] Δ[q]) x),
    SimplexCategory.toTopHomeo ⦋q⦌ (realization.map (snd Δ[p] Δ[q]) x))

open P202Specs.ShuffleModel in
private theorem standardProductMap_chart {p q : ℕ} (s : LatticePath p q)
    (t : Barycentric ⦋p + q⦌) :
    standardProductMap p q (realizationChart (shuffleSimplexLabel s) t) =
      parametrization s t := by
  apply Prod.ext
  · change SimplexCategory.toTopHomeo ⦋p⦌
      (realization.map (fst Δ[p] Δ[q]) (realizationChart (shuffleSimplexLabel s) t)) =
      t.map s.horizontal
    rw [realizationChart_naturality, standardSimplex_chart]
    rfl
  · change SimplexCategory.toTopHomeo ⦋q⦌
      (realization.map (snd Δ[p] Δ[q]) (realizationChart (shuffleSimplexLabel s) t)) =
      t.map s.vertical
    rw [realizationChart_naturality, standardSimplex_chart]
    rfl

open P202Specs.ShuffleModel in
private theorem standardProductMap_bijective (p q : ℕ) :
    Function.Bijective (standardProductMap.{u} p q) := by
  constructor
  · intro x y h
    obtain ⟨s, u, rfl⟩ := exists_shuffleChart p q x
    obtain ⟨t, v, rfl⟩ := exists_shuffleChart p q y
    rw [standardProductMap_chart, standardProductMap_chart] at h
    obtain rfl : u = v := P202.ShuffleTriangulation.same_barycentric_coordinates s t u v h
    obtain ⟨⟨m⟩, a, _, w, hw, rfl⟩ := exists_support_face u
    rw [← realizationChart_map, ← realizationChart_map]
    refine congrArg (fun c ↦ realizationChart c w) ?_
    apply SSet.prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro j
    have hj : a.toOrderHom j ∈ (↑((w.map a).weights.support) : Set _) :=
      (support_eq_range_of_positive a hw).symm ▸ Set.mem_range_self j
    have hv := P202.ShuffleTriangulation.positive_weight_vertex_eq s t (w.map a) h
      (a.toOrderHom j) (lt_of_le_of_ne ((w.map a).nonneg _) (Finsupp.mem_support_iff.mp hj).symm)
    rw [SSet.prodStdSimplex.objEquiv_map_apply, SSet.prodStdSimplex.objEquiv_map_apply]
    simp only [shuffleSimplexLabel, SSet.prodStdSimplex.objEquiv_apply_symm_apply]
    exact Prod.ext
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) (show Finsupp.single (s.horizontal (a.toOrderHom j)) (1 : ℝ) =
        Finsupp.single (t.horizontal (a.toOrderHom j)) 1 from Finsupp.ext (congrFun (congrArg Prod.fst hv))))
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) (show Finsupp.single (s.vertical (a.toOrderHom j)) (1 : ℝ) =
        Finsupp.single (t.vertical (a.toOrderHom j)) 1 from Finsupp.ext (congrFun (congrArg Prod.snd hv))))
  · intro x
    obtain ⟨s, t, ht⟩ := P202.ShuffleTriangulation.coverage p q x
    exact ⟨realizationChart (shuffleSimplexLabel s) t, (standardProductMap_chart s t).trans ht⟩

private def standardProductHomeomorph (p q : ℕ) :
    realization.obj (Δ[p] ⊗ Δ[q] : SSet.{u}) ≃ₜ Barycentric ⦋p⦌ × Barycentric ⦋q⦌ := by
  let : T2Space (Barycentric ⦋p⦌) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space (Barycentric ⦋q⦌) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : CompactSpace (realization.obj (Δ[p] ⊗ Δ[q] : SSet.{u})) := by
    apply isCompact_univ_iff.mp
    rw [show (univ : Set (realization.obj (Δ[p] ⊗ Δ[q] : SSet.{u}))) =
      ⋃ s : P202Specs.ShuffleModel.LatticePath p q, range (realizationChart (shuffleSimplexLabel s)) by
        apply Set.eq_univ_of_forall (fun x ↦ ?_) |>.symm
        obtain ⟨s, t, rfl⟩ := exists_shuffleChart p q x
        exact Set.mem_iUnion.mpr ⟨s, Set.mem_range_self t⟩]
    exact isCompact_iUnion fun s ↦ isCompact_range (realizationChart (shuffleSimplexLabel s)).continuous
  let e := Equiv.ofBijective (standardProductMap p q) (standardProductMap_bijective p q)
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  exact ((SimplexCategory.toTopHomeo ⦋p⦌).continuous.comp
    (realization.map (fst Δ[p] Δ[q])).hom.continuous).prodMk
    ((SimplexCategory.toTopHomeo ⦋q⦌).continuous.comp
      (realization.map (snd Δ[p] Δ[q])).hom.continuous)

private theorem standardProductHomeomorph_apply (p q : ℕ)
    (x : realization.obj (Δ[p] ⊗ Δ[q] : SSet.{u})) :
    standardProductHomeomorph p q x = standardProductMap p q x := rfl

private theorem standardProductHomeomorph_naturality {a b m n : ℕ}
    (f : ⦋a⦌ ⟶ ⦋m⦌) (g : ⦋b⦌ ⟶ ⦋n⦌)
    (s : Barycentric ⦋a⦌) (t : Barycentric ⦋b⦌) :
    realization.map (SSet.stdSimplex.map f ⊗ₘ SSet.stdSimplex.map g)
      ((standardProductHomeomorph.{u} a b).symm (s, t)) =
        (standardProductHomeomorph m n).symm (s.map f, t.map g) := by
  let z := (standardProductHomeomorph.{u} a b).symm (s, t)
  have hz : standardProductMap a b z = (s, t) :=
    (standardProductHomeomorph a b).apply_symm_apply (s, t)
  apply (standardProductHomeomorph m n).injective
  rw [Homeomorph.apply_symm_apply, standardProductHomeomorph_apply]
  change standardProductMap m n
    (realization.map (SSet.stdSimplex.map f ⊗ₘ SSet.stdSimplex.map g) z) = _
  apply Prod.ext
  · change SimplexCategory.toTopHomeo ⦋m⦌ (realization.map (fst Δ[m] Δ[n])
      (realization.map (SSet.stdSimplex.map f ⊗ₘ SSet.stdSimplex.map g) z)) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_fst,
      CategoryTheory.Functor.map_comp, TopCat.comp_app, SimplexCategory.toTopHomeo_naturality_apply]
    exact congrArg (fun v : Barycentric ⦋a⦌ × Barycentric ⦋b⦌ ↦ v.1.map f) hz
  · change SimplexCategory.toTopHomeo ⦋n⦌ (realization.map (snd Δ[m] Δ[n])
      (realization.map (SSet.stdSimplex.map f ⊗ₘ SSet.stdSimplex.map g) z)) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_snd,
      CategoryTheory.Functor.map_comp, TopCat.comp_app, SimplexCategory.toTopHomeo_naturality_apply]
    exact congrArg (fun v : Barycentric ⦋a⦌ × Barycentric ⦋b⦌ ↦ v.2.map g) hz

private def productChart {X Y : SSet.{u}} {m n : SimplexCategory} (x : X.obj (op m))
    (y : Y.obj (op n)) (s : Barycentric m) (t : Barycentric n) :
    realization.obj (X ⊗ Y) :=
  realization.map (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
    ((standardProductHomeomorph m.len n.len).symm (s, t))

private theorem productChart_naturality {X Y : SSet.{u}} {k l m n : SimplexCategory}
    (f : k ⟶ m) (g : l ⟶ n) (x : X.obj (op m)) (y : Y.obj (op n))
    (s : Barycentric k) (t : Barycentric l) :
    productChart (X.map f.op x) (Y.map g.op y) s t =
      productChart x y (s.map f) (t.map g) := by
  obtain ⟨k⟩ := k
  obtain ⟨l⟩ := l
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  simp only [productChart, ← SSet.yonedaEquiv_symm_naturality_left, ← tensorHom_comp_tensorHom,
    CategoryTheory.Functor.map_comp, TopCat.comp_app, standardProductHomeomorph_naturality]

private def productChartLiftRight {X Y : SSet.{u}} {m : SimplexCategory} (x : X.obj (op m))
    (s : Barycentric m) : realization.obj Y → realization.obj (X ⊗ Y) :=
  realizationLift Y (fun y t ↦ productChart x y s t) (by
    intro n l g y t
    have h := productChart_naturality (𝟙 m) g x y s t
    have hi : s.map (𝟙 m : m ⟶ m) = s := StdSimplex.map_id s
    rwa [hi, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h)

private theorem productChartLiftRight_chart {X Y : SSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m)) (y : Y.obj (op n)) (s : Barycentric m) (t : Barycentric n) :
    productChartLiftRight x s (realizationChart y t) = productChart x y s t :=
  realizationLift_chart _ _ y t

private def productInverse {X Y : SSet.{u}} :
    realization.obj X × realization.obj Y → realization.obj (X ⊗ Y) :=
  fun p ↦ realizationLift X (fun x s ↦ productChartLiftRight x s) (by
    intro m k f x s
    funext u
    obtain ⟨n, y, ⟨t⟩, rfl⟩ := exists_simplexMap_eq Y u
    change productChartLiftRight (X.map f.op x) s (realizationChart y t) =
      productChartLiftRight x (s.map f) (realizationChart y t)
    rw [productChartLiftRight_chart, productChartLiftRight_chart]
    have h := productChart_naturality f (𝟙 n) x y s t
    have hi : t.map (𝟙 n : n ⟶ n) = t := StdSimplex.map_id t
    rwa [hi, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h) p.1 p.2

private theorem productInverse_chart {X Y : SSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m)) (y : Y.obj (op n)) (s : Barycentric m) (t : Barycentric n) :
    productInverse (realizationChart x s, realizationChart y t) = productChart x y s t := by
  unfold productInverse
  rw [realizationLift_chart, productChartLiftRight_chart]

private theorem productChart_continuous {X Y : SSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m)) (y : Y.obj (op n)) :
    Continuous (fun p : Barycentric m × Barycentric n ↦ productChart x y p.1 p.2) :=
  (realization.map (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)).hom.continuous.comp
    (standardProductHomeomorph m.len n.len).symm.continuous

private def productInverseCurried (X Y : SSet.{u}) :
    C(realization.obj X, C(realization.obj Y, realization.obj (X ⊗ Y))) := by
  let A := realization.obj X
  let B := realization.obj Y
  let Z := realization.obj (X ⊗ Y)
  have hchart {m n : SimplexCategory} (x : X.obj (op m)) (y : Y.obj (op n)) :
      Continuous (fun p : Barycentric m × Barycentric n ↦
        productInverse (realizationChart x p.1, realizationChart y p.2)) := by
    simpa only [productInverse_chart] using productChart_continuous x y
  have hleft {m : SimplexCategory} (x : X.obj (op m)) :
      Continuous (fun p : Barycentric m × B ↦ productInverse (realizationChart x p.1, p.2)) := by
    have hs (y : B) : Continuous (fun t : Barycentric m ↦ productInverse (realizationChart x t, y)) := by
      obtain ⟨n, a, ⟨t⟩, rfl⟩ := exists_simplexMap_eq Y y
      exact (hchart x a).comp (continuous_id.prodMk continuous_const)
    let F (y : B) : C(Barycentric m, Z) := ⟨_, hs y⟩
    have hF : Continuous F := (realizationChart_continuous_iff Y F).mpr (fun n a ↦ by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (hchart x a).comp continuous_swap)
    let : T2Space (Barycentric m) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩).comp continuous_swap
  have hs (x : A) : Continuous (fun y : B ↦ productInverse (x, y)) := by
    obtain ⟨n, a, ⟨t⟩, rfl⟩ := exists_simplexMap_eq X x
    exact (hleft a).comp (continuous_const.prodMk continuous_id)
  let F (x : A) : C(B, Z) := ⟨_, hs x⟩
  have hF : Continuous F := (realizationChart_continuous_iff X F).mpr (fun m a ↦
    ContinuousMap.continuous_of_continuous_uncurry _ (hleft a))
  exact ⟨F, hF⟩

private theorem productInverse_continuous {X Y : SSet.{u}} :
    Continuous (X := compactlyGeneratedProduct (realization.obj X) (realization.obj Y))
      (productInverse (X := X) (Y := Y)) := by
  let A := realization.obj X
  let B := realization.obj Y
  let Z := realization.obj (X ⊗ Y)
  let T := compactlyGeneratedProduct A B
  let F := productInverseCurried X Y
  let M := compactlyGeneratedMappingSpace B Z
  have hF' : Continuous (Y := M) F := (kificationContinuity A (TopCat.of C(B, Z)) F).mpr F.continuous
  have hT : Continuous (X := T) (Y := TopCat.of (A × B)) (id : A × B → A × B) :=
    (kificationContinuity T (TopCat.of (A × B)) id).mp continuous_id
  have hswap : Continuous (X := T) (Y := compactlyGeneratedProduct B M)
      (fun p : A × B ↦ (p.2, F p.1)) :=
    (compactlyGeneratedProductContinuity T B M _).mpr
      ⟨continuous_snd.comp hT, hF'.comp (continuous_fst.comp hT)⟩
  exact (compactlyGeneratedEvaluation B Z).comp hswap

private def productProjection (X Y : SSet.{u}) :
    realization.obj (X ⊗ Y) ⟶ compactlyGeneratedProduct (realization.obj X) (realization.obj Y) :=
  @TopCat.ofHom _ _ (realization.obj (X ⊗ Y)).str
    (compactlyGeneratedProduct (realization.obj X) (realization.obj Y)).str
    ⟨fun z ↦ (realization.map (fst X Y) z, realization.map (snd X Y) z),
    (compactlyGeneratedProductContinuity (realization.obj (X ⊗ Y))
      (realization.obj X) (realization.obj Y) _).mpr
      ⟨(realization.map (fst X Y)).hom.continuous, (realization.map (snd X Y)).hom.continuous⟩⟩

private theorem productProjection_chart {X Y : SSet.{u}} {m n : SimplexCategory}
    (x : X.obj (op m)) (y : Y.obj (op n)) (s : Barycentric m) (t : Barycentric n) :
    productProjection X Y (productChart x y s t) = (realizationChart x s, realizationChart y t) := by
  let z := (standardProductHomeomorph.{u} m.len n.len).symm (s, t)
  have hz : standardProductMap m.len n.len z = (s, t) :=
    (standardProductHomeomorph m.len n.len).apply_symm_apply (s, t)
  apply Prod.ext
  · change realization.map (fst X Y)
      (realization.map (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) z) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_fst,
      CategoryTheory.Functor.map_comp, TopCat.comp_app]
    have hz₁ : SimplexCategory.toTopHomeo m (realization.map (fst Δ[m.len] Δ[n.len]) z) = s :=
      congrArg Prod.fst hz
    exact congrArg (realization.map (SSet.yonedaEquiv.symm x))
      ((SimplexCategory.toTopHomeo m).symm_apply_eq.mpr hz₁.symm).symm
  · change realization.map (snd X Y)
      (realization.map (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) z) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, tensorHom_snd,
      CategoryTheory.Functor.map_comp, TopCat.comp_app]
    have hz₂ : SimplexCategory.toTopHomeo n (realization.map (snd Δ[m.len] Δ[n.len]) z) = t :=
      congrArg Prod.snd hz
    exact congrArg (realization.map (SSet.yonedaEquiv.symm y))
      ((SimplexCategory.toTopHomeo n).symm_apply_eq.mpr hz₂.symm).symm

private theorem productInverse_projection (X Y : SSet.{u}) :
    Function.LeftInverse productInverse (productProjection X Y) := by
  intro z
  obtain ⟨⟨n⟩, ⟨x, y⟩, ⟨s⟩, rfl⟩ := exists_simplexMap_eq (X ⊗ Y) z
  change productInverse (realization.map (fst X Y) (realizationChart (x, y) s),
    realization.map (snd X Y) (realizationChart (x, y) s)) = realizationChart (x, y) s
  erw [realizationChart_naturality, realizationChart_naturality]
  change productInverse (realizationChart x s, realizationChart y s) = _
  rw [productInverse_chart]
  let v := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  have h : standardProductMap n n (realizationChart (X := Δ[n] ⊗ Δ[n]) (v, v) s) = (s, s) := by
    change (SimplexCategory.toTopHomeo ⦋n⦌
      (realization.map (fst Δ[n] Δ[n]) (realizationChart (v, v) s)),
      SimplexCategory.toTopHomeo ⦋n⦌
      (realization.map (snd Δ[n] Δ[n]) (realizationChart (v, v) s))) = _
    erw [realizationChart_naturality, realizationChart_naturality]
    change (SimplexCategory.toTopHomeo ⦋n⦌ (realizationChart v s),
      SimplexCategory.toTopHomeo ⦋n⦌ (realizationChart v s)) = _
    simp only [standardSimplex_chart, v, SSet.stdSimplex.objEquiv_yonedaEquiv_id.{u}]
    have hs : s.map (𝟙 ⦋n⦌ : ⦋n⦌ ⟶ ⦋n⦌) = s := StdSimplex.map_id s
    rw [hs]
  have he := (standardProductHomeomorph.{u} n n).symm_apply_eq.mpr h.symm
  unfold productChart
  erw [he, realizationChart_naturality]
  refine congrArg (fun a ↦ realizationChart a s) ?_
  exact Prod.ext (SSet.yonedaEquiv_symm_app_id x) (SSet.yonedaEquiv_symm_app_id y)

theorem realizationProduct : TopologyRealizationSpec.realizationProduct.{u} := by
  intro X Y
  refine ⟨{ hom := productProjection X Y
            inv := @TopCat.ofHom _ _
              (compactlyGeneratedProduct (realization.obj X) (realization.obj Y)).str
              (realization.obj (X ⊗ Y)).str ⟨productInverse, productInverse_continuous⟩
            hom_inv_id := ?_
            inv_hom_id := ?_ }, fun _ ↦ rfl⟩
  · ext z : 1
    exact productInverse_projection X Y z
  · ext p : 1
    obtain ⟨x, y⟩ := p
    obtain ⟨m, x, ⟨s⟩, rfl⟩ := exists_simplexMap_eq X x
    obtain ⟨n, y, ⟨t⟩, rfl⟩ := exists_simplexMap_eq Y y
    change productProjection X Y (productInverse (realizationChart x s, realizationChart y t)) = _
    rw [productInverse_chart, productProjection_chart]
    rfl

private theorem realizationMap_const {X Y : SSet.{u}} (a : Y _⦋0⦌) (x : realization.obj X) :
    realization.map (SSet.const a) x = vertex a := by
  obtain ⟨n, y, ⟨t⟩, rfl⟩ := exists_simplexMap_eq X x
  change realization.map (SSet.const a) (realizationChart y t) = vertex a
  rw [realizationChart_naturality]
  change realizationChart (Y.map (n.const ⦋0⦌ 0).op a) t = _
  rw [realizationChart_map, realizationChart_zero]

private theorem intervalVertex_zero :
    vertex (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) = SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0) := by
  apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
  rw [← realizationChart_zero _ (default : Barycentric ⦋0⦌), standardSimplex_chart]
  change (default : Barycentric ⦋0⦌).map (fun _ ↦ (0 : Fin 2)) =
    SimplexCategory.toTopHomeo ⦋1⦌
      ((SimplexCategory.toTopHomeo ⦋1⦌).symm (TopCat.stdSimplexHomeomorphI.{u}.symm 0))
  rw [StdSimplex.map_const, Homeomorph.apply_symm_apply, TopCat.stdSimplexHomeomorphI_symm_zero]

private theorem intervalVertex_one :
    vertex (SSet.stdSimplex.obj₀Equiv.{u}.symm 1) = SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1) := by
  apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
  rw [← realizationChart_zero _ (default : Barycentric ⦋0⦌), standardSimplex_chart]
  change (default : Barycentric ⦋0⦌).map (fun _ ↦ (1 : Fin 2)) =
    SimplexCategory.toTopHomeo ⦋1⦌
      ((SimplexCategory.toTopHomeo ⦋1⦌).symm (TopCat.stdSimplexHomeomorphI.{u}.symm 1))
  rw [StdSimplex.map_const, Homeomorph.apply_symm_apply, TopCat.stdSimplexHomeomorphI_symm_one]

private theorem productInverse_endpoint {X : SSet.{u}} (j : Fin 2) (x : realization.obj X) :
    productInverse (x, vertex (SSet.stdSimplex.obj₀Equiv.{u}.symm j)) =
      realization.map (CartesianMonoidalCategory.lift (𝟙 X)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm j))) x := by
  let f : X ⟶ X ⊗ Δ[1] := CartesianMonoidalCategory.lift (𝟙 X)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm j))
  refine (congrArg productInverse ?_).trans
    (productInverse_projection X Δ[1] (realization.map f x))
  change (_, _) = (realization.map (fst X Δ[1]) (realization.map f x), _)
  apply Prod.ext
  · change x = realization.map (fst X Δ[1]) (realization.map f x)
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    have hf : f ≫ fst X Δ[1] = 𝟙 X := rfl
    rw [hf, CategoryTheory.Functor.map_id]
    rfl
  · change vertex (SSet.stdSimplex.obj₀Equiv.{u}.symm j) =
      realization.map (snd X Δ[1]) (realization.map f x)
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    have hf : f ≫ snd X Δ[1] = SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm j) := rfl
    rw [hf, realizationMap_const]

theorem simplicialCylinderHomotopy : TopologyRealizationSpec.simplicialCylinderHomotopy.{u} := by
  intro X Y f g h h₀ h₁
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  have hc : Continuous (productInverse (X := X) (Y := Δ[1])) :=
    ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Δ[1])
  let H : C(I × realization.obj X, realization.obj Y) :=
    ⟨fun p ↦ realization.map h
      (productInverse (p.2, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up p.1))),
      (realization.map h).hom.continuous.comp (hc.comp (continuous_snd.prodMk
        (SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
          (continuous_uliftUp.comp continuous_fst))))⟩
  refine ⟨⟨H, ?_, ?_⟩⟩
  · intro x
    change realization.map h (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0))) =
      realization.map f x
    rw [← intervalVertex_zero, productInverse_endpoint]
    change realization.map h (realization.map SSet.ι₀ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h₀]
  · intro x
    change realization.map h (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1))) =
      realization.map g x
    rw [← intervalVertex_one, productInverse_endpoint]
    change realization.map h (realization.map SSet.ι₁ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h₁]

theorem classifyingNatTrans : TopologyRealizationSpec.classifyingNatTrans.{u,v} :=
  classifyingNatTrans_of_simplicialCylinder simplicialCylinderHomotopy

theorem classifyingEquivalence : TopologyRealizationSpec.classifyingEquivalence.{u,v} :=
  classifyingEquivalence_of_natTrans classifyingNatTrans

private theorem classifyingMap_const {D : Type u} [Category.{v} D] (d : D) :
    classifyingMap ((Functor.const D).obj d) =
      ContinuousMap.const _ (classifyingVertex d) := by
  let b : (nerve D) _⦋0⦌ := nerveEquiv.symm d
  have he : nerveMap ((Functor.const D).obj d) = SSet.const b := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro i j f
    change 𝟙 d = 𝟙 d ≫ 𝟙 d ≫ 𝟙 d
    simp
  ext x
  change realization.map (nerveMap ((Functor.const D).obj d)) x = vertex b
  rw [he]
  exact realizationMap_const b x

theorem classifyingInitialContraction_of_natTrans
    (h : TopologyRealizationSpec.classifyingNatTrans.{u,v}) :
    TopologyRealizationSpec.classifyingInitialContraction.{u,v} := by
  intro D _ d hd
  let α : (Functor.const D).obj d ⟶ 𝟭 D :=
    { app := hd.to
      naturality := by
        intro a b f
        exact (Category.id_comp _).trans (hd.hom_ext _ _) }
  have H : (classifyingMap ((Functor.const D).obj d)).Homotopic (classifyingMap (𝟭 D)) := h α
  rw [classifyingMap_const, classifyingMap_id] at H
  exact H.symm

theorem classifyingTerminalContraction_of_natTrans
    (h : TopologyRealizationSpec.classifyingNatTrans.{u,v}) :
    TopologyRealizationSpec.classifyingTerminalContraction.{u,v} := by
  intro D _ d hd
  let α : 𝟭 D ⟶ (Functor.const D).obj d :=
    { app := hd.from
      naturality := by
        intro a b f
        exact (hd.hom_ext _ _).trans (Category.comp_id _).symm }
  have H : (classifyingMap (𝟭 D)).Homotopic (classifyingMap ((Functor.const D).obj d)) := h α
  rw [classifyingMap_const, classifyingMap_id] at H
  exact H

theorem classifyingInitialContraction :
    TopologyRealizationSpec.classifyingInitialContraction.{u,v} :=
  classifyingInitialContraction_of_natTrans classifyingNatTrans

theorem classifyingTerminalContraction :
    TopologyRealizationSpec.classifyingTerminalContraction.{u,v} :=
  classifyingTerminalContraction_of_natTrans classifyingNatTrans

end KTheoryFoundations.Topology
