import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CountableSegalDiagrams
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Countable

open CategoryTheory CategoryTheory.Limits Opposite Set Convexity
open scoped Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.CountableSegalDiagrams

open CountableSegalDiagramsSpec
open TopologyModelSpec (realization simplexMap IsWeakEquivalence)
open DerivedBarSegalComparisonSpec (simplicialPower powerProjection)
open private realizationMonoHomeomorph realizationMonoHomeomorph_apply
  weakEquivalence_of_homotopyInverse simplexMap_naturality_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

noncomputable section

private abbrev realized {X Y : SSet.{u}} (f : X ⟶ Y) := (realization.map f).hom

private lemma realized_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    realized (f ≫ g) = (realized g).comp (realized f) := by
  simp only [realized, Functor.map_comp]
  rfl

private theorem realizedEmbedding {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Topology.IsEmbedding (realized f) := by
  let e := realizationMonoHomeomorph f
  have he : (realized f : realization.obj X → realization.obj Y) = Subtype.val ∘ e :=
    funext (realizationMonoHomeomorph_apply f · |>.symm)
  rw [he]
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

private def liftAlong {T : Type v} [TopologicalSpace T] {X Y : SSet.{u}}
    (i : X ⟶ Y) [Mono i] (f : C(T, realization.obj Y))
    (hf : range f ⊆ range (realized i)) :
    {g : C(T, realization.obj X) // (realized i).comp g = f} := by
  let e := (realizedEmbedding i).toHomeomorph
  let g : C(T, realization.obj X) := ⟨fun t ↦ e.symm ⟨f t, hf (mem_range_self t)⟩,
    e.symm.continuous.comp (f.continuous.subtype_mk _)⟩
  refine ⟨g, ?_⟩
  ext t
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f t, hf (mem_range_self t)⟩)

private theorem range_le_of_factors {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : ∃ k : X ⟶ Y, k ≫ g = f) : range (realized f) ⊆ range (realized g) := by
  obtain ⟨k, rfl⟩ := h
  rw [realized_comp]
  rintro _ ⟨x, rfl⟩
  exact ⟨realized k x, rfl⟩

/-- One finite simplicial support of a compact map. -/
private def support {T : Type v} [TopologicalSpace T] [CompactSpace T]
    {X : SSet.{u}} (f : C(T, realization.obj X)) : X.Subcomplex :=
  (FilteredNerves.compactSimplicialSupport X f).choose

private instance finite_support {T : Type v} [TopologicalSpace T] [CompactSpace T]
    {X : SSet.{u}} (f : C(T, realization.obj X)) : SSet.Finite (support f : SSet) :=
  (FilteredNerves.compactSimplicialSupport X f).choose_spec.1

private theorem range_support {T : Type v} [TopologicalSpace T] [CompactSpace T]
    {X : SSet.{u}} (f : C(T, realization.obj X)) :
    range f ⊆ range (realized (support f).ι) := by
  obtain ⟨g, hg⟩ := (FilteredNerves.compactSimplicialSupport X f).choose_spec.2
  change (realized (support f).ι).comp g = f at hg
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, DFunLike.congr_fun hg x⟩

private instance simplexCompact (m : SimplexCategory) :
    CompactSpace (SimplexCategory.toTop.{u}.obj m) := by
  change CompactSpace (ULift.{u} (StdSimplex ℝ (Fin (m.len + 1))))
  infer_instance

/-- Test the homotopy on the prism over one simplex. -/
private def simplexPrism {X : SSet.{u}} {m : SimplexCategory} (s : X.obj (op m)) :
    C(I × SimplexCategory.toTop.{u}.obj m, I × realization.obj X) :=
  ⟨fun z ↦ (z.1, simplexMap s z.2), continuous_fst.prodMk
    ((simplexMap s).hom.continuous.comp continuous_snd)⟩

private def powerMap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    simplicialPower X n ⟶ simplicialPower Y n where
  app m := ↾fun s j ↦ f.app m (s j)
  naturality m k α := by
    apply ConcreteCategory.ext_apply
    intro x
    funext j
    exact ConcreteCategory.congr_hom (f.naturality α) (x j)

private instance {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (n : ℕ) : Mono (powerMap f n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y h
  funext j
  exact injective_of_mono (f.app m) (congrFun h j)

private theorem range_power_support {X : SSet.{u}} {n : ℕ}
    (A : X.Subcomplex) (B : (simplicialPower X n).Subcomplex)
    (hB : ∀ j, B.image (powerProjection X j) ≤ A) :
    range (realized B.ι) ⊆ range (realized (powerMap A.ι n)) := by
  let f : (B : SSet) ⟶ simplicialPower (A : SSet) n :=
    { app := fun m ↦ ↾fun x j ↦ ⟨x.val j, hB j m ⟨x.val, x.property, rfl⟩⟩
      naturality := by
        intro m k α
        apply ConcreteCategory.ext_apply
        intro x
        funext j
        rfl }
  exact range_le_of_factors ⟨f, rfl⟩

private theorem range_of_chart_tests {X Y A : SSet.{u}} {T : Type v}
    [TopologicalSpace T] (i : A ⟶ X) (f : C(T × realization.obj X, realization.obj Y))
    (R : Set (realization.obj Y))
    (h : ∀ (m : SimplexCategory) (s : A.obj (op m)) (t : T)
      (z : SimplexCategory.toTop.{u}.obj m), f (t, simplexMap (i.app _ s) z) ∈ R) :
    ∀ (t : T) (x : realization.obj A), f (t, realized i x) ∈ R := by
  intro t x
  obtain ⟨m, s, z, rfl⟩ := KTheoryFoundations.Topology.exists_simplexMap_eq A x
  rw [show realized i (simplexMap s z) = simplexMap (i.app _ s) z from
    simplexMap_naturality_apply i s z]
  exact h m s t z

private theorem restrictHomotopyInverse {X Y A B : SSet.{u}} (i : A ⟶ X) (j : B ⟶ Y)
    [Mono i] [Mono j] (f : C(realization.obj X, realization.obj Y))
    (g : C(realization.obj Y, realization.obj X))
    (f' : C(realization.obj A, realization.obj B))
    (hf' : ∀ x, realized j (f' x) = f (realized i x))
    (H : (g.comp f).Homotopy (ContinuousMap.id _))
    (K : (f.comp g).Homotopy (ContinuousMap.id _))
    (hg : ∀ y, g (realized j y) ∈ range (realized i))
    (hH : ∀ t x, H (t, realized i x) ∈ range (realized i))
    (hK : ∀ t y, K (t, realized j y) ∈ range (realized j)) :
    IsWeakEquivalence f' := by
  let g' := liftAlong i (g.comp (realized j)) (by rintro _ ⟨y, rfl⟩; exact hg y)
  have hg' (y : realization.obj B) : realized i (g'.val y) = g (realized j y) :=
    DFunLike.congr_fun g'.property y
  let H' := liftAlong i
    (H.toContinuousMap.comp (ContinuousMap.id I |>.prodMap (realized i)))
    (by rintro _ ⟨⟨t, x⟩, rfl⟩; exact hH t x)
  let K' := liftAlong j
    (K.toContinuousMap.comp (ContinuousMap.id I |>.prodMap (realized j)))
    (by rintro _ ⟨⟨t, y⟩, rfl⟩; exact hK t y)
  have eH (z : I × realization.obj A) :
      realized i (H'.val z) = H (z.1, realized i z.2) :=
    DFunLike.congr_fun H'.property z
  have eK (z : I × realization.obj B) :
      realized j (K'.val z) = K (z.1, realized j z.2) :=
    DFunLike.congr_fun K'.property z
  refine weakEquivalence_of_homotopyInverse f' ⟨g'.val, ⟨⟨H'.val, ?_, ?_⟩⟩,
    ⟨⟨K'.val, ?_, ?_⟩⟩⟩
  · intro x
    apply (realizedEmbedding i).injective
    change realized i (H'.val (0, x)) = realized i (g'.val (f' x))
    rw [eH, H.apply_zero, hg', hf']
    rfl
  · intro x
    apply (realizedEmbedding i).injective
    change realized i (H'.val (1, x)) = realized i x
    rw [eH, H.apply_one]
    rfl
  · intro y
    apply (realizedEmbedding j).injective
    change realized j (K'.val (0, y)) = realized j (f' (g'.val y))
    rw [eK, K.apply_zero, hf', hg']
    rfl
  · intro y
    apply (realizedEmbedding j).injective
    change realized j (K'.val (1, y)) = realized j y
    rw [eK, K.apply_one]
    rfl

variable {J : Type} [SmallCategory J] {F : J ⥤ SSet.{u}}

private abbrev Seed (F : J ⥤ SSet.{u}) := ∀ i, (F.obj i).Subcomplex

private def DegreewiseCountable (S : Seed F) : Prop :=
  ∀ i m, Set.Countable ((S i).obj m)

private theorem countable_iSup_subcomplex {X : SSet.{u}} {ι : Sort v} [Countable ι]
    (B : ι → X.Subcomplex) (h : ∀ i m, Set.Countable ((B i).obj m))
    (m : SimplexCategoryᵒᵖ) : Set.Countable ((⨆ i, B i).obj m) := by
  rw [Subfunctor.iSup_obj]
  exact Set.countable_iUnion (fun i ↦ h i m)

private theorem countable_sup_subcomplex {X : SSet.{u}} (A B : X.Subcomplex)
    (m : SimplexCategoryᵒᵖ) (hA : Set.Countable (A.obj m)) (hB : Set.Countable (B.obj m)) :
    Set.Countable ((A ⊔ B).obj m) := by
  exact hA.union hB

private theorem countable_finite_subcomplex {X : SSet.{u}} (A : X.Subcomplex)
    [SSet.Finite (A : SSet)] (m : SimplexCategoryᵒᵖ) : Set.Countable (A.obj m) := by
  change Countable ((A : SSet).obj m)
  infer_instance

/-- Put one subcomplex into a seed family at its specified object. -/
private def atObject (i : J) (A : (F.obj i).Subcomplex) : Seed F :=
  fun j ↦ ⨆ h : i = j, h ▸ A

private theorem le_atObject (i : J) (A : (F.obj i).Subcomplex) :
    A ≤ atObject i A i :=
  le_iSup (fun h : i = i ↦ h ▸ A) rfl

private theorem countable_atObject (i : J) (A : (F.obj i).Subcomplex)
    [SSet.Finite (A : SSet)] : DegreewiseCountable (atObject i A) := by
  intro j m
  change Set.Countable ((⨆ h : i = j, h ▸ A).obj m)
  apply countable_iSup_subcomplex
  intro h k
  subst j
  exact countable_finite_subcomplex A k

private theorem countable_image_subcomplex {X Y : SSet.{u}} (A : X.Subcomplex)
    (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (h : Set.Countable (A.obj m)) :
    Set.Countable ((A.image f).obj m) :=
  h.image (f.app m)

/-- Close a family of subcomplexes under all arrows of the indexing category. -/
private def generated (S : Seed F) : Subdiagram F where
  obj j := ⨆ q : Σ i : J, (i ⟶ j), (S q.1).image (F.map q.2)
  map_mem {i j} f m {x} hx := by
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx ⊢
    obtain ⟨⟨k, g⟩, y, hy, rfl⟩ := hx
    refine ⟨⟨k, g ≫ f⟩, y, hy, ?_⟩
    rw [Functor.map_comp]
    rfl

private theorem le_generated (S : Seed F) (i : J) : S i ≤ (generated S).obj i := by
  have h := le_iSup (fun q : Σ j : J, (j ⟶ i) ↦ (S q.1).image (F.map q.2)) ⟨i, 𝟙 i⟩
  change (S i).image (F.map (𝟙 i)) ≤ (generated S).obj i at h
  rwa [F.map_id i, SSet.Subcomplex.image_id] at h

private theorem countable_generated [Countable J] [∀ i j : J, Countable (i ⟶ j)]
    {S : Seed F} (h : DegreewiseCountable S) : DegreewiseCountable (generated S).obj := by
  intro i m
  exact countable_iSup_subcomplex _ (fun q k ↦
    countable_image_subcomplex _ _ k (h q.1 k)) m

private def unionSubdiagram {ι : Type v} (A : ι → Subdiagram F) : Subdiagram F where
  obj i := ⨆ k, (A k).obj i
  map_mem {i j} f m {x} hx := by
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, (A k).map_mem f m hk⟩

private theorem le_unionSubdiagram {ι : Type v} (A : ι → Subdiagram F) (k : ι) :
    A k ≤ unionSubdiagram A :=
  Subdiagram.le_iff.mpr (fun i ↦ le_iSup (fun k ↦ (A k).obj i) k)

private theorem countable_unionSubdiagram {ι : Type v} [Countable ι]
    (A : ι → Subdiagram F) (h : ∀ k, DegreewiseCountable (A k).obj) :
    DegreewiseCountable (unionSubdiagram A).obj :=
  fun i m ↦ countable_iSup_subcomplex _ (fun k ↦ h k i) m

private instance : Countable SimplexCategory :=
  Function.Injective.countable (f := SimplexCategory.len) (by
    intro m n h
    cases m
    cases n
    cases h
    rfl)

private def ofSimplex {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (s : X.obj m) : X.Subcomplex :=
  Subfunctor.ofSection s

private instance {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (s : X.obj m) :
    SSet.Finite (ofSimplex s : SSet) := by
  obtain ⟨⟨n⟩⟩ := m
  change SSet.Finite (Subfunctor.ofSection s)
  rw [Subfunctor.ofSection_eq_range']
  exact SSet.finite_range (SSet.yonedaEquiv.symm s)

private theorem simplex_mem_ofSimplex {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (s : X.obj m) :
    s ∈ (ofSimplex s).obj m := by
  obtain ⟨⟨n⟩⟩ := m
  exact SSet.Subcomplex.mem_ofSimplex_obj s

variable (a : ℕ → J) (b : J)

private abbrev Power (n : ℕ) := simplicialPower (F.obj b) n

private structure ChartInverse (p : ∀ n, Fin n → (a n ⟶ b)) (n : ℕ) where
  inv : C(realization.obj (Power (F := F) b n), realization.obj (F.obj (a n)))
  source : (inv.comp (realized (productChart F (p n)))).Homotopy (ContinuousMap.id _)
  target : ((realized (productChart F (p n))).comp inv).Homotopy (ContinuousMap.id _)

variable {a b} {p : ∀ n, Fin n → (a n ⟶ b)}
variable (d : ∀ n, ChartInverse (F := F) a b p n)

private def inverseSupport (n : ℕ) {m : SimplexCategory}
    (s : (Power (F := F) b n).obj (op m)) : (F.obj (a n)).Subcomplex :=
  support ((d n).inv.comp (simplexMap s).hom)

private def sourceSupport (n : ℕ) {m : SimplexCategory} (s : (F.obj (a n)).obj (op m)) :
    (F.obj (a n)).Subcomplex :=
  support ((d n).source.toContinuousMap.comp (simplexPrism s))

private def targetSupport (n : ℕ) {m : SimplexCategory}
    (s : (Power (F := F) b n).obj (op m)) : (Power (F := F) b n).Subcomplex :=
  support ((d n).target.toContinuousMap.comp (simplexPrism s))

private def Closed (A : Subdiagram F) : Prop :=
  (∀ n m (s : ((A.obj (a n) : SSet).obj (op m))),
      sourceSupport d n s.val ≤ A.obj (a n)) ∧
  (∀ n m (s : (simplicialPower (A.obj b : SSet) n).obj (op m)),
      inverseSupport d n (fun j ↦ (s j).val) ≤ A.obj (a n)) ∧
  (∀ n m (s : (simplicialPower (A.obj b : SSet) n).obj (op m)) (j : Fin n),
      (targetSupport d n (fun l ↦ (s l).val)).image (powerProjection _ j) ≤ A.obj b)

private theorem weak_of_closed {A : Subdiagram F} (h : Closed d A) (n : ℕ) :
    IsWeakEquivalence (realized (productChart A.toFunctor (p n))) := by
  let i := (A.obj (a n)).ι
  let j := powerMap (A.obj b).ι n
  have hc : productChart A.toFunctor (p n) ≫ j = i ≫ productChart F (p n) := by
    ext m : 1
    rfl
  have hchart (x : realization.obj (A.toFunctor.obj (a n))) :
      realized j (realized (productChart A.toFunctor (p n)) x) =
        realized (productChart F (p n)) (realized i x) := by
    have hmap := (realized_comp (productChart A.toFunctor (p n)) j).symm.trans
      ((congrArg realized hc).trans (realized_comp i (productChart F (p n))))
    exact DFunLike.congr_fun hmap x
  refine restrictHomotopyInverse i j _ (d n).inv _ hchart (d n).source (d n).target ?_ ?_ ?_
  · intro y
    obtain ⟨m, s, z, rfl⟩ := KTheoryFoundations.Topology.exists_simplexMap_eq _ y
    rw [show realized j (simplexMap s z) = simplexMap (j.app _ s) z from
      simplexMap_naturality_apply j s z]
    have hs := range_support ((d n).inv.comp (simplexMap (j.app _ s)).hom)
      (mem_range_self z)
    exact range_le_of_factors ⟨SSet.Subcomplex.homOfLE (h.2.1 n m s), rfl⟩ hs
  · apply range_of_chart_tests i (d n).source.toContinuousMap
    intro m s t z
    have hs := range_support ((d n).source.toContinuousMap.comp
      (simplexPrism (i.app _ s))) (mem_range_self (t, z))
    exact range_le_of_factors ⟨SSet.Subcomplex.homOfLE (h.1 n m s), rfl⟩ hs
  · apply range_of_chart_tests j (d n).target.toContinuousMap
    intro m s t z
    have hs := range_support ((d n).target.toContinuousMap.comp
      (simplexPrism (j.app _ s))) (mem_range_self (t, z))
    exact range_power_support (A.obj b) _ (h.2.2 n m s) hs

private abbrev SourceSimplex (A : Subdiagram F) :=
  Σ n : ℕ, Σ m : SimplexCategory, ((A.obj (a n) : SSet).obj (op m))

private abbrev TargetSimplex (A : Subdiagram F) :=
  Σ n : ℕ, Σ m : SimplexCategory, (simplicialPower (A.obj b : SSet) n).obj (op m)

private def sourceAddition (A : Subdiagram F) (q : SourceSimplex (a := a) A) : Seed F :=
  atObject (a q.1) (sourceSupport d q.1 q.2.2.val)

private def inverseAddition (A : Subdiagram F) (q : TargetSimplex (b := b) A) : Seed F :=
  atObject (a q.1) (inverseSupport d q.1 (fun j ↦ (q.2.2 j).val))

private def targetAddition (A : Subdiagram F)
    (q : Σ q : TargetSimplex (b := b) A, Fin q.1) : Seed F :=
  atObject b ((targetSupport d q.1.1 (fun j ↦ (q.1.2.2 j).val)).image (powerProjection _ q.2))

private def enlargedSeed (A : Subdiagram F) : Seed F :=
  fun i ↦ A.obj i ⊔
    ((⨆ q, sourceAddition d A q i) ⊔
      ((⨆ q, inverseAddition d A q i) ⊔ (⨆ q, targetAddition d A q i)))

private def enlarge (A : Subdiagram F) : Subdiagram F :=
  generated (enlargedSeed d A)

private theorem le_enlarge (A : Subdiagram F) : A ≤ enlarge d A :=
  Subdiagram.le_iff.mpr fun i ↦ le_sup_left.trans (le_generated (enlargedSeed d A) i)

private theorem sourceSupport_le_enlarge (A : Subdiagram F) (q : SourceSimplex (a := a) A) :
    sourceSupport d q.1 q.2.2.val ≤ (enlarge d A).obj (a q.1) := by
  apply (le_atObject _ _).trans
  exact (le_iSup (fun q' ↦ sourceAddition d A q' (a q.1)) q).trans
    (le_sup_left.trans (le_sup_right.trans (le_generated (enlargedSeed d A) _)))

private theorem inverseSupport_le_enlarge (A : Subdiagram F) (q : TargetSimplex (b := b) A) :
    inverseSupport d q.1 (fun j ↦ (q.2.2 j).val) ≤ (enlarge d A).obj (a q.1) := by
  apply (le_atObject _ _).trans
  exact (le_iSup (fun q' ↦ inverseAddition d A q' (a q.1)) q).trans
    (le_sup_left.trans (le_sup_right.trans (le_sup_right.trans (le_generated (enlargedSeed d A) _))))

private theorem targetSupport_le_enlarge (A : Subdiagram F)
    (q : TargetSimplex (b := b) A) (j : Fin q.1) :
    (targetSupport d q.1 (fun l ↦ (q.2.2 l).val)).image (powerProjection _ j) ≤
      (enlarge d A).obj b := by
  apply (le_atObject _ _).trans
  exact (le_iSup (fun q' ↦ targetAddition d A q' b) ⟨q, j⟩).trans
    (le_sup_right.trans (le_sup_right.trans (le_sup_right.trans (le_generated (enlargedSeed d A) _))))

variable [Countable J] [∀ i j : J, Countable (i ⟶ j)] in
private theorem countable_enlarge (A : Subdiagram F) (hA : DegreewiseCountable A.obj) :
    DegreewiseCountable (enlarge d A).obj := by
  let (i : J) (m : SimplexCategoryᵒᵖ) : Countable ((A.obj i : SSet).obj m) := hA i m
  let (n : ℕ) (m : SimplexCategoryᵒᵖ) :
      Countable ((simplicialPower (A.obj b : SSet) n).obj m) := by
    change Countable (Fin n → (A.obj b : SSet).obj m)
    infer_instance
  apply countable_generated
  intro i m
  apply countable_sup_subcomplex _ _ m (hA i m)
  apply countable_sup_subcomplex
  · refine countable_iSup_subcomplex _ (fun q k ↦ ?_) m
    dsimp only [sourceAddition, sourceSupport]
    exact countable_atObject _ _ i k
  · apply countable_sup_subcomplex
    · refine countable_iSup_subcomplex _ (fun q k ↦ ?_) m
      dsimp only [inverseAddition, inverseSupport]
      exact countable_atObject _ _ i k
    · refine countable_iSup_subcomplex _ (fun q k ↦ ?_) m
      let B := targetSupport d q.1.1 (fun j ↦ (q.1.2.2 j).val)
      let : SSet.Finite (B : SSet) := by
        dsimp only [B, targetSupport]
        infer_instance
      let : SSet.Finite (B.image (powerProjection _ q.2) : SSet) := by
        rw [SSet.Subcomplex.image_eq_range]
        infer_instance
      exact countable_atObject b (B.image (powerProjection _ q.2)) i k

private def stage (S : Seed F) : ℕ → Subdiagram F :=
  Nat.rec (generated S) (fun _ A ↦ enlarge d A)

private theorem stage_mono (S : Seed F) : Monotone (stage d S) :=
  monotone_nat_of_le_succ fun k ↦ le_enlarge d (stage d S k)

/-- Countable union of the successive closures under the chart tests. -/
private def saturated (S : Seed F) : Subdiagram F := unionSubdiagram (stage d S)

private theorem le_saturated (S : Seed F) (i : J) : S i ≤ (saturated d S).obj i :=
  (le_generated S i).trans (Subdiagram.le_iff.mp (le_unionSubdiagram (stage d S) 0) i)

variable [Countable J] [∀ i j : J, Countable (i ⟶ j)] in
private theorem countable_saturated {S : Seed F} (h : DegreewiseCountable S) :
    DegreewiseCountable (saturated d S).obj := by
  apply countable_unionSubdiagram
  intro k
  induction k with
  | zero => exact countable_generated h
  | succ k ih => exact countable_enlarge d _ ih

private theorem simplex_mem_saturated_iff (S : Seed F) (i : J) (m : SimplexCategoryᵒᵖ)
    (x : (F.obj i).obj m) :
    x ∈ ((saturated d S).obj i).obj m ↔ ∃ k, x ∈ ((stage d S k).obj i).obj m := by
  simp only [saturated, unionSubdiagram, Subfunctor.iSup_obj, Set.mem_iUnion]

private theorem tuple_mem_stage (S : Seed F) (i : J) {n : ℕ} {m : SimplexCategory}
    (s : Fin n → ((saturated d S).obj i : SSet).obj (op m)) :
    ∃ k, ∀ j, (s j).val ∈ ((stage d S k).obj i).obj (op m) := by
  have h (j : Fin n) := (simplex_mem_saturated_iff d S i (op m) (s j).val).mp (s j).property
  choose k hk using h
  obtain ⟨K, hK⟩ := Finite.exists_le k
  exact ⟨K, fun j ↦ Subdiagram.le_iff.mp (stage_mono d S (hK j)) i _ (hk j)⟩

private theorem closed_saturated (S : Seed F) : Closed d (saturated d S) := by
  constructor
  · intro n m s
    obtain ⟨k, hk⟩ := (simplex_mem_saturated_iff d S (a n) (op m) s.val).mp s.property
    exact (sourceSupport_le_enlarge d (stage d S k) ⟨n, m, ⟨s.val, hk⟩⟩).trans
      (Subdiagram.le_iff.mp (le_unionSubdiagram (stage d S) (k + 1)) (a n))
  · constructor
    · intro n m s
      obtain ⟨k, hk⟩ := tuple_mem_stage d S b s
      exact (inverseSupport_le_enlarge d (stage d S k) ⟨n, m, fun j ↦ ⟨(s j).val, hk j⟩⟩).trans
        (Subdiagram.le_iff.mp (le_unionSubdiagram (stage d S) (k + 1)) (a n))
    · intro n m s j
      obtain ⟨k, hk⟩ := tuple_mem_stage d S b s
      exact (targetSupport_le_enlarge d (stage d S k) ⟨n, m, fun l ↦ ⟨(s l).val, hk l⟩⟩ j).trans
        (Subdiagram.le_iff.mp (le_unionSubdiagram (stage d S) (k + 1)) b)

private def cocone_isColimit (P : Set (Subdiagram F)) [IsFiltered P]
    (h : ∀ (i : J) (m : SimplexCategoryᵒᵖ) (x : (F.obj i).obj m),
      ∃ A : P, x ∈ (A.val.obj i).obj m) :
    IsColimit (Subdiagram.cocone P) := by
  apply evaluationJointlyReflectsColimits
  intro i
  apply evaluationJointlyReflectsColimits
  intro m
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨A, hx⟩ := h i m x
    exact ⟨A, ⟨x, hx⟩, rfl⟩
  · intro A x y hxy
    have e : x = y := Subtype.ext hxy
    exact ⟨A, 𝟙 A, congrArg _ e⟩

/-- A coherently indexed diagram of simplicial sets with weakly equivalent
product charts is the filtered union of its countable subdiagrams with the
same chart property, all containing the specified vertex. -/
theorem countableSegalDiagrams :
    CountableSegalDiagramsSpec.countableSegalDiagrams.{u} := by
  classical
  intro J _ _ _ F a b p v hw
  have hinv (n : ℕ) : Nonempty (ChartInverse (F := F) a b p n) := by
    obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := KTheoryFoundations.Topology.realizationWhitehead _ (hw n)
    exact ⟨⟨g, H, K⟩⟩
  let d (n : ℕ) := (hinv n).some
  let P : Set (Subdiagram F) := fun A ↦
    DegreewiseCountable A.obj ∧ Closed d A ∧ v ∈ (A.obj (a 0)).obj _
  let V := atObject (a 0) (ofSimplex v)
  have hv : v ∈ (V (a 0)).obj _ :=
    le_atObject _ _ _ (simplex_mem_ofSimplex v)
  have hV : DegreewiseCountable V := countable_atObject _ _
  have extend (S : Seed F) (hS : DegreewiseCountable S) :
      ∃ A : P, ∀ i, S i ≤ A.val.obj i := by
    let T : Seed F := fun i ↦ S i ⊔ V i
    have hT : DegreewiseCountable T :=
      fun i m ↦ countable_sup_subcomplex _ _ m (hS i m) (hV i m)
    refine ⟨⟨saturated d T, countable_saturated d hT, closed_saturated d T, ?_⟩,
      fun i ↦ le_sup_left.trans (le_saturated d T i)⟩
    have hle : V (a 0) ≤ T (a 0) := le_sup_right
    exact le_saturated d T (a 0) _ (hle _ hv)
  let : Nonempty P := ⟨(extend V hV).choose⟩
  let : IsDirectedOrder P := ⟨fun A B ↦ by
    obtain ⟨C, hC⟩ := extend (fun i ↦ A.val.obj i ⊔ B.val.obj i)
      (fun i m ↦ countable_sup_subcomplex _ _ m (A.property.1 i m) (B.property.1 i m))
    exact ⟨C, Subdiagram.le_iff.mpr (fun i ↦ le_sup_left.trans (hC i)),
      Subdiagram.le_iff.mpr (fun i ↦ le_sup_right.trans (hC i))⟩⟩
  let : IsFiltered P := inferInstance
  refine ⟨P, inferInstance, ⟨cocone_isColimit P ?_⟩, fun A ↦ ?_⟩
  · intro i m x
    obtain ⟨A, hA⟩ := extend (atObject i (ofSimplex x)) (countable_atObject _ _)
    exact ⟨A, hA i m (le_atObject _ _ m (simplex_mem_ofSimplex x))⟩
  · exact ⟨A.property.1, weak_of_closed d A.property.2.1, A.property.2.2⟩

end

end KTheoryFoundations.CountableSegalDiagrams
