import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.DerivedBarSegalComparison
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-! The geometric realization of a simplicial space and the reduced bar models. -/

noncomputable section

open CategoryTheory Limits Opposite Convexity
open scoped Simplicial Topology Classical

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.ReducedBarSpec

abbrev SimplicialSpace := SimplexCategoryᵒᵖ ⥤ TopCat.{u}

abbrev simplex := SimplexCategory.toTop.{u}

abbrev kProd := TopologyModelSpec.compactlyGeneratedProduct.{u}

/-- Compact Hausdorff test maps lift to the kification with the same underlying function. -/
theorem continuous_test {B : TopCat.{u}} {S : CompHaus.{u}} (f : C(S, B)) :
    Continuous[S.toTop.str, (TopologyModelSpec.kification B).str] f := by
  let ev : (Σ i : (T : CompHaus.{u}) × C(T, B), i.1) → B :=
    fun ⟨⟨_, q⟩, t⟩ ↦ q t
  change Continuous[_, TopologicalSpace.coinduced ev inferInstance]
    (ev ∘ Sigma.mk ⟨S, f⟩)
  have h : Continuous[_, TopologicalSpace.coinduced ev inferInstance] ev :=
    continuous_coinduced_rng
  exact @Continuous.comp _ _ _ S.toTop.str _ (TopologicalSpace.coinduced ev inferInstance) _ _
    h continuous_sigmaMk

/-- Maps on compactly generated products, with their usual coordinate formula. -/
def kProdMap {A B C D : TopCat.{u}} (f : A ⟶ B) (g : C ⟶ D) :
    kProd A C ⟶ kProd B D :=
  @TopCat.ofHom _ _ (kProd A C).str (kProd B D).str ⟨Prod.map f g, by
    apply @continuous_from_compactlyGenerated.{u} (A × C) (B × D) inferInstance (kProd B D).str
    intro S p
    exact continuous_test (B := TopCat.of (B × D))
      ⟨Prod.map f g ∘ p, (f.hom.continuous.prodMap g.hom.continuous).comp p.continuous⟩⟩

@[simp] theorem kProdMap_apply {A B C D : TopCat.{u}} (f : A ⟶ B) (g : C ⟶ D)
    (p : kProd A C) : kProdMap f g p = (f p.1, g p.2) := rfl

/-- The integrand for realization, with a separate variable for the simplex. -/
def realizationDiagram (X : SimplicialSpace.{u}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} where
  obj n :=
    { obj := fun m ↦ kProd (X.obj n) (simplex.obj m)
      map := fun f ↦ kProdMap (𝟙 _) (simplex.map f)
      map_id := by intro n; ext p; change kProdMap (𝟙 _) (simplex.map (𝟙 n)) p = p; rw [simplex.map_id]; rfl
      map_comp := by intro _ _ _ f g; ext p; simp only [Functor.map_comp]; rfl }
  map f :=
    { app := fun _ ↦ kProdMap (X.map f) (𝟙 _)
      naturality := by intro; intros; ext p; rfl }
  map_id := by intro n; ext m p; change kProdMap (X.map (𝟙 n)) (𝟙 _) p = p; rw [X.map_id]; rfl
  map_comp := by intro _ _ _ f g; ext m p; change kProdMap (X.map (f ≫ g)) (𝟙 _) p = _; rw [Functor.map_comp]; rfl

abbrev realize (X : SimplicialSpace.{u}) : TopCat.{u} := coend (realizationDiagram X)

abbrev characteristic (X : SimplicialSpace.{u}) (n : SimplexCategory) :=
  coend.ι (realizationDiagram X) n

def realizationDiagramMap {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) :
    realizationDiagram X ⟶ realizationDiagram Y :=
    { app := fun n ↦
        { app := fun _ ↦ kProdMap (f.app n) (𝟙 _)
          naturality := by intro; intros; ext p; rfl }
      naturality := by
        intro n m α
        ext i p
        exact Prod.ext (congrArg (fun h : X.obj n ⟶ Y.obj m ↦ h p.1) (f.naturality α)) rfl }

def realizeMap {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) :
    realize X ⟶ realize Y :=
  coend.map (realizationDiagramMap f)

/-- A reduced simplicial space has a specified unique zero simplex. -/
structure ReducedSpace where
  space : SimplicialSpace.{u}
  zero : space.obj (op ⦋0⦌)
  eq_zero : ∀ x : space.obj (op ⦋0⦌), x = zero

def basepoint (X : ReducedSpace.{u}) : realize X.space :=
  characteristic X.space ⦋0⦌ (X.zero, ULift.up (StdSimplex.single 0))

abbrev groupCompletion (X : ReducedSpace.{u}) :=
  TopologyModelSpec.Loops (basepoint X)

/-- The horizontal edge labelled by an element of the degree-one space. -/
def edge (X : ReducedSpace.{u}) (x : X.space.obj (op ⦋1⦌)) (t : unitInterval) :
    realize X.space :=
  characteristic X.space ⦋1⦌ (x, ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up t)))

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

theorem characteristic_relation (X : SimplicialSpace.{u}) {m n : SimplexCategory} (α : m ⟶ n)
    (x : X.obj (op n)) (t : simplex.obj m) :
    characteristic X m (X.map α.op x, t) =
      characteristic X n (x, simplex.map α t) := by
  exact congrArg (fun f : kProd (X.obj (op n)) (simplex.obj m) ⟶ realize X ↦ f (x, t))
    (coend.condition (realizationDiagram X) α)

theorem realizeMap_characteristic {X Y : SimplicialSpace.{u}} (f : X ⟶ Y)
    (n : SimplexCategory) (x : X.obj (op n)) (t : simplex.obj n) :
    realizeMap f (characteristic X n (x, t)) =
      characteristic Y n (f.app (op n) x, t) := by
  exact congrArg (fun h : kProd (X.obj (op n)) (simplex.obj n) ⟶ realize Y ↦ h (x, t))
    (coend.ι_map (realizationDiagramMap f) n)

theorem edge_endpoints (X : ReducedSpace.{u}) (x : X.space.obj (op ⦋1⦌)) :
    edge X x 0 = basepoint X ∧ edge X x 1 = basepoint X := by
  constructor
  · have h := characteristic_relation X.space (SimplexCategory.δ (1 : Fin 2)) x
      (ULift.up (StdSimplex.single 0))
    have h₀ : simplex.map (SimplexCategory.δ (1 : Fin 2))
        (ULift.up (StdSimplex.single 0)) = ULift.up (StdSimplex.single 0) := by
      change ULift.up (StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) (StdSimplex.single 0)) = _
      rw [StdSimplex.map_single]
      rfl
    rw [h₀, X.eq_zero (X.space.map (SimplexCategory.δ (1 : Fin 2)).op x)] at h
    change characteristic X.space ⦋1⦌
      (x, ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (0 : TopCat.I))) = basepoint X
    rw [TopCat.stdSimplexHomeomorphI_symm_zero]
    exact h.symm
  · have h := characteristic_relation X.space (SimplexCategory.δ (0 : Fin 2)) x
      (ULift.up (StdSimplex.single 0))
    have h₁ : simplex.map (SimplexCategory.δ (0 : Fin 2))
        (ULift.up (StdSimplex.single 0)) = ULift.up (StdSimplex.single 1) := by
      change ULift.up (StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (StdSimplex.single 0)) = _
      rw [StdSimplex.map_single]
      rfl
    rw [h₁, X.eq_zero (X.space.map (SimplexCategory.δ (0 : Fin 2)).op x)] at h
    change characteristic X.space ⦋1⦌
      (x, ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (1 : TopCat.I))) = basepoint X
    rw [TopCat.stdSimplexHomeomorphI_symm_one]
    exact h.symm

/-- The unit of the monoidal space, obtained by degenerating its zero simplex. -/
def monoidalUnit (X : ReducedSpace.{u}) : X.space.obj (op ⦋1⦌) :=
  X.space.map (SimplexCategory.σ (0 : Fin 1)).op X.zero

/-- The adjoint of the characteristic map of horizontal one-simplices, with the
compact-open topology on endpoint-fixed paths. -/
def completionUnit (X : ReducedSpace.{u})
    [CompactlyGeneratedSpace (X.space.obj (op ⦋1⦌))] :
    C(X.space.obj (op ⦋1⦌), groupCompletion X) where
  toFun x :=
    { toFun := edge X x
      continuous_toFun := by
        apply (characteristic X.space ⦋1⦌).hom.continuous.comp
        change Continuous[_, (kProd (X.space.obj (op ⦋1⦌)) (simplex.obj ⦋1⦌)).str] _
        let S : CompHaus.{u} := CompHaus.of (ULift.{u} unitInterval)
        let g : C(S, X.space.obj (op ⦋1⦌) × simplex.obj ⦋1⦌) :=
          ⟨fun t ↦ (x, ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm t)),
            continuous_const.prodMk
              (continuous_uliftUp.comp TopCat.stdSimplexHomeomorphI.{u}.symm.continuous)⟩
        exact (continuous_test
          (B := TopCat.of (X.space.obj (op ⦋1⦌) × simplex.obj ⦋1⦌)) g).comp
          continuous_uliftUp
      source' := (edge_endpoints X x).1
      target' := (edge_endpoints X x).2 }
  continuous_toFun := by
    rw [continuous_induced_rng]
    apply continuous_from_uCompactlyGeneratedSpace
    intro S g
    apply ContinuousMap.continuous_of_continuous_uncurry _
    change Continuous (fun p : S × unitInterval ↦ edge X (g p.1) p.2)
    let P : CompHaus.{u} := CompHaus.of (S × unitInterval)
    let h : C(P, X.space.obj (op ⦋1⦌) × simplex.obj ⦋1⦌) :=
      ⟨fun p ↦ (g p.1, ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up p.2))),
        (g.continuous.comp continuous_fst).prodMk
          (continuous_uliftUp.comp
            (TopCat.stdSimplexHomeomorphI.{u}.symm.continuous.comp
              (continuous_uliftUp.comp continuous_snd)))⟩
    exact (characteristic X.space ⦋1⦌).hom.continuous.comp
      (continuous_test (B := TopCat.of (X.space.obj (op ⦋1⦌) × simplex.obj ⦋1⦌)) h)

def basedRealizeMap {X Y : ReducedSpace.{u}} (f : X.space ⟶ Y.space) :
    TopologyModelSpec.BasedMap (basepoint X) (basepoint Y) where
  map := (realizeMap f).hom
  point := by
    change realizeMap f (basepoint X) = basepoint Y
    exact (realizeMap_characteristic f ⦋0⦌ X.zero _).trans
      (congrArg (fun x ↦ characteristic Y.space ⦋0⦌ (x, ULift.up (StdSimplex.single 0)))
        (Y.eq_zero _))

def completionMap {X Y : ReducedSpace.{u}} (f : X.space ⟶ Y.space) :
    TopologyModelSpec.BasedMap
      (TopologyModelSpec.loopBasepoint (basepoint X))
      (TopologyModelSpec.loopBasepoint (basepoint Y)) :=
  TopologyModelSpec.loopMap (basedRealizeMap f)

def unitNaturality : Prop :=
  ∀ {X Y : ReducedSpace.{u}} [CompactlyGeneratedSpace (X.space.obj (op ⦋1⦌))]
    [CompactlyGeneratedSpace (Y.space.obj (op ⦋1⦌))]
    (f : X.space ⟶ Y.space) (x : X.space.obj (op ⦋1⦌)),
    (completionMap f).map (completionUnit X x) = completionUnit Y (f.app _ x)

def unitPreservesBasepoint : Prop :=
  ∀ (X : ReducedSpace.{u}) [CompactlyGeneratedSpace (X.space.obj (op ⦋1⦌))],
    completionUnit X (monoidalUnit X) = TopologyModelSpec.loopBasepoint (basepoint X)

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

/-- A strict monoid in compactly generated spaces. Multiplication is continuous
for the compactly generated product. -/
structure TopologicalMonoid where
  space : TopCat.{u}
  monoid : Monoid space
  compactlyGenerated : CompactlyGeneratedSpace space
  continuous_mul : Continuous[(kProd space space).str, space.str] (fun p ↦ p.1 * p.2)

attribute [local instance] TopologicalMonoid.monoid

/-- A pair of modules for the two-sided bar, with the right module first. -/
structure BarModules (M : TopologicalMonoid.{u}) where
  right : TopCat.{u}
  left : TopCat.{u}
  rightAction : MulAction M.spaceᵐᵒᵖ right
  leftAction : MulAction M.space left
  continuous_right : Continuous[(kProd right M.space).str, right.str]
    (fun p ↦ @SMul.smul _ _ rightAction.toSMul (MulOpposite.op p.2) p.1)
  continuous_left : Continuous[(kProd M.space left).str, left.str]
    (fun p ↦ @SMul.smul _ _ leftAction.toSMul p.1 p.2)

attribute [local instance] BarModules.rightAction BarModules.leftAction

/-- The ordered product of the entries indexed from a given start and length. -/
def block {M : Type u} [Monoid M] (f : ℕ → M) (a n : ℕ) : M :=
  ((List.range' a n).map f).prod

@[simp] theorem block_zero {M : Type u} [Monoid M] (f : ℕ → M) (a : ℕ) :
    block f a 0 = 1 := rfl

@[simp] theorem block_one {M : Type u} [Monoid M] (f : ℕ → M) (a : ℕ) :
    block f a 1 = f a := by simp [block, List.range'_succ]

theorem block_add {M : Type u} [Monoid M] (f : ℕ → M) (a n k : ℕ) :
    block f a (n + k) = block f a n * block f (a + n) k := by
  simp only [block, ← List.range'_append_1, List.map_append, List.prod_append]

theorem block_split {M : Type u} [Monoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    block f a (c - a) = block f a (b - a) * block f b (c - b) := by
  rw [show c - a = (b - a) + (c - b) by omega, block_add, Nat.add_sub_of_le hab]

/-- Taking products of consecutive blocks is the same as taking the product
of their union. Empty blocks give the unit. -/
theorem block_reindex {M : Type u} [Monoid M] (f g : ℕ → M) (φ : ℕ → ℕ)
    (hφ : Monotone φ) (a n : ℕ)
    (hg : ∀ i, a ≤ i → i < a + n → g i = block f (φ i) (φ (i + 1) - φ i)) :
    block g a n = block f (φ a) (φ (a + n) - φ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := hφ (show a ≤ a + n by omega)
    have hb := hφ (show a + n ≤ a + (n + 1) by omega)
    rw [block_add, ih (fun i hi hj ↦ hg i hi (by omega)), block_one,
      hg (a + n) (by omega) (by omega), ← Nat.add_assoc]
    exact (block_split f ha hb).symm

theorem block_map {M N : Type u} [Monoid M] [Monoid N] (h : M →* N) (f : ℕ → M)
    (a n : ℕ) : h (block f a n) = block (h ∘ f) a n := by
  simp [block, List.map_map, MonoidHom.map_list_prod]

theorem block_congr {M : Type u} [Monoid M] {f g : ℕ → M} (a n : ℕ)
    (h : ∀ i, a ≤ i → i < a + n → f i = g i) : block f a n = block g a n := by
  unfold block
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range'_1] at hi
  exact h i hi.1 hi.2

/-- A simplex operator on natural-number indices, extended by the last vertex
of the target simplex outside its domain. -/
def vertexIndex {m n : SimplexCategory} (α : m ⟶ n) (i : ℕ) : ℕ :=
  if h : i ≤ m.len then (α.toOrderHom ⟨i, by omega⟩).val else n.len

theorem vertexIndex_le {m n : SimplexCategory} (α : m ⟶ n) (i : ℕ) :
    vertexIndex α i ≤ n.len := by
  unfold vertexIndex
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · rfl

theorem vertexIndex_mono {m n : SimplexCategory} (α : m ⟶ n) :
    Monotone (vertexIndex α) := by
  intro i j hij
  by_cases hj : j ≤ m.len
  · simp only [vertexIndex, dite_eq_left hj, dite_eq_left (hij.trans hj)]
    exact α.toOrderHom.monotone hij
  · simpa only [vertexIndex, dite_eq_right hj] using vertexIndex_le α i

@[simp] theorem vertexIndex_id (m : SimplexCategory) {i : ℕ} (hi : i ≤ m.len) :
    vertexIndex (𝟙 m) i = i := by simp [vertexIndex, hi]

theorem vertexIndex_comp {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n)
    {i : ℕ} (hi : i ≤ l.len) : vertexIndex (α ≫ β) i = vertexIndex β (vertexIndex α i) := by
  have hm := vertexIndex_le α i
  simp only [vertexIndex, dite_eq_left hi] at hm
  simp only [vertexIndex, dite_eq_left hi, dite_eq_left hm]
  rfl

abbrev entries {M : Type u} [One M] {n : ℕ} (m : Fin n → M) (i : ℕ) : M :=
  if h : i < n then m ⟨i, h⟩ else 1

/-- Degree n in the bar of a right and a left action. -/
abbrev barLevel (M : TopologicalMonoid.{u}) (T : BarModules M) (n : ℕ) : TopCat.{u} :=
  TopologyModelSpec.kification (TopCat.of (T.right × (Fin n → M.space) × T.left))

/-- The operator associated to α. Its first and last products act on the
modules and its interior products come from consecutive blocks of entries. -/
def barOperator (M : TopologicalMonoid.{u}) (T : BarModules M)
    {m n : SimplexCategory} (α : m ⟶ n) : barLevel M T n.len → barLevel M T m.len :=
  fun (r, a, t) ↦
    (MulOpposite.op (block (entries a) 0 (vertexIndex α 0)) • r,
      fun i ↦ block (entries a) (vertexIndex α i.val)
        (vertexIndex α (i.val + 1) - vertexIndex α i.val),
      block (entries a) (vertexIndex α m.len) (n.len - vertexIndex α m.len) • t)

theorem barOperator_id (M : TopologicalMonoid.{u}) (T : BarModules M) (n : SimplexCategory)
    (x : barLevel M T n.len) : barOperator M T (𝟙 n) x = x := by
  rcases x with ⟨r, a, t⟩
  change (_, _, _) = (r, a, t)
  apply Prod.ext
  · simp
  · apply Prod.ext
    · funext i
      have hi : i.val + 1 ≤ n.len := i.isLt
      simp [hi, Nat.le_of_lt i.isLt, entries, i.isLt]
    · simp

theorem barOperator_comp (M : TopologicalMonoid.{u}) (T : BarModules M)
    {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n) (x : barLevel M T n.len) :
    barOperator M T (α ≫ β) x = barOperator M T α (barOperator M T β x) := by
  rcases x with ⟨r, a, t⟩
  let φ := vertexIndex β
  let g : Fin m.len → M.space :=
    fun i ↦ block (entries a) (φ i.val) (φ (i.val + 1) - φ i.val)
  have he (i) (hi : i < m.len) : entries g i = block (entries a) (φ i)
      (φ (i + 1) - φ i) := dite_eq_left hi
  have hb (j k : ℕ) (h : j + k ≤ m.len) :
      block (entries g) j k = block (entries a) (φ j) (φ (j + k) - φ j) :=
    block_reindex _ _ φ (vertexIndex_mono β) j k (fun i _ hi ↦ he i (hi.trans_le h))
  change (_, _, _) = (_, _, _)
  apply Prod.ext
  · change MulOpposite.op (block (entries a) 0 (vertexIndex (α ≫ β) 0)) • r =
      MulOpposite.op (block (entries g) 0 (vertexIndex α 0)) •
        (MulOpposite.op (block (entries a) 0 (φ 0)) • r)
    rw [vertexIndex_comp α β (Nat.zero_le _), hb 0 _ (by simpa using vertexIndex_le α 0),
      zero_add, ← mul_smul, ← MulOpposite.op_mul]
    have hs := block_split (entries a) (Nat.zero_le (φ 0))
      (vertexIndex_mono β (Nat.zero_le (vertexIndex α 0)))
    rw [Nat.sub_zero, Nat.sub_zero] at hs
    exact congrArg (fun p : M.space ↦ MulOpposite.op p • r) hs
  · apply Prod.ext
    · funext i
      have hi : i.val + 1 ≤ l.len := i.isLt
      have hh := vertexIndex_mono α (Nat.le_succ i.val)
      change block (entries a) (vertexIndex (α ≫ β) i.val)
        (vertexIndex (α ≫ β) (i.val + 1) - vertexIndex (α ≫ β) i.val) =
        block (entries g) (vertexIndex α i.val)
          (vertexIndex α (i.val + 1) - vertexIndex α i.val)
      rw [vertexIndex_comp α β (Nat.le_of_lt i.isLt), vertexIndex_comp α β hi,
        hb _ _ (by rw [Nat.add_sub_of_le hh]; exact vertexIndex_le α _),
        Nat.add_sub_of_le hh]
    · change block (entries a) (vertexIndex (α ≫ β) l.len)
        (n.len - vertexIndex (α ≫ β) l.len) • t =
        block (entries g) (vertexIndex α l.len) (m.len - vertexIndex α l.len) •
          (block (entries a) (φ m.len) (n.len - φ m.len) • t)
      have hh := vertexIndex_le α l.len
      rw [vertexIndex_comp α β le_rfl, hb _ _ (by rw [Nat.add_sub_of_le hh]),
        Nat.add_sub_of_le hh, ← mul_smul]
      have h₁ := vertexIndex_mono β hh
      have h₂ := vertexIndex_le β m.len
      exact congrArg (fun p : M.space ↦ p • t) (block_split (entries a) h₁ h₂)

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

theorem continuous_into_kification {A B : TopCat.{u}} [CompactlyGeneratedSpace A]
    {f : A → B} (hf : Continuous f) : Continuous[A.str, (TopologyModelSpec.kification B).str] f := by
  apply @continuous_from_uCompactlyGeneratedSpace.{u}
  intro S g
  exact continuous_test (B := B) ⟨f ∘ g, hf.comp g.continuous⟩

theorem kification_cg (A : TopCat.{u}) :
    CompactlyGeneratedSpace (TopologyModelSpec.kification A) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro B _ f hf
  apply @continuous_from_compactlyGenerated.{u} A B A.str _
  intro S p
  exact hf S ⟨p, continuous_test p⟩

theorem continuous_from_kification {A B : TopCat.{u}} {f : A → B} (hf : Continuous f) :
    Continuous[(TopologyModelSpec.kification A).str, B.str] f := by
  exact @continuous_from_compactlyGenerated.{u} A B A.str B.str f
    (fun _ p ↦ hf.comp p.continuous)

attribute [local instance] kification_cg TopologicalMonoid.monoid
  BarModules.rightAction BarModules.leftAction

theorem continuous_block (M : TopologicalMonoid.{u}) {Z : TopCat.{u}}
    [CompactlyGeneratedSpace Z] {f : ℕ → Z → M.space} (h : ∀ i, Continuous (f i))
    (a n : ℕ) : Continuous (fun z ↦ block (fun i ↦ f i z) a n) := by
  induction n with
  | zero => simpa only [block_zero] using continuous_const
  | succ n ih =>
    simp only [block_add _ _ n 1, block_one]
    exact M.continuous_mul.comp
      (continuous_into_kification (B := TopCat.of (M.space × M.space))
        (ih.prodMk (h (a + n))))

theorem barOperator_continuous (M : TopologicalMonoid.{u}) (T : BarModules M)
    {m n : SimplexCategory} (α : m ⟶ n) : Continuous (barOperator M T α) := by
  apply continuous_into_kification (A := barLevel M T n.len)
    (B := TopCat.of (T.right × (Fin m.len → M.space) × T.left))
  have hEntry (i : ℕ) : Continuous (fun x : barLevel M T n.len ↦ entries x.2.1 i) := by
    by_cases hi : i < n.len
    · simp only [entries, dite_eq_left hi]
      exact continuous_from_kification (A := TopCat.of (T.right × (Fin n.len → M.space) × T.left))
        (B := M.space) ((continuous_apply (⟨i, hi⟩ : Fin n.len)).comp (continuous_fst.comp continuous_snd))
    · simp only [entries, dite_eq_right hi]
      exact continuous_const
  have hr : Continuous (fun p : barLevel M T n.len ↦ p.1) :=
    continuous_from_kification (A := TopCat.of (T.right × (Fin n.len → M.space) × T.left))
      (B := T.right) continuous_fst
  have ht : Continuous (fun p : barLevel M T n.len ↦ p.2.2) :=
    continuous_from_kification (A := TopCat.of (T.right × (Fin n.len → M.space) × T.left))
      (B := T.left) (continuous_snd.comp continuous_snd)
  apply Continuous.prodMk
  · exact T.continuous_right.comp
      (continuous_into_kification (B := TopCat.of (T.right × M.space))
        (hr.prodMk (continuous_block M hEntry _ _)))
  · apply Continuous.prodMk
    · exact continuous_pi (fun i ↦ continuous_block M hEntry _ _)
    · exact T.continuous_left.comp
        (continuous_into_kification (B := TopCat.of (M.space × T.left))
          ((continuous_block M hEntry _ _).prodMk ht))

/-- The two-sided simplicial bar of a strict monoid and its two modules. -/
def twoSidedBar (M : TopologicalMonoid.{u}) (T : BarModules M) : SimplicialSpace.{u} where
  obj n := barLevel M T n.unop.len
  map {m n} f := @TopCat.ofHom _ _ (barLevel M T m.unop.len).str
    (barLevel M T n.unop.len).str ⟨barOperator M T f.unop, barOperator_continuous M T f.unop⟩
  map_id n := by ext x; exact barOperator_id M T n.unop x
  map_comp f g := by ext x; exact barOperator_comp M T g.unop f.unop x

/-- The trivial modules define the reduced bar. -/
def trivialModules (M : TopologicalMonoid.{u}) : BarModules M where
  right := TopCat.of PUnit
  left := TopCat.of PUnit
  rightAction :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := by rintro ⟨⟩; rfl
      mul_smul := fun _ _ _ ↦ rfl }
  leftAction :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := by rintro ⟨⟩; rfl
      mul_smul := fun _ _ _ ↦ rfl }
  continuous_right := continuous_const
  continuous_left := continuous_const

def reducedBar (M : TopologicalMonoid.{u}) : ReducedSpace.{u} where
  space := twoSidedBar M (trivialModules M)
  zero := (PUnit.unit, Fin.elim0, PUnit.unit)
  eq_zero := by
    rintro ⟨⟨⟩, f, ⟨⟩⟩
    congr
    funext i
    exact i.elim0

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

attribute [local instance] kification_cg TopologicalMonoid.monoid
  TopologicalMonoid.compactlyGenerated BarModules.rightAction BarModules.leftAction

/-- A continuous monoid homomorphism and compatible maps of the two modules. -/
structure BarHom {M N : TopologicalMonoid.{u}} (T : BarModules M) (U : BarModules N) where
  hom : M.space →* N.space
  continuous_hom : Continuous hom
  right : T.right ⟶ U.right
  left : T.left ⟶ U.left
  right_equivariant : ∀ (r : T.right) (a : M.space),
    right (MulOpposite.op a • r) = MulOpposite.op (hom a) • right r
  left_equivariant : ∀ (a : M.space) (t : T.left),
    left (a • t) = hom a • left t

def mapBarLevel {M N : TopologicalMonoid.{u}} {T : BarModules M} {U : BarModules N}
    (f : BarHom T U) (n : ℕ) : barLevel M T n ⟶ barLevel N U n :=
  @TopCat.ofHom _ _ (barLevel M T n).str (barLevel N U n).str
    ⟨fun p ↦ (f.right p.1, fun i ↦ f.hom (p.2.1 i), f.left p.2.2), by
      apply continuous_into_kification (A := barLevel M T n)
        (B := TopCat.of (U.right × (Fin n → N.space) × U.left))
      apply continuous_from_kification (A := TopCat.of (T.right × (Fin n → M.space) × T.left))
        (B := TopCat.of (U.right × (Fin n → N.space) × U.left))
      exact (f.right.hom.continuous.comp continuous_fst).prodMk
        ((continuous_pi (fun i ↦ f.continuous_hom.comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).prodMk
          (f.left.hom.continuous.comp (continuous_snd.comp continuous_snd)))⟩

theorem block_entries_map {M N : TopologicalMonoid.{u}} (f : M.space →* N.space)
    {n : ℕ} (x : Fin n → M.space) (i k : ℕ) :
    f (block (entries x) i k) = block (entries (f ∘ x)) i k := by
  rw [block_map]
  apply block_congr
  intro j _ _
  by_cases hj : j < n
  · simp only [entries, dite_eq_left hj, Function.comp_apply]
  · simp only [entries, dite_eq_right hj, Function.comp_apply, map_one]

/-- A morphism acts on each entry and the two module factors. -/
def twoSidedBarMap {M N : TopologicalMonoid.{u}} {T : BarModules M} {U : BarModules N}
    (f : BarHom T U) : twoSidedBar M T ⟶ twoSidedBar N U where
  app n := mapBarLevel f n.unop.len
  naturality m n α := by
    ext p
    rcases p with ⟨r, x, t⟩
    change (_, _, _) = (_, _, _)
    apply Prod.ext
    · change f.right (MulOpposite.op (block (entries x) 0 (vertexIndex α.unop 0)) • r) = _
      rw [f.right_equivariant, block_entries_map]
      rfl
    · apply Prod.ext
      · funext i
        exact block_entries_map f.hom x _ _
      · change f.left (block (entries x) (vertexIndex α.unop n.unop.len)
          (m.unop.len - vertexIndex α.unop n.unop.len) • t) = _
        rw [f.left_equivariant, block_entries_map]
        rfl

/-- Forgetting the boundary module factors gives the augmentation to the reduced bar. -/
def augmentation (M : TopologicalMonoid.{u}) (T : BarModules M) :
    twoSidedBar M T ⟶ (reducedBar M).space :=
  twoSidedBarMap
    { hom := MonoidHom.id M.space
      continuous_hom := continuous_id
      right := TopCat.const PUnit.unit
      left := TopCat.const PUnit.unit
      right_equivariant := fun _ _ ↦ rfl
      left_equivariant := fun _ _ ↦ rfl }

def reducedBarMap {M N : TopologicalMonoid.{u}} (f : M.space →* N.space)
    (hf : Continuous f) : (reducedBar M).space ⟶ (reducedBar N).space :=
  twoSidedBarMap
    { hom := f
      continuous_hom := hf
      right := 𝟙 _
      left := 𝟙 _
      right_equivariant := fun _ _ ↦ rfl
      left_equivariant := fun _ _ ↦ rfl }

/-- In degree one the only nontrivial factor is the single entry of the monoid. -/
def oneSimplex (M : TopologicalMonoid.{u}) :
    M.space ⟶ (reducedBar M).space.obj (op ⦋1⦌) :=
  @TopCat.ofHom M.space _ M.space.str ((barLevel M (trivialModules M) 1).str)
    ⟨fun x ↦ (PUnit.unit, fun _ ↦ x, PUnit.unit), by
      apply continuous_into_kification (A := M.space)
        (B := TopCat.of (PUnit.{u + 1} × (Fin 1 → M.space) × PUnit.{u + 1}))
      exact continuous_const.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk continuous_const)⟩

/-- The group-completion map on the given strict monoid. -/
def strictCompletionUnit (M : TopologicalMonoid.{u}) :
    C(M.space, groupCompletion (reducedBar M)) :=
  letI : CompactlyGeneratedSpace ((reducedBar M).space.obj (op ⦋1⦌)) :=
    kification_cg (TopCat.of (PUnit.{u + 1} × (Fin 1 → M.space) × PUnit.{u + 1}))
  (completionUnit (reducedBar M)).comp (oneSimplex M).hom

/-- The regular left module and the trivial right module. -/
def regularLeftModules (M : TopologicalMonoid.{u}) : BarModules M where
  right := (trivialModules M).right
  left := M.space
  rightAction := (trivialModules M).rightAction
  leftAction := Monoid.toMulAction M.space
  continuous_right := (trivialModules M).continuous_right
  continuous_left := M.continuous_mul

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

attribute [local instance] kification_cg

abbrev kifyFunctor := DerivedBarSegalComparisonSpec.kificationFunctor.{u}

/-- A bisimplicial bar presentation with a single horizontal zero simplex in
each vertical degree. The first row models the monoidal space. -/
structure ReducedSimplicialBar where
  rows : SimplexCategoryᵒᵖ ⥤ SSet.{u}
  zeroUnique : ∀ n, Unique ((rows.obj (op ⦋0⦌)).obj n)

/-- The Segal map restricts a simplex to its consecutive edges. -/
abbrev segalTarget (X : ReducedSimplicialBar.{u}) (n : ℕ) : SSet.{u} :=
  DerivedBarSegalComparisonSpec.simplicialPower (X.rows.obj (op ⦋1⦌)) n

def segalMap (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    X.rows.obj (op ⦋n⦌) ⟶ segalTarget X n where
  app m := ↾fun x i ↦ (X.rows.map (SimplexCategory.mkOfSucc i).op).app m x
  naturality m m' f := by
    ext x
    funext i
    exact congrArg (fun h ↦ h x) ((X.rows.map (SimplexCategory.mkOfSucc i).op).naturality f)

/-- A reduced Segal presentation encodes coherent associative and unital
multiplication. Its Segal maps model products in spaces. -/
def IsSegal (X : ReducedSimplicialBar.{u}) : Prop :=
  ∀ n, TopologyModelSpec.IsWeakEquivalence (SSet.toTop.map (segalMap X n)).hom

private theorem zeroSimplex_eq (n : SimplexCategoryᵒᵖ)
    (x y : (SSet.stdSimplex.{u}.obj ⦋0⦌).obj n) : x = y := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

def zeroRowIso (X : ReducedSimplicialBar.{u}) :
    X.rows.obj (op ⦋0⦌) ≅ SSet.stdSimplex.obj ⦋0⦌ :=
  NatIso.ofComponents (fun n ↦
    { hom := ↾fun _ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
      inv := ↾fun _ ↦ (X.zeroUnique n).default
      hom_inv_id := by
        ext x
        exact (X.zeroUnique n).uniq x |>.symm
      inv_hom_id := by
        ext x
        exact zeroSimplex_eq n _ _ })
    (by intro m n f; ext x; exact zeroSimplex_eq n _ _)

/-- The horizontal realization of the vertical realizations. -/
def realizedRows (X : ReducedSimplicialBar.{u}) : ReducedSpace.{u} where
  space := X.rows ⋙ SSet.toTop ⋙ kifyFunctor
  zero := (SSet.toTop.mapIso (zeroRowIso X)).inv default
  eq_zero x := by
    let e := TopCat.homeoOfIso (SSet.toTop.mapIso (zeroRowIso X))
    exact e.symm_apply_apply x |>.symm.trans (congrArg e.symm (Subsingleton.elim _ _))

def realizedRowsMap {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows) :
    (realizedRows X).space ⟶ (realizedRows Y).space :=
  Functor.whiskerRight f (SSet.toTop ⋙ kifyFunctor)

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

open MonoidalCategory

/-- A coherent string of composable objects in the one-object bicategory
of a monoidal category. All subintervals carry their own product object,
and composites identify them with the tensor products of adjacent intervals. -/
structure MonoidalString (C : Type u) [Category.{u} C] [MonoidalCategory C]
    (n : SimplexCategory) where
  obj : ∀ {i j : Fin (n.len + 1)}, i ≤ j → C
  diag : ∀ i, obj (le_refl i) = 𝟙_ C
  join : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k),
    obj h ⊗ obj h' ⟶ obj (h.trans h')
  join_iso : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k),
    IsIso (join h h')
  unit_left : ∀ {i j} (h : i ≤ j),
    (eqToHom (diag i).symm ▷ obj h) ≫ join (le_refl i) h = (λ_ (obj h)).hom
  unit_right : ∀ {i j} (h : i ≤ j),
    (obj h ◁ eqToHom (diag j).symm) ≫ join h (le_refl j) = (ρ_ (obj h)).hom
  assoc : ∀ {i j k l} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l),
    (join h h' ▷ obj h'') ≫ join (h.trans h') h'' =
      (α_ (obj h) (obj h') (obj h'')).hom ≫ (obj h ◁ join h' h'') ≫ join h (h'.trans h'')

namespace MonoidalString

variable {C : Type u} [Category.{u} C] [MonoidalCategory C]
  {l m n : SimplexCategory}

structure Hom (X Y : MonoidalString C n) where
  app : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j), X.obj h ⟶ Y.obj h
  diag_comm : ∀ i, eqToHom (X.diag i).symm ≫ app (le_refl i) = eqToHom (Y.diag i).symm
  join_comm : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k),
    (app h ⊗ₘ app h') ≫ Y.join h h' = X.join h h' ≫ app (h.trans h')

@[ext] theorem hom_ext {X Y : MonoidalString C n} {f g : Hom X Y}
    (h : ∀ {i j : Fin (n.len + 1)} (p : i ≤ j), f.app p = g.app p) : f = g := by
  cases f
  cases g
  congr
  funext i j p
  exact h p

instance : Category (MonoidalString C n) where
  Hom := Hom
  id X :=
    { app := fun h ↦ 𝟙 (X.obj h)
      diag_comm := by simp
      join_comm := by simp }
  comp f g :=
    { app := fun h ↦ f.app h ≫ g.app h
      diag_comm := by intro i; rw [← Category.assoc, f.diag_comm, g.diag_comm]
      join_comm := by
        intro i j k h h'
        rw [← tensorHom_comp_tensorHom, Category.assoc, g.join_comm, ← Category.assoc,
          f.join_comm, Category.assoc] }
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp] theorem app_id (X : MonoidalString C n) {i j} (h : i ≤ j) :
    Hom.app (𝟙 X) h = 𝟙 _ := rfl

@[simp] theorem app_comp {X Y Z : MonoidalString C n} (f : X ⟶ Y) (g : Y ⟶ Z)
    {i j} (h : i ≤ j) : Hom.app (f ≫ g) h = Hom.app f h ≫ Hom.app g h := rfl

/-- Every horizontal operator is restriction along the corresponding monotone map. -/
def restrict (α : m ⟶ n) : MonoidalString C n ⥤ MonoidalString C m where
  obj X :=
    { obj := fun h ↦ X.obj (α.toOrderHom.monotone h)
      diag := fun i ↦ X.diag (α.toOrderHom i)
      join := fun h h' ↦ X.join (α.toOrderHom.monotone h) (α.toOrderHom.monotone h')
      join_iso := fun h h' ↦ X.join_iso (α.toOrderHom.monotone h) (α.toOrderHom.monotone h')
      unit_left := fun h ↦ X.unit_left (α.toOrderHom.monotone h)
      unit_right := fun h ↦ X.unit_right (α.toOrderHom.monotone h)
      assoc := fun h h' h'' ↦ X.assoc
        (α.toOrderHom.monotone h) (α.toOrderHom.monotone h') (α.toOrderHom.monotone h'') }
  map f :=
    { app := fun h ↦ Hom.app f (α.toOrderHom.monotone h)
      diag_comm := fun i ↦ Hom.diag_comm f (α.toOrderHom i)
      join_comm := fun h h' ↦ Hom.join_comm f (α.toOrderHom.monotone h) (α.toOrderHom.monotone h') }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant string on the unit. -/
def unit (C : Type u) [Category.{u} C] [MonoidalCategory C] (n : SimplexCategory) :
    MonoidalString C n where
  obj _ := 𝟙_ C
  diag _ := rfl
  join _ _ := (λ_ (𝟙_ C)).hom
  join_iso _ _ := inferInstance
  unit_left _ := by simp
  unit_right _ := by simp [unitors_equal]
  assoc _ _ _ := by monoidal_coherence

/-- The underlying interval diagram depends only on its objects and compositors. -/
theorem ext_data {X Y : MonoidalString C n} (h : @X.obj = @Y.obj)
    (h' : HEq (@X.join) (@Y.join)) : X = Y := by
  cases X
  cases Y
  cases h
  cases h'
  rfl

instance : Unique (MonoidalString C ⦋0⦌) where
  default := unit C _
  uniq X := by
    have ho : @X.obj = @(unit C ⦋0⦌).obj := by
      funext i j h
      have e : i = j := Subsingleton.elim (α := Fin 1) _ _
      subst j
      exact X.diag i
    apply ext_data ho
    cases X with
    | mk obj diag join iso hl hr assoc =>
      dsimp at ho
      subst obj
      have hj : @join = fun _ _ _ _ _ ↦ (λ_ (𝟙_ C)).hom := by
        funext i j k h h'
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : i = k := Subsingleton.elim (α := Fin 1) _ _
        simpa [unit] using hl (le_refl i)
      cases hj
      rfl

instance (X Y : MonoidalString C ⦋0⦌) : Subsingleton (X ⟶ Y) where
  allEq f g := by
    apply hom_ext
    intro i j h
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    have e := (Hom.diag_comm f i).trans (Hom.diag_comm g i).symm
    exact (cancel_epi (eqToHom (X.diag i).symm)).mp e

end MonoidalString

/-- The simplicial category of coherent strings. This works for a monoidal
groupoid and for a monoidal category of translations. -/
def monoidalBarCategories (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    SimplexCategoryᵒᵖ ⥤ Cat.{u,u} where
  obj n := Cat.of (MonoidalString C n.unop)
  map f := (MonoidalString.restrict f.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

def monoidalCategoryBar (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    ReducedSimplicialBar.{u} where
  rows := monoidalBarCategories C ⋙ nerveFunctor
  zeroUnique n := by
    change Unique (ComposableArrows (MonoidalString C ⦋0⦌) n.unop.len)
    exact
      { default := (Functor.const _).obj default
        uniq := fun F ↦
          CategoryTheory.Functor.ext_of_iso
            (NatIso.ofComponents (fun _ ↦ eqToIso (Subsingleton.elim _ _))
              (fun _ ↦ Subsingleton.elim _ _))
            (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) }

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

open MonoidalCategory

namespace MonoidalString

open FreeMonoidalCategory in
/-- Tensor word in the free monoidal category, where coherence is thinness. -/
def freeWord (w : List ℕ) : FreeMonoidalCategory ℕ :=
  match w with
  | List.nil => FreeMonoidalCategory.unit
  | List.cons a w => (of a).tensor (freeWord w)

open FreeMonoidalCategory in
def freeWordAppend (w v : List ℕ) : freeWord w ⊗ freeWord v ≅ freeWord (w ++ v) :=
  match w with
  | List.nil => λ_ (freeWord v)
  | List.cons a w => (α_ (of a) (freeWord w) (freeWord v)) ≪≫
      whiskerLeftIso (of a) (freeWordAppend w v)

private theorem range_interval_append {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  have he : a + (b - a) = b := Nat.add_sub_of_le h
  calc
    _ = List.range' a (b - a) ++ List.range' (a + (b - a)) (c - b) := by rw [he]
    _ = _ := by rw [List.range'_append_1]; congr 1; omega

/-- The free coherent interval diagram generated by the consecutive edges. -/
def freeString (n : SimplexCategory) : MonoidalString (FreeMonoidalCategory ℕ) n where
  obj {i j} _ := freeWord (List.range' i.val (j.val - i.val))
  diag i := by simp [freeWord, FreeMonoidalCategory.unit_eq_unit]
  join {i j k} h h' :=
    (freeWordAppend _ _ ≪≫ eqToIso
      (congrArg freeWord (range_interval_append h h'))).hom
  join_iso _ _ := inferInstance
  unit_left _ := Subsingleton.elim _ _
  unit_right _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

variable {C : Type u} [Category.{u} C] [MonoidalCategory C]

open FreeMonoidalCategory in
@[simp] private theorem project_whiskerRight (f : ℕ → C) {X Y : FreeMonoidalCategory ℕ}
    (p : X ⟶ Y) (Z : FreeMonoidalCategory ℕ) :
    (project f).map (p ▷ Z) = (project f).map p ▷ (project f).obj Z := by
  cases p using Quotient.ind
  rfl

open FreeMonoidalCategory in
@[simp] private theorem project_whiskerLeft (f : ℕ → C) (X : FreeMonoidalCategory ℕ)
    {Y Z : FreeMonoidalCategory ℕ} (p : Y ⟶ Z) :
    (project f).map (X ◁ p) = (project f).obj X ◁ (project f).map p := by
  cases p using Quotient.ind
  rfl

open FreeMonoidalCategory in
@[simp] private theorem project_associator (f : ℕ → C) (X Y Z : FreeMonoidalCategory ℕ) :
    (project f).map (α_ X Y Z).hom =
      (α_ ((project f).obj X) ((project f).obj Y) ((project f).obj Z)).hom := rfl

open FreeMonoidalCategory in
@[simp] private theorem project_leftUnitor (f : ℕ → C) (X : FreeMonoidalCategory ℕ) :
    (project f).map (λ_ X).hom = (λ_ ((project f).obj X)).hom := rfl

open FreeMonoidalCategory in
@[simp] private theorem project_rightUnitor (f : ℕ → C) (X : FreeMonoidalCategory ℕ) :
    (project f).map (ρ_ X).hom = (ρ_ ((project f).obj X)).hom := rfl

/-- Evaluate the free coherent interval diagram at a given list of edge labels,
using the right unitor to identify a singleton word with its label. -/
def stringOfEdges (n : ℕ) (x : Fin n → C) : MonoidalString C ⦋n⦌ := by
  let F := FreeMonoidalCategory.project (fun i ↦ if h : i < n then x ⟨i, h⟩ else 𝟙_ C)
  let X := freeString ⦋n⦌
  exact
    { obj := fun h ↦ F.obj (X.obj h)
      diag := fun i ↦ congrArg F.obj (X.diag i)
      join := fun h h' ↦ F.map (X.join h h')
      join_iso := fun h h' ↦ by have := X.join_iso h h'; infer_instance
      unit_left := fun h ↦ by
        have e := congrArg F.map (X.unit_left h)
        simp only [F, CategoryTheory.Functor.map_comp, project_whiskerRight] at e
        simpa only [eqToHom_map, project_leftUnitor, project_rightUnitor] using e
      unit_right := fun h ↦ by
        have e := congrArg F.map (X.unit_right h)
        simp only [F, CategoryTheory.Functor.map_comp, project_whiskerLeft] at e
        simpa only [eqToHom_map, project_leftUnitor, project_rightUnitor] using e
      assoc := fun h h' h'' ↦ by
        have e := congrArg F.map (X.assoc h h' h'')
        simpa only [F, CategoryTheory.Functor.map_comp, project_whiskerRight,
          project_whiskerLeft, project_associator] using e }

end MonoidalString

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec.MonoidalString

open MonoidalCategory

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] {n : SimplexCategory}

theorem hom_ext_on_edges {X Y : MonoidalString C n} {f g : X ⟶ Y}
    (h : ∀ {i j : Fin (n.len + 1)} (p : i ≤ j),
      j.val = i.val + 1 → Hom.app f p = Hom.app g p) : f = g := by
  apply hom_ext
  intro i j p
  generalize hlen : j.val - i.val = d
  induction d using Nat.strong_induction_on generalizing i j with
  | h d ih =>
    by_cases e : i = j
    · subst j
      have hd := (Hom.diag_comm f i).trans (Hom.diag_comm g i).symm
      exact (cancel_epi (eqToHom (X.diag i).symm)).mp hd
    · by_cases hadj : j.val = i.val + 1
      · exact h p hadj
      · have hp : i.val ≤ j.val := p
        have hne : i.val ≠ j.val := fun he ↦ e (Fin.ext he)
        let k : Fin (n.len + 1) := ⟨i.val + 1, by
          have hj := j.isLt
          omega⟩
        have hik : i ≤ k := Nat.le_succ _
        have hkj : k ≤ j := by change i.val + 1 ≤ j.val; omega
        have hsmall : j.val - k.val < d := by dsimp [k]; omega
        have := X.join_iso hik hkj
        apply (cancel_epi (X.join hik hkj)).mp
        rw [← Hom.join_comm f hik hkj, ← Hom.join_comm g hik hkj,
          h hik rfl, ih _ hsmall hkj rfl]

/-- Projection of a coherent diagram to its consecutive arrows. -/
def eval (n : ℕ) : MonoidalString C ⦋n⦌ ⥤ (Fin n → C) where
  obj X i := X.obj (Fin.castSucc_le_succ i)
  map f i := Hom.app f (Fin.castSucc_le_succ i)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : ℕ) : (eval (C := C) n).Faithful where
  map_injective {X Y f g} e := by
    apply hom_ext_on_edges
    intro i j hij hj
    have hi : i.val < n := by
      have hh : j.val < n + 1 := j.isLt
      omega
    cases i with
    | mk i hi' =>
      cases j with
      | mk j hj' =>
        change j = i + 1 at hj
        subst j
        exact congrFun e (⟨i, hi⟩ : Fin n)

def oneEdgeIso (n : ℕ) (x : Fin n → C) (i : Fin n) :
    ((eval (C := C) n).obj (stringOfEdges n x)) i ≅ x i := by
  change FreeMonoidalCategory.projectObj _
    (freeWord (List.range' i.val (i.val + 1 - i.val))) ≅ x i
  simp only [Nat.add_sub_cancel_left, List.range'_succ, List.range'_zero, freeWord,
    FreeMonoidalCategory.projectObj, dite_eq_left i.isLt]
  exact ρ_ (x i)

end KTheoryFoundations.ReducedBarSpec.MonoidalString

namespace KTheoryFoundations.ReducedBarSpec.MonoidalString

open MonoidalCategory CategoryTheory.Category

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] {n : SimplexCategory}
  {X Y : MonoidalString C n}

/-- Data on the consecutive intervals of a coherent diagram. -/
abbrev EdgeMaps (X Y : MonoidalString C n) :=
  ∀ {i j : Fin (n.len + 1)} (h : i ≤ j),
    j.val = i.val + 1 → (X.obj h ⟶ Y.obj h)

def diagMap (X Y : MonoidalString C n) (i : Fin (n.len + 1)) :
    X.obj (le_refl i) ⟶ Y.obj (le_refl i) :=
  eqToHom ((X.diag i).trans (Y.diag i).symm)

def extendEdges (g : EdgeMaps X Y) {i j : Fin (n.len + 1)} (h : i ≤ j) :
    X.obj h ⟶ Y.obj h :=
  if e : i = j then
    eqToHom (show X.obj h = X.obj (le_refl i) by subst j; rfl) ≫ diagMap X Y i ≫
      eqToHom (show Y.obj (le_refl i) = Y.obj h by subst j; rfl)
  else if he : j.val = i.val + 1 then g h he
  else
    have hij : i.val ≤ j.val := h
    have hlt : i.val < j.val := lt_of_le_of_ne hij (fun heq ↦ e (Fin.ext heq))
    let k : Fin (n.len + 1) := ⟨i.val + 1, (Nat.succ_le_of_lt hlt).trans_lt j.isLt⟩
    have h₀ : i ≤ k := Nat.le_succ _
    have h₁ : k ≤ j := Nat.succ_le_of_lt hlt
    letI := X.join_iso h₀ h₁
    inv (X.join h₀ h₁) ≫ (g h₀ rfl ⊗ₘ extendEdges g h₁) ≫ Y.join h₀ h₁
termination_by j.val - i.val
decreasing_by omega

@[simp] theorem extendEdges_diag (g : EdgeMaps X Y) (i : Fin (n.len + 1)) :
    extendEdges g (le_refl i) = diagMap X Y i := by
  rw [extendEdges]
  simp

@[simp] theorem extendEdges_adjacent (g : EdgeMaps X Y) {i j : Fin (n.len + 1)}
    (h : i ≤ j) (he : j.val = i.val + 1) : extendEdges (X := X) (Y := Y) g h = g h he := by
  have hn : i ≠ j := by rintro rfl; omega
  rw [extendEdges]
  simp [hn, he]

theorem extendEdges_diag_comm (g : EdgeMaps X Y) (i : Fin (n.len + 1)) :
    eqToHom (X.diag i).symm ≫ extendEdges g (le_refl i) = eqToHom (Y.diag i).symm := by
  simp [diagMap]

private theorem diag_left (g : EdgeMaps X Y) {i j : Fin (n.len + 1)} (h : i ≤ j) :
    X.join (le_refl i) h ≫ extendEdges g h =
      (extendEdges g (le_refl i) ⊗ₘ extendEdges g h) ≫ Y.join (le_refl i) h := by
  apply (cancel_epi (eqToHom (X.diag i).symm ▷ X.obj h)).mp
  rw [← Category.assoc, X.unit_left, ← leftUnitor_naturality]
  rw [whiskerRight_comp_tensorHom_assoc, extendEdges_diag_comm, tensorHom_def'_assoc,
    Y.unit_left]

private theorem diag_right (g : EdgeMaps X Y) {i j : Fin (n.len + 1)} (h : i ≤ j) :
    X.join h (le_refl j) ≫ extendEdges g h =
      (extendEdges g h ⊗ₘ extendEdges g (le_refl j)) ≫ Y.join h (le_refl j) := by
  apply (cancel_epi (X.obj h ◁ eqToHom (X.diag j).symm)).mp
  rw [← Category.assoc, X.unit_right, ← rightUnitor_naturality]
  rw [whiskerLeft_comp_tensorHom_assoc, extendEdges_diag_comm, tensorHom_def_assoc,
    Y.unit_right]

private theorem adjacent_join (g : EdgeMaps X Y) {i j k : Fin (n.len + 1)}
    (h : i ≤ j) (h' : j ≤ k) (he : j.val = i.val + 1) :
    X.join h h' ≫ extendEdges g (h.trans h') =
      (extendEdges g h ⊗ₘ extendEdges g h') ≫ Y.join h h' := by
  by_cases e : j = k
  · subst k
    exact diag_right g h
  · have hjk : j.val < k.val := lt_of_le_of_ne h' (fun h ↦ e (Fin.ext h))
    have hne₁ : i ≠ k := by rintro rfl; omega
    have hne₂ : k.val ≠ i.val + 1 := by omega
    cases i with
    | mk a ha =>
      cases j with
      | mk b hb =>
        change b = a + 1 at he
        subst b
        have := X.join_iso h h'
        rw [extendEdges_adjacent g h rfl, extendEdges]
        simp only [dite_eq_right hne₁, dite_eq_right hne₂, IsIso.hom_inv_id_assoc]

end KTheoryFoundations.ReducedBarSpec.MonoidalString

namespace KTheoryFoundations.ReducedBarSpec.MonoidalString

open MonoidalCategory

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] {n : SimplexCategory}
  {X Y : MonoidalString C n}

theorem extendEdges_join (g : EdgeMaps X Y) {i j k : Fin (n.len + 1)}
    (h : i ≤ j) (h' : j ≤ k) :
    X.join h h' ≫ extendEdges g (h.trans h') =
      (extendEdges g h ⊗ₘ extendEdges g h') ≫ Y.join h h' := by
  generalize hd : j.val - i.val = d
  induction d using Nat.strong_induction_on generalizing i j k with
  | h d ih =>
    by_cases he : i = j
    · subst j
      exact diag_left g h'
    · by_cases ha : j.val = i.val + 1
      · exact adjacent_join g h h' ha
      · have hij : i.val < j.val := lt_of_le_of_ne h (fun e ↦ he (Fin.ext e))
        let s : Fin (n.len + 1) := ⟨i.val + 1, (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩
        have h₀ : i ≤ s := Nat.le_succ _
        have h₁ : s ≤ j := Nat.succ_le_of_lt hij
        have hsmall : j.val - s.val < d := by dsimp [s]; omega
        have hs := ih _ hsmall h₁ h' rfl
        have := X.join_iso h₀ h₁
        apply (cancel_epi (X.join h₀ h₁ ▷ X.obj h')).mp
        calc
          _ = (α_ (X.obj h₀) (X.obj h₁) (X.obj h')).hom ≫
              (extendEdges g h₀ ⊗ₘ (extendEdges g h₁ ⊗ₘ extendEdges g h')) ≫
              (Y.obj h₀ ◁ Y.join h₁ h') ≫ Y.join h₀ (h₁.trans h') := by
            rw [← Category.assoc, X.assoc h₀ h₁ h']
            simp only [Category.assoc]
            rw [adjacent_join g h₀ (h₁.trans h') rfl,
              whiskerLeft_comp_tensorHom_assoc, hs, ← tensorHom_comp_whiskerLeft_assoc]
          _ = _ := by
            symm
            rw [whiskerRight_comp_tensorHom_assoc, adjacent_join g h₀ h₁ rfl,
              ← tensorHom_comp_whiskerRight_assoc,
              Y.assoc h₀ h₁ h', associator_naturality_assoc]

def homOfEdges (g : EdgeMaps X Y) : X ⟶ Y where
  app := extendEdges g
  diag_comm := extendEdges_diag_comm g
  join_comm h h' := (extendEdges_join g h h').symm

instance (n : ℕ) : (eval (C := C) n).Full where
  map_surjective {X Y} f := by
    let g : EdgeMaps X Y := fun {i j} h he ↦ by
      have hi : i.val < n := by
        have hh : j.val < n + 1 := j.isLt
        omega
      cases i with
      | mk i hi' =>
        cases j with
        | mk j hj' =>
          change j = i + 1 at he
          subst j
          exact f (⟨i, hi⟩ : Fin n)
    refine ⟨homOfEdges g, ?_⟩
    funext i
    exact extendEdges_adjacent g (Fin.castSucc_le_succ i) rfl

instance (n : ℕ) : (eval (C := C) n).EssSurj where
  mem_essImage x := ⟨stringOfEdges n x,
    ⟨{ hom := fun i ↦ (oneEdgeIso n x i).hom
       inv := fun i ↦ (oneEdgeIso n x i).inv
       hom_inv_id := by funext i; exact (oneEdgeIso n x i).hom_inv_id
       inv_hom_id := by funext i; exact (oneEdgeIso n x i).inv_hom_id }⟩⟩

instance (n : ℕ) : (eval (C := C) n).IsEquivalence where

/-- Consecutive edges give the product category, up to equivalence. -/
def segalEquivalence (C : Type u) [Category.{u} C] [MonoidalCategory C] (n : ℕ) :
    MonoidalString C ⦋n⦌ ≌ (Fin n → C) :=
  (eval n).asEquivalence

end KTheoryFoundations.ReducedBarSpec.MonoidalString

namespace KTheoryFoundations.ReducedBarSpec.MonoidalString

open MonoidalCategory CategoryTheory.Functor.LaxMonoidal

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  {l m n : SimplexCategory}

/-- Normalize the image of the unit on every interval, including intervals
collapsed by a degeneracy. This makes the image commute with restriction. -/
abbrev normalizedObject (a : C) : D :=
  if a = 𝟙_ C then 𝟙_ D else F.obj a

def normalizedIso (a : C) : normalizedObject F a ≅ F.obj a :=
  if h : a = 𝟙_ C then
    eqToIso (ite_eq_left h) ≪≫ Functor.Monoidal.εIso F ≪≫ F.mapIso (eqToIso h.symm)
  else eqToIso (ite_eq_right h)

omit [F.Monoidal] in
private theorem normalizedDiag {a : C} (h : a = 𝟙_ C) :
    normalizedObject F a = 𝟙_ D := ite_eq_left h

@[reassoc] private theorem normalizedIso_unit {a : C} (h : a = 𝟙_ C) :
    eqToHom (normalizedDiag F h).symm ≫
      (normalizedIso F a).hom = ε F ≫ F.map (eqToHom h.symm) := by
  subst a
  simp [normalizedIso, normalizedObject, Functor.Monoidal.εIso]

def normalizedJoin (X : MonoidalString C n) {i j k : Fin (n.len + 1)} (a : i ≤ j) (b : j ≤ k) :
    normalizedObject F (X.obj a) ⊗ normalizedObject F (X.obj b) ⟶
      normalizedObject F (X.obj (a.trans b)) :=
  ((normalizedIso F (X.obj a)).hom ⊗ₘ (normalizedIso F (X.obj b)).hom) ≫
    μ F (X.obj a) (X.obj b) ≫ F.map (X.join a b) ≫ (normalizedIso F (X.obj (a.trans b))).inv

/-- The image of an interval diagram under a strong monoidal functor. -/
def mapObject (X : MonoidalString C n) : MonoidalString D n where
  obj a := normalizedObject F (X.obj a)
  diag i := normalizedDiag F (X.diag i)
  join := normalizedJoin F X
  join_iso a b := by
    unfold normalizedJoin
    have := X.join_iso a b
    infer_instance
  unit_left {i j} a := by
    apply (cancel_mono (normalizedIso F (X.obj a)).hom).mp
    simp only [normalizedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      whiskerRight_comp_tensorHom_assoc]
    rw [normalizedIso_unit F (X.diag i), ← tensorHom_comp_whiskerRight_assoc, tensorHom_def'_assoc,
      μ_natural_left_assoc, ← F.map_comp, X.unit_left, ← left_unitality,
      leftUnitor_naturality]
  unit_right {i j} a := by
    apply (cancel_mono (normalizedIso F (X.obj a)).hom).mp
    simp only [normalizedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      whiskerLeft_comp_tensorHom_assoc]
    rw [normalizedIso_unit F (X.diag j), ← tensorHom_comp_whiskerLeft_assoc, tensorHom_def_assoc,
      μ_natural_right_assoc, ← F.map_comp, X.unit_right, ← right_unitality,
      rightUnitor_naturality]
  assoc a b c := by
    apply (cancel_mono (normalizedIso F (X.obj (a.trans (b.trans c)))).hom).mp
    simp only [normalizedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    simp only [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      comp_whiskerRight_assoc, whiskerLeft_comp_assoc, μ_natural_left_assoc,
      μ_natural_right_assoc]
    rw [← F.map_comp, X.assoc a b c]
    simp only [F.map_comp, Functor.LaxMonoidal.associativity_assoc,
      associator_naturality_assoc]

def mapHom {X Y : MonoidalString C n} (f : X ⟶ Y) :
    mapObject F X ⟶ mapObject F Y where
  app a := (normalizedIso F (X.obj a)).hom ≫ F.map (Hom.app f a) ≫
    (normalizedIso F (Y.obj a)).inv
  diag_comm i := by
    apply (cancel_mono (normalizedIso F (Y.obj (le_refl i))).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [normalizedIso_unit_assoc F (X.diag i), normalizedIso_unit F (Y.diag i),
      ← F.map_comp, Hom.diag_comm f]
  join_comm a b := by
    apply (cancel_mono (normalizedIso F (Y.obj (a.trans b))).hom).mp
    simp only [mapObject, normalizedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
    simp only [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
    rw [← F.map_comp, ← F.map_comp, Hom.join_comm f a b]

def mapCategory : MonoidalString C n ⥤ MonoidalString D n where
  obj := mapObject F
  map := mapHom F
  map_id X := by
    apply hom_ext
    intro i j h
    change (normalizedIso F _).hom ≫ F.map (𝟙 _) ≫ (normalizedIso F _).inv = 𝟙 _
    simp
  map_comp f g := by
    apply hom_ext
    intro i j h
    change (normalizedIso F _).hom ≫ F.map (Hom.app f h ≫ Hom.app g h) ≫
      (normalizedIso F _).inv = (mapHom F f).app h ≫ (mapHom F g).app h
    simp only [mapHom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

theorem mapCategory_restrict (α : m ⟶ n) :
    restrict (C := C) α ⋙ mapCategory F = mapCategory F ⋙ restrict (C := D) α := rfl

end KTheoryFoundations.ReducedBarSpec.MonoidalString

namespace KTheoryFoundations.ReducedBarSpec

/-- Strong monoidal maps induce maps of coherent simplicial bars. -/
def monoidalBarCategoriesMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    monoidalBarCategories C ⟶ monoidalBarCategories D where
  app _ := (MonoidalString.mapCategory F).toCatHom
  naturality _ _ _ := rfl

def monoidalCategoryBarMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    (monoidalCategoryBar C).rows ⟶ (monoidalCategoryBar D).rows :=
  Functor.whiskerRight (monoidalBarCategoriesMap F) nerveFunctor

/-- The horizontal edges of the interval diagram carry the original tensor,
with coherent comparison at each composable pair. -/
def monoidalCategorySegal : Prop :=
  ∀ (C : Type u) [Category.{u} C] [MonoidalCategory C] (n : ℕ),
    (MonoidalString.eval (C := C) n).IsEquivalence

def monoidalCategoryBarSegal : Prop :=
  ∀ (C : Type u) [Category.{u} C] [MonoidalCategory C], IsSegal (monoidalCategoryBar C)

def monoidalCategorySpace (C : Type u) [Category.{u} C] [MonoidalCategory C] : ReducedSpace.{u} :=
  realizedRows (monoidalCategoryBar C)

def monoidalCategorySpaceMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    (monoidalCategorySpace C).space ⟶ (monoidalCategorySpace D).space :=
  realizedRowsMap (monoidalCategoryBarMap F)

attribute [local instance] kification_cg

/-- The group-completion unit on the coherent degree-one model of a monoidal
classifying space. -/
def monoidalCategoryUnit (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    C((monoidalCategorySpace C).space.obj (op ⦋1⦌), groupCompletion (monoidalCategorySpace C)) :=
  letI : CompactlyGeneratedSpace ((monoidalCategorySpace C).space.obj (op ⦋1⦌)) :=
    kification_cg (SSet.toTop.obj ((monoidalCategoryBar C).rows.obj (op ⦋1⦌)))
  completionUnit (monoidalCategorySpace C)

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

open MonoidalCategory CartesianMonoidalCategory

/-- The side of an action in the two-sided bar. A right action starts at vertex
zero, and a left action has its input at the last vertex. -/
inductive BarSide
  | right
  | left

namespace BarSide

def input (side : BarSide) (n : SimplexCategory) : Fin (n.len + 1) :=
  match side with
  | BarSide.right => 0
  | BarSide.left => Fin.last n.len

def output (side : BarSide) : Fin 2 :=
  match side with
  | BarSide.right => 1
  | BarSide.left => 0

end BarSide

/-- An augmented simplicial diagram presenting an action over `X`. The action
space is its zero row. The Segal condition is on the input vertex of this
one-sided diagram. -/
structure BarModuleDiagram (X : ReducedSimplicialBar.{u}) (side : BarSide) where
  rows : SimplexCategoryᵒᵖ ⥤ SSet.{u}
  augmentation : rows ⟶ X.rows

namespace BarModuleDiagram

variable {X : ReducedSimplicialBar.{u}} {side : BarSide}

abbrev space (P : BarModuleDiagram X side) := P.rows.obj (op ⦋0⦌)

def vertex (P : BarModuleDiagram X side) {n : SimplexCategory} (i : Fin (n.len + 1)) :
    P.rows.obj (op n) ⟶ P.space :=
  P.rows.map (SimplexCategory.const ⦋0⦌ n i).op

/-- The first comparison in a right action, and the last-vertex comparison
in a left action. Keeping the actual base row makes this a map over the base. -/
def chart (P : BarModuleDiagram X side) (n : SimplexCategory) :
    P.rows.obj (op n) ⟶ X.rows.obj (op n) ⊗ P.space :=
  lift (P.augmentation.app (op n)) (P.vertex (side.input n))

/-- The comparison with the consecutive monoid entries and the input
module entry. -/
def spineChart (P : BarModuleDiagram X side) (n : ℕ) :
    P.rows.obj (op ⦋n⦌) ⟶ ReducedBarSpec.segalTarget X n ⊗ P.space :=
  P.chart ⦋n⦌ ≫ (segalMap X n ▷ P.space)

def IsSegal (P : BarModuleDiagram X side) : Prop :=
  ∀ n, TopologyModelSpec.IsWeakEquivalence (SSet.toTop.map (P.spineChart n)).hom

/-- The one-sided fibration presentation uses trivial Kan fibrations for
the charts over the base. It presents the action on `space` with the
indicated endpoint as input. -/
def HasFibrantCharts (P : BarModuleDiagram X side) : Prop :=
  ∀ n, (MorphismProperty.monomorphisms SSet.{u}).rlp (P.chart n)

/-- The outgoing map of the action span. The incoming map is `P.chart ⦋1⦌`,
with codomain the product of the monoidal space and the module space. -/
def action (P : BarModuleDiagram X side) : P.rows.obj (op ⦋1⦌) ⟶ P.space :=
  P.vertex side.output

/-- The monoidal bar gives the action on a point. -/
def trivial (X : ReducedSimplicialBar.{u}) (side : BarSide) : BarModuleDiagram X side :=
  ⟨X.rows, 𝟙 _⟩

/-- A module map covering a map of monoidal bars. It preserves the action
span through its maps on rows zero and one. -/
structure Hom {Y : ReducedSimplicialBar.{u}} (P : BarModuleDiagram X side)
    (Q : BarModuleDiagram Y side) (baseMap : X.rows ⟶ Y.rows) where
  map : P.rows ⟶ Q.rows
  over : map ≫ Q.augmentation = P.augmentation ≫ baseMap

@[reassoc]
theorem Hom.app_over {Y : ReducedSimplicialBar.{u}} {P : BarModuleDiagram X side}
    {Q : BarModuleDiagram Y side} {baseMap : X.rows ⟶ Y.rows} (f : Hom P Q baseMap) (n) :
    f.map.app n ≫ Q.augmentation.app n = P.augmentation.app n ≫ baseMap.app n :=
  congrArg (fun g : P.rows ⟶ Y.rows ↦ g.app n) f.over

@[reassoc]
theorem Hom.app_vertex {Y : ReducedSimplicialBar.{u}} {P : BarModuleDiagram X side}
    {Q : BarModuleDiagram Y side} {baseMap : X.rows ⟶ Y.rows} (f : Hom P Q baseMap)
    {n : SimplexCategory} (i : Fin (n.len + 1)) :
    f.map.app (op n) ≫ Q.vertex i = P.vertex i ≫ f.map.app (op ⦋0⦌) :=
  (f.map.naturality (SimplexCategory.const ⦋0⦌ n i).op).symm

end BarModuleDiagram

section ModulePullback

variable {X : ReducedSimplicialBar.{u}}
  (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)

/-- The pointwise pullback of the two augmentations. This computes the
homotopy pullback for the fibrant presentations of the actions. -/
def barModulePullback : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := pullback (R.augmentation.app n) (L.augmentation.app n)
  map {m n} f := pullback.map _ _ _ _ (R.rows.map f) (L.rows.map f) (X.rows.map f)
    (R.augmentation.naturality f).symm (L.augmentation.naturality f).symm
  map_id n := by
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp [Category.assoc]

/-- Forget the left action and retain the right action. -/
def barRightProjection : barModulePullback R L ⟶ R.rows where
  app _ := pullback.fst _ _
  naturality _ _ _ := by simp [barModulePullback]

/-- Forget the right action and retain the left action. -/
def barLeftProjection : barModulePullback R L ⟶ L.rows where
  app _ := pullback.snd _ _
  naturality _ _ _ := by simp [barModulePullback]

end ModulePullback

/-- The independent right and left action diagrams over a common reduced bar.
Their mapping-path rows are `derivedCoherentTwoSidedRows`. -/
structure CoherentTwoSidedBar (X : ReducedSimplicialBar.{u}) where
  rightModule : BarModuleDiagram X .right
  leftModule : BarModuleDiagram X .left

namespace CoherentTwoSidedBar

variable {X : ReducedSimplicialBar.{u}} (E : CoherentTwoSidedBar X)

/-- The strict pullback presentation, used for fibrant charts and for a point endpoint. -/
abbrev rows : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  barModulePullback E.rightModule E.leftModule

abbrev augmentation : E.rows ⟶ X.rows :=
  barRightProjection E.rightModule E.leftModule ≫ E.rightModule.augmentation

abbrev right := E.rightModule.space
abbrev left := E.leftModule.space

abbrev rightProjection : E.rows.obj (op ⦋0⦌) ⟶ E.right :=
  (barRightProjection E.rightModule E.leftModule).app (op ⦋0⦌)

abbrev leftProjection : E.rows.obj (op ⦋0⦌) ⟶ E.left :=
  (barLeftProjection E.rightModule E.leftModule).app (op ⦋0⦌)

end CoherentTwoSidedBar

/-- Form the bar on two prescribed actions over the same reduced bar. -/
abbrev coherentTwoSidedBar {X : ReducedSimplicialBar.{u}}
    (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left) : CoherentTwoSidedBar X :=
  ⟨R, L⟩

/-- The product in degree n of a two-sided Segal bar. -/
def twoSidedSegalTarget {X : ReducedSimplicialBar.{u}} (E : CoherentTwoSidedBar X)
    (n : ℕ) : SSet.{u} where
  obj k := E.right.obj k × (segalTarget X n).obj k × E.left.obj k
  map f := ↾fun (r, a, t) ↦ (E.right.map f r, (segalTarget X n).map f a, E.left.map f t)
  map_id _ := by ext ⟨r, a, t⟩ <;> simp
  map_comp _ _ := by ext ⟨r, a, t⟩ <;> simp

/-- Restrict to the first right endpoint, the spine in the base, and the
last left endpoint of the two independently specified action diagrams. -/
def twoSidedSegalMap {X : ReducedSimplicialBar.{u}} (E : CoherentTwoSidedBar X)
    (n : ℕ) : E.rows.obj (op ⦋n⦌) ⟶ twoSidedSegalTarget E n := by
  let r := E.rows.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ≫ E.rightProjection
  let l := E.rows.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op ≫ E.leftProjection
  let a := E.augmentation.app (op ⦋n⦌) ≫ segalMap X n
  exact
    { app := fun m ↦ ↾fun x ↦ (r.app m x, a.app m x, l.app m x)
      naturality := by
        intro m m' f
        ext x
        exact Prod.ext (congrArg (fun g ↦ g x) (r.naturality f))
          (Prod.ext (congrArg (fun g ↦ g x) (a.naturality f))
            (congrArg (fun g ↦ g x) (l.naturality f))) }

def IsTwoSidedSegal {X : ReducedSimplicialBar.{u}} (E : CoherentTwoSidedBar X) : Prop :=
  E.rightModule.IsSegal ∧ E.leftModule.IsSegal ∧
    ∀ n, TopologyModelSpec.IsWeakEquivalence (SSet.toTop.map (twoSidedSegalMap E n)).hom

/-- Realization of the simplicial pullback model, as used for fibrant
presentations and for bars with a point at one endpoint. -/
def coherentTwoSidedRealization {X : ReducedSimplicialBar.{u}} (E : CoherentTwoSidedBar X) :
    TopCat.{u} :=
  realize (E.rows ⋙ SSet.toTop ⋙ kifyFunctor)

def coherentAugmentation {X : ReducedSimplicialBar.{u}} (E : CoherentTwoSidedBar X) :
    coherentTwoSidedRealization E ⟶ realize (realizedRows X).space :=
  realizeMap (Functor.whiskerRight E.augmentation (SSet.toTop ⋙ kifyFunctor))

def kifyForget : kifyFunctor.{u} ⟶ 𝟭 TopCat.{u} where
  app A := @TopCat.ofHom (TopologyModelSpec.kification A) A (TopologyModelSpec.kification A).str A.str
    ⟨fun x ↦ x, continuous_from_kification (A := A) (B := A) continuous_id⟩
  naturality _ _ _ := by ext x; rfl

/-- Applying singular simplices in every degree gives a bisimplicial model
for the strict bar, with the usual comparison from singular realization. -/
def singularBar (M : TopologicalMonoid.{u}) : ReducedSimplicialBar.{u} where
  rows := (reducedBar M).space ⋙ TopCat.toSSet
  zeroUnique n := by
    let Z := (reducedBar M).space.obj (op ⦋0⦌)
    let e := TopCat.toSSetObjEquiv Z n
    exact
      { default := e.symm (ContinuousMap.const _ (reducedBar M).zero)
        uniq := fun x ↦ e.injective (by
          ext t
          change e x t = e (e.symm _) t
          rw [Equiv.apply_symm_apply]
          exact (reducedBar M).eq_zero _) }

def singularRowsComparison (A : SimplicialSpace.{u}) :
    (A ⋙ TopCat.toSSet ⋙ SSet.toTop ⋙ kifyFunctor) ⟶ A where
  app n := kifyForget.app _ ≫ sSetTopAdj.counit.app (A.obj n)
  naturality m n f := by
    let T := TopCat.toSSet ⋙ SSet.toTop
    change kifyFunctor.map (T.map (A.map f)) ≫
        (kifyForget.app (T.obj (A.obj n)) ≫ sSetTopAdj.counit.app (A.obj n)) =
      (kifyForget.app (T.obj (A.obj m)) ≫ sSetTopAdj.counit.app (A.obj m)) ≫ A.map f
    rw [kifyForget.naturality_assoc]
    simp only [Category.assoc]
    exact congrArg (fun g ↦ kifyForget.app (T.obj (A.obj m)) ≫ g)
      (sSetTopAdj.counit.naturality (A.map f))

def singularBarComparison (M : TopologicalMonoid.{u}) :
    (realizedRows (singularBar M)).space ⟶ (reducedBar M).space :=
  singularRowsComparison (reducedBar M).space

namespace MonoidalString

/-- Evaluate the only nondegenerate interval in degree one. -/
def evalOne (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    MonoidalString C ⦋1⦌ ⥤ C :=
  eval 1 ⋙ Pi.eval (fun _ : Fin 1 ↦ C) 0

def finOneEquivalence (C : Type u) [Category.{u} C] :
    (Fin 1 → C) ≌ C where
  functor := Pi.eval (fun _ : Fin 1 ↦ C) 0
  inverse := CategoryTheory.Functor.pi' (fun _ : Fin 1 ↦ 𝟭 C)
  unitIso := NatIso.ofComponents (fun x ↦
    { hom := fun i ↦ eqToHom (congrArg x (Subsingleton.elim i 0))
      inv := fun i ↦ eqToHom (congrArg x (Subsingleton.elim 0 i))
      hom_inv_id := by funext i; simp
      inv_hom_id := by funext i; simp })
    (by intro x y f; funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by simp; exact Category.id_comp _

/-- The first row represents the classifying space of the original category. -/
def firstRowEquivalence (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    MonoidalString C ⦋1⦌ ≌ C :=
  (segalEquivalence C 1).trans (finOneEquivalence C)

end MonoidalString

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

open MonoidalCategory

namespace MonoidalString

variable (C : Type u) [Category.{u} C] [MonoidalCategory C]

/-- Choose the degenerate interval as the lift of the unit. -/
def firstRowObject (x : C) : MonoidalString C ⦋1⦌ :=
  if x = 𝟙_ C then unit C ⦋1⦌ else (firstRowEquivalence C).inverse.obj x

def firstRowObjectIso (x : C) : (evalOne C).obj (firstRowObject C x) ≅ x :=
  if h : x = 𝟙_ C then
    (evalOne C).mapIso (eqToIso (ite_eq_left h)) ≪≫ eqToIso h.symm
  else
    (evalOne C).mapIso (eqToIso (ite_eq_right h)) ≪≫ (firstRowEquivalence C).counitIso.app x

/-- A based-on-the-unit inverse to evaluation in degree one. -/
def firstRowLift : C ⥤ MonoidalString C ⦋1⦌ where
  obj := firstRowObject C
  map {x y} f := (firstRowEquivalence C).functor.preimage
    ((firstRowObjectIso C x).hom ≫ f ≫ (firstRowObjectIso C y).inv)
  map_id x := (firstRowEquivalence C).functor.map_injective (by simp)
  map_comp f g := (firstRowEquivalence C).functor.map_injective (by simp)

def firstRowLiftIso : firstRowLift C ⋙ evalOne C ≅ 𝟭 C :=
  NatIso.ofComponents (firstRowObjectIso C) (by
    intro x y f
    change (firstRowEquivalence C).functor.map ((firstRowLift C).map f) ≫
      (firstRowObjectIso C y).hom = (firstRowObjectIso C x).hom ≫ f
    simp [firstRowLift])

end MonoidalString

/-- Realizing the lift gives the comparison from the original classifying
space to the first space of the coherent bar diagram. -/
def monoidalFirstRowComparison (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    TopologyModelSpec.kification (TopologyModelSpec.classifyingSpace.obj (Cat.of C)) ⟶
      (monoidalCategorySpace C).space.obj (op ⦋1⦌) :=
  kifyFunctor.map (SSet.toTop.map (nerveMap (MonoidalString.firstRowLift C)))

def monoidalFirstRowWeakEquivalence : Prop :=
  ∀ (C : Type u) [Category.{u} C] [MonoidalCategory C],
    TopologyModelSpec.IsWeakEquivalence (monoidalFirstRowComparison C).hom

/-- The group-completion map on the classifying space, using its compactly
generated topology. -/
def monoidalClassifyingUnit (C : Type u) [Category.{u} C] [MonoidalCategory C] :
    C(TopologyModelSpec.kification (TopologyModelSpec.classifyingSpace.obj (Cat.of C)),
      groupCompletion (monoidalCategorySpace C)) :=
  (monoidalCategoryUnit C).comp (monoidalFirstRowComparison C).hom

theorem realizeMap_identity (X : SimplicialSpace.{u}) :
    realizeMap (𝟙 X) = 𝟙 (realize X) := by
  have h : realizationDiagramMap (𝟙 X) = 𝟙 (realizationDiagram X) := by
    ext n m x
    rfl
  exact (congrArg coend.map h).trans (coend.map_id)

theorem realizeMap_composition {X Y Z : SimplicialSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    realizeMap (f ≫ g) = realizeMap f ≫ realizeMap g := by
  have h : realizationDiagramMap (f ≫ g) = realizationDiagramMap f ≫ realizationDiagramMap g := by
    ext n m x
    rfl
  exact (congrArg coend.map h).trans (coend.map_comp _ _).symm

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

open MonoidalCategory

def realizedAugmentation (M : TopologicalMonoid.{u}) (T : BarModules M) :
    realize (twoSidedBar M T) ⟶ realize (reducedBar M).space :=
  realizeMap (augmentation M T)

def barCharacteristicRelation : Prop :=
  ∀ (X : SimplicialSpace.{u}) {m n : SimplexCategory} (α : m ⟶ n)
    (x : X.obj (op n)) (t : simplex.obj m),
    characteristic X m (X.map α.op x, t) =
      characteristic X n (x, simplex.map α t)

def barCharacteristicNaturality : Prop :=
  ∀ {X Y : SimplicialSpace.{u}} (f : X ⟶ Y)
    (n : SimplexCategory) (x : X.obj (op n)) (t : simplex.obj n),
    realizeMap f (characteristic X n (x, t)) =
      characteristic Y n (f.app (op n) x, t)

def barRealizationFunctor : SimplicialSpace.{u} ⥤ TopCat.{u} where
  obj := realize
  map := realizeMap
  map_id := realizeMap_identity
  map_comp := realizeMap_composition

def strictMonoidalSpaceUnit : Prop :=
  ∀ M : TopologicalMonoid.{u},
    strictCompletionUnit M (@One.one _ M.monoid.toOne) =
      TopologyModelSpec.loopBasepoint (basepoint (reducedBar M))

def categoryUnitAtUnit : Prop :=
  ∀ (C : Type u) [Category.{u} C] [MonoidalCategory C],
    monoidalClassifyingUnit C (TopologyModelSpec.classifyingVertex (𝟙_ C)) =
      TopologyModelSpec.loopBasepoint (basepoint (monoidalCategorySpace C))

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

attribute [local instance] kification_cg TopologicalMonoid.monoid

/-- The compactly generated (n)-fold power of the monoid. -/
abbrev barPower (M : TopologicalMonoid.{u}) (n : ℕ) : TopCat.{u} :=
  TopologyModelSpec.kification (TopCat.of (Fin n → M.space))

/-- With trivial actions the two boundary coordinates are singletons. -/
def reducedBarPower (M : TopologicalMonoid.{u}) (n : ℕ) :
    (reducedBar M).space.obj (op ⦋n⦌) ≃ₜ barPower M n where
  toFun p := p.2.1
  invFun a := (PUnit.unit, a, PUnit.unit)
  left_inv := by rintro ⟨⟨⟩, a, ⟨⟩⟩; rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_into_kification (A := barLevel M (trivialModules M) n)
      (B := TopCat.of (Fin n → M.space))
    exact continuous_from_kification
      (A := TopCat.of (PUnit.{u + 1} × (Fin n → M.space) × PUnit.{u + 1}))
      (B := TopCat.of (Fin n → M.space)) (continuous_fst.comp continuous_snd)
  continuous_invFun := by
    apply continuous_into_kification (A := barPower M n)
      (B := TopCat.of (PUnit.{u + 1} × (Fin n → M.space) × PUnit.{u + 1}))
    exact continuous_from_kification (A := TopCat.of (Fin n → M.space))
      (B := TopCat.of (PUnit.{u + 1} × (Fin n → M.space) × PUnit.{u + 1}))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))

/-- The left action alone, with the right module taken to be a point. -/
def leftBarModules (M : TopologicalMonoid.{u}) (L : TopCat.{u}) (a : MulAction M.space L)
    (h : Continuous[(kProd M.space L).str, L.str]
      (fun p ↦ @SMul.smul _ _ a.toSMul p.1 p.2)) : BarModules M where
  right := (trivialModules M).right
  left := L
  rightAction := (trivialModules M).rightAction
  leftAction := a
  continuous_right := (trivialModules M).continuous_right
  continuous_left := h

namespace MonoidalString

open MonoidalCategory

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- Evaluation after change of monoidal category uses the normalized
monoidal comparison at each edge. -/
def evalOneMapIso : mapCategory F ⋙ evalOne D ≅ evalOne C ⋙ F :=
  NatIso.ofComponents (fun X ↦ normalizedIso F ((evalOne C).obj X)) (by
    intro X Y f
    change ((normalizedIso F ((evalOne C).obj X)).hom ≫ F.map ((evalOne C).map f) ≫
      (normalizedIso F ((evalOne C).obj Y)).inv) ≫ (normalizedIso F ((evalOne C).obj Y)).hom =
      (normalizedIso F ((evalOne C).obj X)).hom ≫ F.map ((evalOne C).map f)
    simp)

/-- The two lifts associated to a strong monoidal functor agree up to
the canonical natural isomorphism. -/
def firstRowLiftMapIso : firstRowLift C ⋙ mapCategory F ≅ F ⋙ firstRowLift D := by
  let E := (firstRowEquivalence D).functor
  have e₁ : (firstRowLift C ⋙ mapCategory F) ⋙ E ≅ F :=
    Functor.isoWhiskerLeft (firstRowLift C) (evalOneMapIso F) ≪≫
      Functor.isoWhiskerRight (firstRowLiftIso C) F
  have e₂ : (F ⋙ firstRowLift D) ⋙ E ≅ F :=
    Functor.isoWhiskerLeft F (firstRowLiftIso D)
  exact CategoryTheory.Functor.fullyFaithfulCancelRight E (e₁ ≪≫ e₂.symm)

end MonoidalString

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

/-- The same bar with both simplicial directions displayed, for use
with the diagonal realization and double chain complexes. -/
def barBisimplicialSet (X : ReducedSimplicialBar.{u}) :
    TopologyModelSpec.BisimplicialSet.{u} :=
  Functor.uncurry.obj X.rows

def barBisimplicialMap {X Y : ReducedSimplicialBar.{u}} (f : X.rows ⟶ Y.rows) :
    barBisimplicialSet X ⟶ barBisimplicialSet Y :=
  Functor.uncurry.map f

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

/-- The product comparison in the categorical bar is restriction to the
actual consecutive edges of the simplex. -/
def monoidalCategorySegalCoordinates : Prop :=
  ∀ (C : Type u) [Category.{u} C] [MonoidalCategory C] (n : ℕ) (i : Fin n),
    MonoidalString.restrict (SimplexCategory.mkOfSucc i) ⋙ MonoidalString.evalOne C =
      MonoidalString.eval n ⋙ Pi.eval (fun _ : Fin n ↦ C) i

end KTheoryFoundations.ReducedBarSpec

namespace KTheoryFoundations.ReducedBarSpec

open MonoidalCategory CartesianMonoidalCategory

section ModulePullback

variable {X : ReducedSimplicialBar.{u}}
  (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)

/-- The two-sided chart with the actual base row as its middle coordinate. -/
def coherentTwoSidedChart (n : SimplexCategory) :
    (barModulePullback R L).obj (op n) ⟶ R.space ⊗ (X.rows.obj (op n) ⊗ L.space) :=
  lift ((barRightProjection R L).app _ ≫ R.vertex 0)
    (lift ((coherentTwoSidedBar R L).augmentation.app _)
      ((barLeftProjection R L).app _ ≫ L.vertex (Fin.last n.len)))

/-- In degree zero the common base is a point. The projection to the two
module spaces therefore identifies the zero row with their product. -/
def coherentTwoSidedZeroIso : (barModulePullback R L).obj (op ⦋0⦌) ≅ R.space ⊗ L.space where
  hom := lift (pullback.fst _ _) (pullback.snd _ _)
  inv := pullback.lift (fst _ _) (snd _ _) (by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro p
    exact ((X.zeroUnique k).uniq _).trans ((X.zeroUnique k).uniq _).symm)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Maps of the two modules over the same base map give an induced map of
their two-sided bars. -/
def coherentTwoSidedBarMap {Y : ReducedSimplicialBar.{u}}
    {R' : BarModuleDiagram Y .right} {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap) :
    barModulePullback R L ⟶ barModulePullback R' L' where
  app n := pullback.map _ _ _ _ (r.map.app n) (l.map.app n) (baseMap.app n)
    (r.app_over n).symm (l.app_over n).symm
  naturality m n f := by
    apply pullback.hom_ext
    · simp only [barModulePullback, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        r.map.naturality]
    · simp only [barModulePullback, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        l.map.naturality]

end ModulePullback

def trivialBarSpineIso (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    segalTarget X n ⊗ X.rows.obj (op ⦋0⦌) ≅ segalTarget X n :=
  NatIso.ofComponents (fun k ↦
    { hom := ↾Prod.fst
      inv := ↾fun p ↦ (p, (X.zeroUnique k).default)
      hom_inv_id := by
        ext p
        exact Prod.ext rfl ((X.zeroUnique k).uniq p.2).symm
      inv_hom_id := rfl }) (by intro k k' f; ext p; rfl)

section LeftBar

variable {X : ReducedSimplicialBar.{u}} (L : BarModuleDiagram X .left)

/-- The bar of a prescribed coherent left module with the right module a point. -/
abbrev coherentLeftBar : CoherentTwoSidedBar X :=
  coherentTwoSidedBar (BarModuleDiagram.trivial X .right) L

/-- The degreewise projections identify `B(*,M,L)` with the given augmented
left action diagram. The identification uses no fibrancy assumption on `L`. -/
def coherentLeftBarIso : (coherentLeftBar L).rows ≅ L.rows := by
  let p := barLeftProjection (BarModuleDiagram.trivial X .right) L
  haveI (n : SimplexCategoryᵒᵖ) : IsIso (p.app n) := by
    change IsIso (pullback.snd (𝟙 (X.rows.obj n)) (L.augmentation.app n))
    infer_instance
  letI := NatIso.isIso_of_isIso_app p
  exact asIso p

def leftBarSpineIso (n : ℕ) : ReducedBarSpec.twoSidedSegalTarget (coherentLeftBar L) n ≅
    ReducedBarSpec.segalTarget X n ⊗ L.space :=
  NatIso.ofComponents (fun k ↦
    { hom := ↾Prod.snd
      inv := ↾fun p ↦ ((X.zeroUnique k).default, p)
      hom_inv_id := by
        ext p
        exact Prod.ext ((X.zeroUnique k).uniq p.1).symm rfl
      inv_hom_id := rfl }) (by intro k k' f; ext p; rfl)

end LeftBar

section RightBar

variable {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right)

/-- The bar of a prescribed coherent right module with the left module a point. -/
abbrev coherentRightBar : CoherentTwoSidedBar X :=
  coherentTwoSidedBar R (BarModuleDiagram.trivial X .left)

def coherentRightBarIso : (coherentRightBar R).rows ≅ R.rows := by
  let p := barRightProjection R (BarModuleDiagram.trivial X .left)
  haveI (n : SimplexCategoryᵒᵖ) : IsIso (p.app n) := by
    change IsIso (pullback.fst (R.augmentation.app n) (𝟙 (X.rows.obj n)))
    infer_instance
  letI := NatIso.isIso_of_isIso_app p
  exact asIso p

def rightBarSpineIso (n : ℕ) : twoSidedSegalTarget (coherentRightBar R) n ≅
    segalTarget X n ⊗ R.space :=
  NatIso.ofComponents (fun k ↦
    { hom := ↾fun p ↦ (p.2.1, p.1)
      inv := ↾fun p ↦ (p.2, p.1, (X.zeroUnique k).default)
      hom_inv_id := by
        ext p
        exact Prod.ext rfl (Prod.ext rfl ((X.zeroUnique k).uniq p.2.2).symm)
      inv_hom_id := rfl }) (by intro k k' f; ext p; rfl)

end RightBar

section RegularModule

def appendLastMap {m n : SimplexCategory} (f : m ⟶ n) :
    ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last (n.len + 1)) (fun i ↦ (f.toOrderHom i).castSucc)
      monotone' := by
        intro i j h
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          exact Fin.le_last _
        | cast j =>
          cases i using Fin.lastCases with
          | last => simp at h
          | cast i => simpa using f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp h) }

@[simp]
theorem appendLastMap_last {m n : SimplexCategory} (f : m ⟶ n) :
    (appendLastMap f).toOrderHom (Fin.last (m.len + 1)) = Fin.last (n.len + 1) := by
  simp [appendLastMap]

@[simp]
theorem appendLastMap_castSucc {m n : SimplexCategory} (f : m ⟶ n)
    (i : Fin (m.len + 1)) :
    (appendLastMap f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  simp [appendLastMap]

/-- The simplex operator that adds a final vertex and keeps that vertex fixed. -/
private def appendLastVertex : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map f := appendLastMap f
  map_id n := by
    ext i : 3
    cases i using Fin.lastCases <;> simp
  map_comp f g := by
    ext i : 3
    cases i using Fin.lastCases <;> simp

def includeBeforeLast (n : SimplexCategory) : n ⟶ appendLastVertex.obj n :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h ↦ h⟩

private theorem includeBeforeLast_natural {m n : SimplexCategory} (f : m ⟶ n) :
    f ≫ includeBeforeLast n = includeBeforeLast m ≫ appendLastVertex.map f := by
  ext i : 3
  change (f.toOrderHom i).castSucc = (appendLastMap f).toOrderHom i.castSucc
  rw [appendLastMap_castSucc]

/-- The regular left action of a coherent monoidal space. There is one
extra, final monoid entry. Restriction along an operator fixes the final
vertex, and the augmentation forgets that extra entry. -/
def regularCoherentLeftModule (X : ReducedSimplicialBar.{u}) : BarModuleDiagram X .left where
  rows := appendLastVertex.op ⋙ X.rows
  augmentation :=
    { app := fun n ↦ X.rows.map (includeBeforeLast n.unop).op
      naturality m n f := by
        change X.rows.map (appendLastVertex.map f.unop).op ≫
            X.rows.map (includeBeforeLast n.unop).op =
          X.rows.map (includeBeforeLast m.unop).op ≫ X.rows.map f
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun g ↦ X.rows.map g.op) (includeBeforeLast_natural f.unop).symm }

def splitFinalBarEdge (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    ReducedBarSpec.segalTarget X (n + 1) ≅
      ReducedBarSpec.segalTarget X n ⊗ X.rows.obj (op ⦋1⦌) :=
  NatIso.ofComponents (fun k ↦
    { hom := ↾fun x ↦ (fun i ↦ x i.castSucc, x (Fin.last n))
      inv := ↾fun p ↦ Fin.snoc p.1 p.2
      hom_inv_id := by
        ext x
        exact Fin.snoc_init_self x
      inv_hom_id := by ext p; simp }) (by intro k k' f; ext x; rfl)

end RegularModule

private def modulesOnSide (M : TopologicalMonoid.{u}) (T : BarModules M) (side : BarSide) :
    BarModules M :=
  match side with
  | BarSide.right =>
    { T with
      left := (trivialModules M).left
      leftAction := (trivialModules M).leftAction
      continuous_left := (trivialModules M).continuous_left }
  | BarSide.left => leftBarModules M T.left T.leftAction T.continuous_left

/-- The one-sided diagrams of the strict bar, with the specified action on
the chosen endpoint. Singularization preserves the augmentation and faces. -/
def singularBarModule (M : TopologicalMonoid.{u}) (T : BarModules M) (side : BarSide) :
    BarModuleDiagram (singularBar M) side where
  rows := twoSidedBar M (modulesOnSide M T side) ⋙ TopCat.toSSet
  augmentation := Functor.whiskerRight (augmentation M (modulesOnSide M T side)) TopCat.toSSet

section DerivedBar

open scoped unitInterval

open DerivedBarSegalComparisonSpec (kRealization powerProjection topologicalPower)

namespace BarModuleDiagram

variable {X : ReducedSimplicialBar.{u}} {side : BarSide}

abbrev realizedRows (P : BarModuleDiagram X side) : SimplicialSpace.{u} :=
  P.rows ⋙ kRealization

def realizedAugmentation (P : BarModuleDiagram X side) : P.realizedRows ⟶
    (ReducedBarSpec.realizedRows X).space :=
  Functor.whiskerRight P.augmentation kRealization

def Hom.realizedMap {Y : ReducedSimplicialBar.{u}} {P : BarModuleDiagram X side}
    {Q : BarModuleDiagram Y side} {baseMap : X.rows ⟶ Y.rows} (f : P.Hom Q baseMap) :
    P.realizedRows ⟶ Q.realizedRows :=
  Functor.whiskerRight f.map kRealization

@[reassoc]
theorem Hom.realizedMap_app_over {Y : ReducedSimplicialBar.{u}} {P : BarModuleDiagram X side}
    {Q : BarModuleDiagram Y side} {baseMap : X.rows ⟶ Y.rows} (f : P.Hom Q baseMap) (n) :
    f.realizedMap.app n ≫ Q.realizedAugmentation.app n =
      P.realizedAugmentation.app n ≫ kRealization.map (baseMap.app n) := by
  simpa only [realizedMap, realizedAugmentation, Functor.whiskerRight_app, Functor.map_comp] using
    congrArg (fun h ↦ kRealization.map h) (f.app_over n)

end BarModuleDiagram

variable {X : ReducedSimplicialBar.{u}}
    (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)

/-- The degreewise mapping-path pullback gives a bar model for the prescribed
actions on arbitrary simplicial-space presentations. The path records the
identification between their images in the monoidal bar. -/
def derivedCoherentTwoSidedRows : SimplicialSpace.{u} where
  obj n := PathPullbackSpec.space (R.realizedAugmentation.app n) (L.realizedAugmentation.app n)
  map f := PathPullbackSpec.map (R.realizedRows.map f) (L.realizedRows.map f)
    ((realizedRows X).space.map f)
    (R.realizedAugmentation.naturality f).symm (L.realizedAugmentation.naturality f).symm
  map_id n := by
    ext p
    apply Subtype.ext
    change (R.realizedRows.map (𝟙 n) p.val.1, L.realizedRows.map (𝟙 n) p.val.2.1,
      ((realizedRows X).space.map (𝟙 n)).hom.comp p.val.2.2) = p.val
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun h : R.realizedRows.obj n ⟶ R.realizedRows.obj n ↦ h p.val.1)
        (R.realizedRows.map_id n)
    · exact congrArg (fun h : L.realizedRows.obj n ⟶ L.realizedRows.obj n ↦ h p.val.2.1)
        (L.realizedRows.map_id n)
    · exact congrArg
        (fun h : (realizedRows X).space.obj n ⟶ (realizedRows X).space.obj n ↦
          h.hom.comp p.val.2.2) ((realizedRows X).space.map_id n)
  map_comp f g := by
    ext p
    apply Subtype.ext
    change (R.realizedRows.map (f ≫ g) p.val.1, L.realizedRows.map (f ≫ g) p.val.2.1,
      ((realizedRows X).space.map (f ≫ g)).hom.comp p.val.2.2) = _
    simp only [Functor.map_comp]
    rfl

/-- Projection to the right module diagram preserves every action face. -/
def derivedBarRightProjection : derivedCoherentTwoSidedRows R L ⟶ R.realizedRows where
  app n := @TopCat.ofHom _ _ ((derivedCoherentTwoSidedRows R L).obj n).str
    (R.realizedRows.obj n).str ⟨fun p ↦ p.val.1, by
      apply ReducedBarSpec.continuous_from_kification (B := R.realizedRows.obj n)
        (A := PathPullbackSpec.subspace (R.realizedAugmentation.app n) (L.realizedAugmentation.app n))
      exact continuous_fst.comp continuous_subtype_val⟩
  naturality _ _ _ := by ext p; rfl

/-- Projection to the left module diagram preserves every action face. -/
def derivedBarLeftProjection : derivedCoherentTwoSidedRows R L ⟶ L.realizedRows where
  app n := @TopCat.ofHom _ _ ((derivedCoherentTwoSidedRows R L).obj n).str
    (L.realizedRows.obj n).str ⟨fun p ↦ p.val.2.1, by
      apply ReducedBarSpec.continuous_from_kification (B := L.realizedRows.obj n)
        (A := PathPullbackSpec.subspace (R.realizedAugmentation.app n) (L.realizedAugmentation.app n))
      exact (continuous_fst.comp continuous_snd).comp continuous_subtype_val⟩
  naturality _ _ _ := by ext p; rfl

/-- The rowwise paths identify the two base labels of the derived pullback. -/
def derivedBarPath (n : SimplexCategoryᵒᵖ) (p : (derivedCoherentTwoSidedRows R L).obj n) :
    Path ((derivedBarRightProjection R L ≫ R.realizedAugmentation).app n p)
      ((derivedBarLeftProjection R L ≫ L.realizedAugmentation).app n p) :=
  ⟨p.val.2.2, p.property.1, p.property.2⟩

def derivedBarAugmentationRows : derivedCoherentTwoSidedRows R L ⟶ (realizedRows X).space :=
  derivedBarRightProjection R L ≫ R.realizedAugmentation

/-- In degree zero the reduced base has a single point, with its constant path. -/
def derivedTwoSidedZeroIso : (derivedCoherentTwoSidedRows R L).obj (op ⦋0⦌) ≅
    kProd (kRealization.obj R.space) (kRealization.obj L.space) := by
  let A := R.realizedRows.obj (op ⦋0⦌)
  let B := L.realizedRows.obj (op ⦋0⦌)
  let H := PathPullbackSpec.subspace (R.realizedAugmentation.app (op ⦋0⦌))
    (L.realizedAugmentation.app (op ⦋0⦌))
  let D := (derivedCoherentTwoSidedRows R L).obj (op ⦋0⦌)
  let P := kProd A B
  let q := (realizedRows X).zero
  refine TopCat.isoOfHomeo (X := D) (Y := P) {
    toFun := fun p ↦ (p.val.1, p.val.2.1)
    invFun := fun p ↦ ⟨(p.1, p.2, ContinuousMap.const I q),
      ((realizedRows X).eq_zero (R.realizedAugmentation.app (op ⦋0⦌) p.1)).symm,
      ((realizedRows X).eq_zero (L.realizedAugmentation.app (op ⦋0⦌) p.2)).symm⟩
    left_inv := ?_
    right_inv := fun _ ↦ rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext fun t ↦ ((realizedRows X).eq_zero _).symm))
  · have hD : @CompactlyGeneratedSpace D D.str := kification_cg H
    apply @continuous_into_kification D (TopCat.of (A × B)) hD
    exact ((derivedBarRightProjection R L).app _).hom.continuous.prodMk
      ((derivedBarLeftProjection R L).app _).hom.continuous
  · have hP : @CompactlyGeneratedSpace P P.str := kification_cg (TopCat.of (A × B))
    apply @continuous_into_kification P H hP
    apply continuous_from_kification (A := TopCat.of (A × B)) (B := H)
    exact (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).subtype_mk _

/-- The simplicial-space coend of the degreewise path pullbacks. -/
def derivedCoherentTwoSidedRealization : TopCat.{u} :=
  realize (derivedCoherentTwoSidedRows R L)

/-- The realized augmentation of the degreewise homotopy-pullback model. -/
def derivedCoherentBarAugmentation : derivedCoherentTwoSidedRealization R L ⟶
    realize (realizedRows X).space :=
  realizeMap (derivedBarAugmentationRows R L)

/-- The compactly generated power of the realized monoidal space. -/
abbrev realizedBarPower (X : ReducedSimplicialBar.{u}) (n : ℕ) : TopCat.{u} :=
  topologicalPower ((realizedRows X).space.obj (op ⦋1⦌)) n

/-- The comparison applies each realized power projection to the spine. -/
def realizedBarPowerComparison (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    kRealization.obj (segalTarget X n) ⟶ realizedBarPower X n :=
  let A := kRealization.obj (segalTarget X n)
  let M := (realizedRows X).space.obj (op ⦋1⦌)
  let B := TopCat.of (Fin n → M)
  @TopCat.ofHom A (realizedBarPower X n) A.str (realizedBarPower X n).str
    ⟨fun x i ↦ kRealization.map (powerProjection (X.rows.obj (op ⦋1⦌)) i) x, by
      have hA : @CompactlyGeneratedSpace A A.str := kification_cg (SSet.toTop.obj (segalTarget X n))
      apply @continuous_into_kification A B hA
      exact continuous_pi fun i ↦ (kRealization.map (powerProjection _ i)).hom.continuous⟩

def realizedBarSegalMap (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    (realizedRows X).space.obj (op ⦋n⦌) ⟶ realizedBarPower X n :=
  kRealization.map (segalMap X n) ≫ realizedBarPowerComparison X n

def derivedBarSpineChart (n : ℕ) : (derivedCoherentTwoSidedRows R L).obj (op ⦋n⦌) ⟶
    kProd (kRealization.obj R.space)
      (kProd (kRealization.obj (segalTarget X n)) (kRealization.obj L.space)) :=
  DerivedBarSegalComparisonSpec.chart (R.augmentation.app _) (L.augmentation.app _)
    (segalMap X n) (R.vertex (BarSide.right.input ⦋n⦌)) (L.vertex (BarSide.left.input ⦋n⦌))

/-- The two marked module spaces and the power of the monoidal space in degree n. -/
def derivedTwoSidedSegalMap (n : ℕ) : (derivedCoherentTwoSidedRows R L).obj (op ⦋n⦌) ⟶
    kProd (kRealization.obj R.space) (kProd (realizedBarPower X n) (kRealization.obj L.space)) :=
  derivedBarSpineChart R L n ≫ kProdMap (𝟙 _) (kProdMap (realizedBarPowerComparison X n) (𝟙 _))

def derivedBarRightVertex {n : SimplexCategory} (i : Fin (n.len + 1)) :
    (derivedCoherentTwoSidedRows R L).obj (op n) ⟶ kRealization.obj R.space :=
  (derivedBarRightProjection R L).app (op n) ≫ kRealization.map (R.vertex i)

def derivedBarLeftVertex {n : SimplexCategory} (i : Fin (n.len + 1)) :
    (derivedCoherentTwoSidedRows R L).obj (op n) ⟶ kRealization.obj L.space :=
  (derivedBarLeftProjection R L).app (op n) ≫ kRealization.map (L.vertex i)

/-- A continuous family of paths from the right base label to the left base label. -/
def derivedBarBaseHomotopy (n : SimplexCategoryᵒᵖ) :
    ((derivedBarAugmentationRows R L).app n).hom.Homotopy
      ((derivedBarLeftProjection R L ≫ L.realizedAugmentation).app n).hom where
  toFun p := p.2.val.2.2 p.1
  continuous_toFun := by
    let A := PathPullbackSpec.subspace (R.realizedAugmentation.app n) (L.realizedAugmentation.app n)
    have hp : Continuous (fun p : (derivedCoherentTwoSidedRows R L).obj n ↦ p.val.2.2) :=
      continuous_from_kification (A := A) (B := TopCat.of C(I, (realizedRows X).space.obj n))
        ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)
    exact (hp.comp continuous_snd).eval continuous_fst
  map_zero_left p := p.property.1
  map_one_left p := p.property.2

/-- The induced map applies the two module maps and postcomposes the base path. -/
def derivedCoherentTwoSidedBarMap {Y : ReducedSimplicialBar.{u}}
    {R' : BarModuleDiagram Y .right} {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap) :
    derivedCoherentTwoSidedRows R L ⟶ derivedCoherentTwoSidedRows R' L' where
  app n := PathPullbackSpec.map (r.realizedMap.app n) (l.realizedMap.app n)
    (kRealization.map (baseMap.app n)) (r.realizedMap_app_over n).symm
    (l.realizedMap_app_over n).symm
  naturality m n f := by
    ext p
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun h : R.realizedRows.obj m ⟶ R'.realizedRows.obj n ↦ h p.val.1)
        (r.realizedMap.naturality f)
    · exact congrArg (fun h : L.realizedRows.obj m ⟶ L'.realizedRows.obj n ↦ h p.val.2.1)
        (l.realizedMap.naturality f)
    · exact congrArg (fun h : (realizedRows X).space.obj m ⟶ (realizedRows Y).space.obj n ↦
        h.hom.comp p.val.2.2) ((realizedRowsMap baseMap).naturality f)

def derivedCoherentTwoSidedRealizationMap {Y : ReducedSimplicialBar.{u}}
    {R' : BarModuleDiagram Y .right} {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap) :
    derivedCoherentTwoSidedRealization R L ⟶ derivedCoherentTwoSidedRealization R' L' :=
  realizeMap (derivedCoherentTwoSidedBarMap R L r l)

end DerivedBar

section ActionCompatibility

def barProjectionOver : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left),
    barRightProjection R L ≫ R.augmentation = barLeftProjection R L ≫ L.augmentation

def coherentTwoSidedRightFace : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ), let E := coherentTwoSidedBar R L
    E.rows.map (SimplexCategory.δ (0 : Fin (n + 2))).op ≫
      E.rows.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ≫ E.rightProjection =
    E.rows.map (SimplexCategory.mkOfSucc (0 : Fin (n + 1))).op ≫
      (barRightProjection R L).app (op ⦋1⦌) ≫ R.action

def coherentTwoSidedLeftFace : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ), let E := coherentTwoSidedBar R L
    E.rows.map (SimplexCategory.δ (Fin.last (n + 1))).op ≫
      E.rows.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op ≫ E.leftProjection =
    E.rows.map (SimplexCategory.mkOfSucc (Fin.last n)).op ≫
      (barLeftProjection R L).app (op ⦋1⦌) ≫ L.action

def coherentTwoSidedSegalCoordinates : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ), twoSidedSegalMap (coherentTwoSidedBar R L) n =
    coherentTwoSidedChart R L ⦋n⦌ ≫ (R.space ◁ (segalMap X n ▷ L.space))

def coherentTwoSidedSegalHomotopy : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ), R.HasFibrantCharts → L.HasFibrantCharts →
    (MorphismProperty.monomorphisms SSet.{u}).rlp (segalMap X n) →
    let f := twoSidedSegalMap (coherentTwoSidedBar R L) n
    ∃ s, s ≫ f = 𝟙 _ ∧ Nonempty (SSet.Homotopy (𝟙 _) (f ≫ s))

def coherentTwoSidedBarMapOver : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    {Y : ReducedSimplicialBar.{u}} {R' : BarModuleDiagram Y .right}
    {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap),
    coherentTwoSidedBarMap R L r l ≫ (coherentTwoSidedBar R' L').augmentation =
      (coherentTwoSidedBar R L).augmentation ≫ baseMap

def coherentLeftBarIsoOver : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (L : BarModuleDiagram X .left),
    (coherentLeftBarIso L).hom ≫ L.augmentation = (coherentLeftBar L).augmentation

def coherentLeftBarSegal : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (L : BarModuleDiagram X .left),
    IsSegal X → L.IsSegal → IsTwoSidedSegal (coherentLeftBar L)

def coherentRightBarIsoOver : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right),
    (coherentRightBarIso R).hom ≫ R.augmentation = (coherentRightBar R).augmentation

def coherentRightBarSegal : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right),
    IsSegal X → R.IsSegal → IsTwoSidedSegal (coherentRightBar R)

def regularLeftAction : Prop :=
  ∀ X : ReducedSimplicialBar.{u},
    (regularCoherentLeftModule X).action = X.rows.map (SimplexCategory.δ (1 : Fin 3)).op

def regularLeftSegal : Prop :=
  ∀ X : ReducedSimplicialBar.{u}, IsSegal X → (regularCoherentLeftModule X).IsSegal

open scoped unitInterval in
def derivedBarPathNaturality : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (p : (derivedCoherentTwoSidedRows R L).obj m) (t : I),
    derivedBarPath R L n ((derivedCoherentTwoSidedRows R L).map f p) t =
      (realizedRows X).space.map f (derivedBarPath R L m p t)

end ActionCompatibility

section DerivedActionCompatibility

open DerivedBarSegalComparisonSpec (kRealization)
open scoped unitInterval

def realizedBarPowerComparisonIso : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (n : ℕ), IsIso (realizedBarPowerComparison X n)

def realizedBarSegal : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X → ∀ n,
    TopologyModelSpec.IsWeakEquivalence (realizedBarSegalMap X n).hom

def derivedTwoSidedSegal : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left),
    IsSegal X → R.IsSegal → L.IsSegal → ∀ n,
      TopologyModelSpec.IsWeakEquivalence (derivedTwoSidedSegalMap R L n).hom

def derivedTwoSidedSegalCoordinates : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ) (p : (derivedCoherentTwoSidedRows R L).obj (op ⦋n⦌)),
    let c := derivedTwoSidedSegalMap R L n p
    c.1 = derivedBarRightVertex R L (n := ⦋n⦌) 0 p ∧
    (∀ i : Fin n, c.2.1 i = (realizedRows X).space.map (SimplexCategory.mkOfSucc i).op
      ((derivedBarAugmentationRows R L).app (op ⦋n⦌) p)) ∧
    c.2.2 = derivedBarLeftVertex R L (n := ⦋n⦌) (Fin.last n) p

def derivedTwoSidedVertices : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)),
    (derivedCoherentTwoSidedRows R L).map f.op ≫ derivedBarRightVertex R L (n := m) i =
      derivedBarRightVertex R L (n := n) (f.toOrderHom i) ∧
    (derivedCoherentTwoSidedRows R L).map f.op ≫ derivedBarLeftVertex R L (n := m) i =
      derivedBarLeftVertex R L (n := n) (f.toOrderHom i)

/-- The first face applies the right action with its specified module and monoid inputs. -/
def derivedTwoSidedRightAction : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ) (p : (derivedCoherentTwoSidedRows R L).obj (op ⦋n + 1⦌)),
    let D := derivedCoherentTwoSidedRows R L
    let c := derivedTwoSidedSegalMap R L (n + 1) p
    let d := derivedTwoSidedSegalMap R L n (D.map (SimplexCategory.δ (0 : Fin (n + 2))).op p)
    let edge := D.map (SimplexCategory.mkOfSucc (0 : Fin (n + 1))).op p
    let r := (derivedBarRightProjection R L).app (op ⦋1⦌) edge
    kRealization.map (R.vertex (n := ⦋1⦌) 0) r = c.1 ∧
    R.realizedAugmentation.app (op ⦋1⦌) r = c.2.1 0 ∧
    kRealization.map R.action r = d.1 ∧ d.2.2 = c.2.2

/-- The last face applies the left action. The last edge of the stored path
identifies the displayed label with the label in the left action diagram. -/
def derivedTwoSidedLeftAction : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} (R : BarModuleDiagram X .right) (L : BarModuleDiagram X .left)
    (n : ℕ) (p : (derivedCoherentTwoSidedRows R L).obj (op ⦋n + 1⦌)),
    let D := derivedCoherentTwoSidedRows R L
    let c := derivedTwoSidedSegalMap R L (n + 1) p
    let d := derivedTwoSidedSegalMap R L n (D.map (SimplexCategory.δ (Fin.last (n + 1))).op p)
    let edge := D.map (SimplexCategory.mkOfSucc (Fin.last n)).op p
    let l := (derivedBarLeftProjection R L).app (op ⦋1⦌) edge
    let γ := derivedBarPath R L (op ⦋1⦌) edge
    kRealization.map (L.vertex (n := ⦋1⦌) 1) l = c.2.2 ∧
    γ 0 = c.2.1 (Fin.last n) ∧ γ 1 = L.realizedAugmentation.app (op ⦋1⦌) l ∧
    kRealization.map L.action l = d.2.2 ∧ d.1 = c.1

def derivedTwoSidedMapProjections : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} {R : BarModuleDiagram X .right}
    {L : BarModuleDiagram X .left} {R' : BarModuleDiagram Y .right}
    {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap),
    derivedCoherentTwoSidedBarMap R L r l ≫ derivedBarRightProjection R' L' =
      derivedBarRightProjection R L ≫ r.realizedMap ∧
    derivedCoherentTwoSidedBarMap R L r l ≫ derivedBarLeftProjection R' L' =
      derivedBarLeftProjection R L ≫ l.realizedMap

def derivedTwoSidedMapOver : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} {R : BarModuleDiagram X .right}
    {L : BarModuleDiagram X .left} {R' : BarModuleDiagram Y .right}
    {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap),
    derivedCoherentTwoSidedBarMap R L r l ≫ derivedBarAugmentationRows R' L' =
      derivedBarAugmentationRows R L ≫ realizedRowsMap baseMap

def derivedTwoSidedRealizationMapOver : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} {R : BarModuleDiagram X .right}
    {L : BarModuleDiagram X .left} {R' : BarModuleDiagram Y .right}
    {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap),
    derivedCoherentTwoSidedRealizationMap R L r l ≫ derivedCoherentBarAugmentation R' L' =
      derivedCoherentBarAugmentation R L ≫ realizeMap (realizedRowsMap baseMap)

def derivedTwoSidedMapPath : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} {R : BarModuleDiagram X .right}
    {L : BarModuleDiagram X .left} {R' : BarModuleDiagram Y .right}
    {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap) (n : SimplexCategoryᵒᵖ)
    (p : (derivedCoherentTwoSidedRows R L).obj n) (t : I),
    derivedBarPath R' L' n ((derivedCoherentTwoSidedBarMap R L r l).app n p) t =
      kRealization.map (baseMap.app n) (derivedBarPath R L n p t)

def derivedTwoSidedMapCoordinates : Prop :=
  ∀ {X Y : ReducedSimplicialBar.{u}} {R : BarModuleDiagram X .right}
    {L : BarModuleDiagram X .left} {R' : BarModuleDiagram Y .right}
    {L' : BarModuleDiagram Y .left} {baseMap : X.rows ⟶ Y.rows}
    (r : R.Hom R' baseMap) (l : L.Hom L' baseMap) (n : ℕ)
    (p : (derivedCoherentTwoSidedRows R L).obj (op ⦋n⦌)),
    let c := derivedTwoSidedSegalMap R L n p
    let d := derivedTwoSidedSegalMap R' L' n ((derivedCoherentTwoSidedBarMap R L r l).app _ p)
    d.1 = kRealization.map (r.map.app (op ⦋0⦌)) c.1 ∧
    (∀ i : Fin n, d.2.1 i = kRealization.map (baseMap.app (op ⦋1⦌)) (c.2.1 i)) ∧
    d.2.2 = kRealization.map (l.map.app (op ⦋0⦌)) c.2.2

end DerivedActionCompatibility

end KTheoryFoundations.ReducedBarSpec

/-! Declaration bindings -/

namespace KTheoryFoundations.ReducedBarSpec

def SimplicialSpaceType := type_of% (@SimplicialSpace)
def ReducedSpaceType := type_of% (@ReducedSpace)
def realizeType := type_of% (@realize)
def realizeMapType := type_of% (@realizeMap)
def barRealizationFunctorType := type_of% (@barRealizationFunctor)
def characteristicType := type_of% (@characteristic)
def basepointType := type_of% (@basepoint)
def edgeType := type_of% (@edge)
def groupCompletionType := type_of% (@groupCompletion)
def monoidalUnitType := type_of% (@monoidalUnit)
def completionUnitType := type_of% (@completionUnit)
def completionMapType := type_of% (@completionMap)
def TopologicalMonoidType := type_of% (@TopologicalMonoid)
def BarModulesType := type_of% (@BarModules)
def BarHomType := type_of% (@BarHom)
def barLevelType := type_of% (@barLevel)
def barOperatorType := type_of% (@barOperator)
def twoSidedBarType := type_of% (@twoSidedBar)
def twoSidedBarMapType := type_of% (@twoSidedBarMap)
def reducedBarType := type_of% (@reducedBar)
def reducedBarMapType := type_of% (@reducedBarMap)
def augmentationType := type_of% (@augmentation)
def realizedAugmentationType := type_of% (@realizedAugmentation)
def oneSimplexType := type_of% (@oneSimplex)
def strictCompletionUnitType := type_of% (@strictCompletionUnit)
def regularLeftModulesType := type_of% (@regularLeftModules)
def leftBarModulesType := type_of% (@leftBarModules)
def barPowerType := type_of% (@barPower)
def reducedBarPowerType := type_of% (@reducedBarPower)
def ReducedSimplicialBarType := type_of% (@ReducedSimplicialBar)
def IsSegalType := type_of% (@IsSegal)
def segalMapType := type_of% (@segalMap)
def realizedRowsType := type_of% (@realizedRows)
def realizedRowsMapType := type_of% (@realizedRowsMap)
def barBisimplicialSetType := type_of% (@barBisimplicialSet)
def barBisimplicialMapType := type_of% (@barBisimplicialMap)
def CoherentTwoSidedBarType := type_of% (@CoherentTwoSidedBar)
def IsTwoSidedSegalType := type_of% (@IsTwoSidedSegal)
def twoSidedSegalMapType := type_of% (@twoSidedSegalMap)
def coherentTwoSidedRealizationType := type_of% (@coherentTwoSidedRealization)
def coherentAugmentationType := type_of% (@coherentAugmentation)
def singularBarType := type_of% (@singularBar)
def singularBarComparisonType := type_of% (@singularBarComparison)
def MonoidalStringType := type_of% (@MonoidalString)
def monoidalBarCategoriesType := type_of% (@monoidalBarCategories)
def monoidalBarCategoriesMapType := type_of% (@monoidalBarCategoriesMap)
def monoidalCategoryBarType := type_of% (@monoidalCategoryBar)
def monoidalCategoryBarMapType := type_of% (@monoidalCategoryBarMap)
def monoidalCategorySpaceType := type_of% (@monoidalCategorySpace)
def monoidalCategorySpaceMapType := type_of% (@monoidalCategorySpaceMap)
def monoidalCategoryUnitType := type_of% (@monoidalCategoryUnit)
def monoidalFirstRowComparisonType := type_of% (@monoidalFirstRowComparison)
def monoidalClassifyingUnitType := type_of% (@monoidalClassifyingUnit)
def MonoidalString.firstRowLiftMapIsoType := type_of% (@MonoidalString.firstRowLiftMapIso)
abbrev BarHomValue := @BarHom
abbrev BarModulesValue := @BarModules
abbrev CoherentTwoSidedBarValue := @CoherentTwoSidedBar
abbrev MonoidalStringValue := @MonoidalString
abbrev ReducedSimplicialBarValue := @ReducedSimplicialBar
abbrev ReducedSpaceValue := @ReducedSpace
abbrev TopologicalMonoidValue := @TopologicalMonoid

def BarSideType := type_of% (@BarSide)
abbrev BarSideValue := BarSide
def BarModuleDiagramType := type_of% (@BarModuleDiagram)
abbrev BarModuleDiagramValue := @BarModuleDiagram
def BarModuleDiagram.chartType := type_of% (@BarModuleDiagram.chart)
def BarModuleDiagram.spineChartType := type_of% (@BarModuleDiagram.spineChart)
def BarModuleDiagram.isSegalType := type_of% (@BarModuleDiagram.IsSegal)
def BarModuleDiagram.hasFibrantChartsType := type_of% (@BarModuleDiagram.HasFibrantCharts)
def BarModuleDiagram.actionType := type_of% (@BarModuleDiagram.action)
def barModulePullbackType := type_of% (@barModulePullback)
def barRightProjectionType := type_of% (@barRightProjection)
def barLeftProjectionType := type_of% (@barLeftProjection)
def coherentTwoSidedBarType := type_of% (@coherentTwoSidedBar)
def coherentTwoSidedChartType := type_of% (@coherentTwoSidedChart)
def coherentTwoSidedZeroIsoType := type_of% (@coherentTwoSidedZeroIso)
def coherentTwoSidedBarMapType := type_of% (@coherentTwoSidedBarMap)
def coherentLeftBarType := type_of% (@coherentLeftBar)
def coherentLeftBarIsoType := type_of% (@coherentLeftBarIso)
def coherentRightBarType := type_of% (@coherentRightBar)
def coherentRightBarIsoType := type_of% (@coherentRightBarIso)
def regularCoherentLeftModuleType := type_of% (@regularCoherentLeftModule)
def singularBarModuleType := type_of% (@singularBarModule)
def derivedCoherentTwoSidedRowsType := type_of% (@derivedCoherentTwoSidedRows)
def derivedBarRightProjectionType := type_of% (@derivedBarRightProjection)
def derivedBarLeftProjectionType := type_of% (@derivedBarLeftProjection)
def derivedBarPathType := type_of% (@derivedBarPath)
def derivedCoherentTwoSidedRealizationType := type_of% (@derivedCoherentTwoSidedRealization)
def derivedCoherentBarAugmentationType := type_of% (@derivedCoherentBarAugmentation)
def realizedBarPowerType := type_of% (@realizedBarPower)
def realizedBarPowerComparisonType := type_of% (@realizedBarPowerComparison)
def realizedBarSegalMapType := type_of% (@realizedBarSegalMap)
def derivedTwoSidedSegalMapType := type_of% (@derivedTwoSidedSegalMap)
def derivedBarRightVertexType := type_of% (@derivedBarRightVertex)
def derivedBarLeftVertexType := type_of% (@derivedBarLeftVertex)
def derivedBarBaseHomotopyType := type_of% (@derivedBarBaseHomotopy)
def derivedBarAugmentationRowsType := type_of% (@derivedBarAugmentationRows)
def derivedTwoSidedZeroIsoType := type_of% (@derivedTwoSidedZeroIso)
def derivedCoherentTwoSidedBarMapType := type_of% (@derivedCoherentTwoSidedBarMap)
def derivedCoherentTwoSidedRealizationMapType := type_of% (@derivedCoherentTwoSidedRealizationMap)

end KTheoryFoundations.ReducedBarSpec
