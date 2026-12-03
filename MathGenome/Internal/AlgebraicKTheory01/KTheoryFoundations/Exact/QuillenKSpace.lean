import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Order.Preorder.Chain
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace

/-! Quillen's loop-space K-theory. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval _root_.Topology Topology.Homotopy

namespace KTheoryFoundations.QuillenKSpace

universe u v

abbrev BQ := @Specs.C04.BQ
abbrev zeroVertex := @Specs.C04.zeroVertex
abbrev KSpace := @Specs.C04.KSpace
abbrev KBasepoint := @Specs.C04.KBasepoint
abbrev KGroup := @Specs.C04.KGroup

section Adjunction

open ContinuousMap

variable {X : Type u} [TopologicalSpace X] (x : X)

/-- Delooping in degree zero, using the endpoint-relative loop classes. -/
def zeroAdjunctionIso :
    Topology.PiZero (Path x x) ≃* Topology.PiSucc 0 x :=
  (Equiv.mulEquiv (Specs.C04.componentLoopEquiv x)).trans
      (Topology.piOneIso x).symm

theorem componentProduct : Specs.C04.ComponentProduct.{u} := by
  intro X _ x p q
  apply (Specs.C04.componentLoopEquiv x).injective
  rfl

private theorem zeroAdjunction_rep {x : X} (p : Path x x) :
    Topology.piOneIso x (zeroAdjunctionIso x (ZerothHomotopy.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  change Topology.piOneIso x ((Topology.piOneIso x).symm
    (Specs.C04.componentLoopEquiv x (ZerothHomotopy.mk p))) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

variable {x} {m : ℕ}

/-- Split off the last cube coordinate as the loop parameter. -/
private def appendCoordinate (m : ℕ) : C((Fin m → I) × I, Fin (m + 1) → I) :=
  ⟨fun t => Fin.snoc t.1 t.2, continuous_pi fun i =>
    Fin.lastCases (by simpa using continuous_snd) (fun j => by
      simpa [Function.comp_def] using (continuous_apply j).comp (continuous_fst :
        Continuous (Prod.fst : (Fin m → I) × I → (Fin m → I)))) i⟩

private theorem boundary_append {t : Fin m → I} {s : I}
    (h : t ∈ Cube.boundary (Fin m) ∨ s = 0 ∨ s = 1) :
    Fin.snoc t s ∈ Cube.boundary (Fin (m + 1)) := by
  rcases h with ⟨i, hi⟩ | h
  · exact ⟨i.castSucc, by simpa using hi⟩
  · exact ⟨Fin.last m, by simpa using h⟩

private def uncurryLoop (p : Ω^ (Fin m) (Path x x) (Path.refl x)) :
    Ω^ (Fin (m + 1)) X x :=
  ⟨⟨fun t => p (Fin.init t) (t (Fin.last m)),
      continuous_eval.comp ((p.val.continuous.comp
        (continuous_pi fun i => by simpa [Fin.init] using (continuous_apply i.castSucc :
          Continuous (fun t : Fin (m + 1) → I => t i.castSucc)))).prodMk (continuous_apply _))⟩,
    by
      rintro t ⟨i, hi⟩
      change p (Fin.init t) (t (Fin.last m)) = x
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rintro (h | h)
        · rw [h]; exact (p (Fin.init t)).source
        · rw [h]; exact (p (Fin.init t)).target
      · intro h
        have hb : Fin.init t ∈ Cube.boundary (Fin m) := ⟨j, h⟩
        change p (Fin.init t) _ = x
        rw [GenLoop.boundary p _ hb]
        rfl⟩

private def curryLoop (q : Ω^ (Fin (m + 1)) X x) :
    Ω^ (Fin m) (Path x x) (Path.refl x) :=
  ⟨⟨fun t => ⟨(q.val.comp (appendCoordinate m)).curry t,
      GenLoop.boundary q _ (boundary_append (Or.inr (Or.inl rfl))),
      GenLoop.boundary q _ (boundary_append (Or.inr (Or.inr rfl)))⟩,
    Path.continuous_uncurry_iff.mp ((q.val.comp (appendCoordinate m)).continuous)⟩,
    by
      intro t ht
      apply Path.ext
      funext s
      exact GenLoop.boundary q _ (boundary_append (Or.inl ht))⟩

private theorem uncurry_curry (q : Ω^ (Fin (m + 1)) X x) :
    uncurryLoop (curryLoop q) = q := by
  ext t
  change q (Fin.snoc (Fin.init t) (t (Fin.last m))) = q t
  rw [Fin.snoc_init_self]

private theorem curry_uncurry (p : Ω^ (Fin m) (Path x x) (Path.refl x)) :
    curryLoop (uncurryLoop p) = p := by
  apply GenLoop.ext
  intro t
  apply Path.ext
  funext s
  change p (Fin.init (Fin.snoc (α := fun _ => I) t s)) (Fin.snoc (α := fun _ => I) t s (Fin.last m)) = p t s
  rw [Fin.init_snoc, Fin.snoc_last]

private theorem uncurry_homotopic {p r : Ω^ (Fin m) (Path x x) (Path.refl x)}
    (h : GenLoop.Homotopic p r) : GenLoop.Homotopic (uncurryLoop p) (uncurryLoop r) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun t => H (t.1, Fin.init t.2) (t.2 (Fin.last m))
    continuous_toFun := by
      have hi : Continuous (Fin.init : (Fin (m + 1) → I) → (Fin m → I)) :=
        continuous_pi fun i => by simpa [Fin.init] using
          (continuous_apply i.castSucc : Continuous fun t : Fin (m + 1) → I => t i.castSucc)
      exact continuous_eval.comp ((H.continuous.comp
        (continuous_fst.prodMk (hi.comp continuous_snd))).prodMk
        ((continuous_apply (Fin.last m)).comp continuous_snd))
    map_zero_left := fun t => congrArg (fun a : Path x x => a (t (Fin.last m)))
      (H.apply_zero (Fin.init t))
    map_one_left := fun t => congrArg (fun a : Path x x => a (t (Fin.last m)))
      (H.apply_one (Fin.init t))
    prop' := ?_ }⟩
  intro s t ht
  change H (s, Fin.init t) (t (Fin.last m)) = p (Fin.init t) (t (Fin.last m))
  obtain ⟨i, hi⟩ := ht
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rintro (h | h)
    · rw [h]
      exact ((H (s, Fin.init t)).source).trans ((p (Fin.init t)).source.symm)
    · rw [h]
      exact ((H (s, Fin.init t)).target).trans ((p (Fin.init t)).target.symm)
  · intro h
    exact congrArg (fun a : Path x x => a (t (Fin.last m)))
      (H.eq_fst s ⟨j, h⟩)

private theorem curry_homotopic {q r : Ω^ (Fin (m + 1)) X x}
    (h : GenLoop.Homotopic q r) : GenLoop.Homotopic (curryLoop q) (curryLoop r) := by
  obtain ⟨H⟩ := h
  let F : C(I × (Fin m → I), Path x x) :=
    ⟨fun t => ⟨⟨fun s => H (t.1, Fin.snoc t.2 s),
        H.continuous.comp (continuous_const.prodMk
          ((appendCoordinate m).continuous.comp (continuous_const.prodMk continuous_id)))⟩,
      (H.eq_fst t.1 (boundary_append (t := t.2) (Or.inr (Or.inl rfl)))).trans
        (GenLoop.boundary q _ (boundary_append (Or.inr (Or.inl rfl)))),
      (H.eq_fst t.1 (boundary_append (t := t.2) (Or.inr (Or.inr rfl)))).trans
        (GenLoop.boundary q _ (boundary_append (Or.inr (Or.inr rfl))))⟩,
      Path.continuous_uncurry_iff.mp (H.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk ((appendCoordinate m).continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩
  refine ⟨{
    toContinuousMap := F
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact Path.ext (funext fun s => H.apply_zero (Fin.snoc t s))
  · intro t
    exact Path.ext (funext fun s => H.apply_one (Fin.snoc t s))
  · intro a t ht
    exact Path.ext (funext fun s => H.eq_fst a (boundary_append (s := s) (Or.inl ht)))

@[simp] private theorem uncurryLoop_snoc (p : Ω^ (Fin m) (Path x x) (Path.refl x))
    (t : Fin m → I) (s : I) : uncurryLoop p (Fin.snoc (α := fun _ => I) t s) = p t s := by
  change p (Fin.init (Fin.snoc (α := fun _ => I) t s))
    (Fin.snoc (α := fun _ => I) t s (Fin.last m)) = p t s
  rw [Fin.init_snoc, Fin.snoc_last]

private theorem uncurry_transAt (i : Fin m) (p q : Ω^ (Fin m) (Path x x) (Path.refl x)) :
    uncurryLoop (GenLoop.transAt i p q) = GenLoop.transAt i.castSucc (uncurryLoop p) (uncurryLoop q) := by
  ext t
  obtain ⟨a, s, rfl⟩ : ∃ a : Fin m → I, ∃ s : I, Fin.snoc a s = t :=
    ⟨Fin.init t, t (Fin.last m), Fin.snoc_init_self t⟩
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  change (if _ then _ else _ : Path x x) _ = if _ then _ else _
  simp only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last, ← Fin.snoc_update]
  split_ifs <;> exact (uncurryLoop_snoc _ _ _).symm

private def adjunctionEquiv (x : X) (n : ℕ) :
    Topology.PiSucc n (Path.refl x) ≃ Topology.PiSucc (n + 1) x := by
  refine Quotient.congr ⟨uncurryLoop, curryLoop, curry_uncurry, uncurry_curry⟩ ?_
  intro p q
  change GenLoop.Homotopic p q ↔ GenLoop.Homotopic (uncurryLoop p) (uncurryLoop q)
  exact ⟨uncurry_homotopic, fun h => by simpa only [curry_uncurry] using curry_homotopic h⟩

/-- Uncurrying cubical representatives gives the degree shift in every positive degree. -/
def positiveAdjunctionIso (x : X) (n : ℕ) :
    Topology.PiSucc n (Path.refl x) ≃* Topology.PiSucc (n + 1) x where
  toEquiv := adjunctionEquiv x n
  map_mul' a b := Quotient.inductionOn₂ a b fun p q => by
    let j : Fin (n + 1) := 0
    let cp (r : Ω^ (Fin (n + 1)) (Path x x) (Path.refl x)) :
        Topology.PiSucc n (Path.refl x) := Quotient.mk _ r
    let cq (r : Ω^ (Fin (n + 2)) X x) : Topology.PiSucc (n + 1) x := Quotient.mk _ r
    have hl : cp p * cp q = cp (GenLoop.transAt j q p) := HomotopyGroup.mul_spec
    have hr : cq (uncurryLoop p) * cq (uncurryLoop q) =
        cq (GenLoop.transAt j.castSucc (uncurryLoop q) (uncurryLoop p)) :=
      HomotopyGroup.mul_spec
    change adjunctionEquiv x n (cp p * cp q) = cq (uncurryLoop p) * cq (uncurryLoop q)
    calc
      _ = adjunctionEquiv x n (cp (GenLoop.transAt j q p)) := congrArg _ hl
      _ = cq (uncurryLoop (GenLoop.transAt j q p)) := rfl
      _ = _ := (congrArg cq (uncurry_transAt j q p)).trans hr.symm

private theorem positiveAdjunction_rep {x : X} {n : ℕ}
    (p : P202Specs.Topology.CubeMap (n + 1) (Path.refl x))
    (q : P202Specs.Topology.CubeMap (n + 2) x)
    (h : ∀ t : Fin (n + 2) → I, q t = p (Fin.init t) (t (Fin.last (n + 1)))) :
    positiveAdjunctionIso x n (Quotient.mk _ p) = Quotient.mk _ q :=
  congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => (h t).symm)

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y : Y}

theorem positiveAdjunction_natural (f : Topology.BasedMap x y) (n : ℕ) :
    (positiveAdjunctionIso y n).toMonoidHom.comp
        (Topology.piSuccMap n (Topology.loopMap f)) =
      (Topology.piSuccMap (n + 1) f).comp (positiveAdjunctionIso x n).toMonoidHom := by
  ext a
  induction a using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk _ (uncurryLoop (P202Specs.Topology.cubeMap (Topology.loopMap f) p)) =
      Quotient.mk _ (P202Specs.Topology.cubeMap f (uncurryLoop p))
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)

private theorem piOneIso_map (f : Topology.BasedMap x y) (a : Topology.PiSucc 0 x) :
    Topology.piOneIso y (Topology.piSuccMap 0 f a) =
      FundamentalGroup.mapOfEq f.map f.point (Topology.piOneIso x a) := by
  induction a using Quotient.inductionOn with
  | _ p =>
    rw [FundamentalGroup.mapOfEq_apply]
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (genLoopEquivOfUnique (Fin 1) (P202Specs.Topology.cubeMap f p))) =
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.mk (genLoopEquivOfUnique (Fin 1) p)) f.map).cast
          f.point.symm f.point.symm)
    rfl

theorem zeroAdjunction_natural (f : Topology.BasedMap x y) (a : Topology.PiZero (Path x x)) :
    zeroAdjunctionIso y (Topology.piZeroMap (Topology.loopMap f).map a) =
      Topology.piSuccMap 0 f (zeroAdjunctionIso x a) := by
  induction a using ZerothHomotopy.rec with
  | _ p =>
    apply (Topology.piOneIso y).injective
    rw [piOneIso_map]
    change Topology.piOneIso y ((Topology.piOneIso y).symm
        (Specs.C04.componentLoopEquiv y (ZerothHomotopy.mk ((Topology.loopMap f).map p)))) =
      FundamentalGroup.mapOfEq f.map f.point
        (Topology.piOneIso x ((Topology.piOneIso x).symm
          (Specs.C04.componentLoopEquiv x (ZerothHomotopy.mk p))))
    simp only [MulEquiv.apply_symm_apply, FundamentalGroup.mapOfEq_apply]
    rfl

end Naturality
theorem zeroAdjunction : Specs.C04.ZeroAdjunction.{u} :=
  ⟨zeroAdjunctionIso, @zeroAdjunction_rep, fun f a => zeroAdjunction_natural f a⟩

theorem positiveAdjunction : Specs.C04.PositiveAdjunction.{u} :=
  ⟨positiveAdjunctionIso, @positiveAdjunction_rep, fun f n => positiveAdjunction_natural f n⟩

end Adjunction

/-! The realization of a natural isomorphism uses finite simplex prisms.
Their weights are the chain-supported couplings of the two sets of barycentric
coordinates. Naturality of the couplings lets the prism maps descend through
the realization coend. -/
section RealizationPrisms

open Opposite Convexity
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

private abbrev B (P : Type*) [Category* P] := Topology.classifyingSpace.obj (Cat.of P)

private abbrev Aff (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

private abbrev nervePoint {P : Type u} [Category.{v} P] {n : SimplexCategory}
    (a : (nerve P).obj (op n)) (w : Aff n) : B P :=
  Topology.simplexMap a (ULift.up w)

private theorem realization_rep {X : SSet.{u}} (x : Topology.realization.obj X) :
    ∃ (n : SimplexCategory) (a : X.obj (op n)) (w : Aff n), Topology.simplexMap a (ULift.up w) = x := by
  let z := (Topology.realizationQuotientIso X).inv x
  obtain ⟨j, w, hw⟩ := Types.jointly_surjective_of_isColimit
    (Types.TypeMax.colimitCoconeIsColimit (Topology.simplexDiagram X ⋙ forget TopCat)) z
  refine ⟨j.unop.1.unop, j.unop.2, w.down, ?_⟩
  have h := ConcreteCategory.congr_hom (Topology.realizationQuotientIso_ι X j) w
  change (Topology.realizationQuotientIso X).hom ((Topology.realizationQuotient X).ι.app j w) =
    Topology.simplexMap j.unop.2 w at h
  change Topology.simplexMap j.unop.2 w = x
  refine h.symm.trans ((congrArg (Topology.realizationQuotientIso X).hom hw).trans ?_)
  exact ConcreteCategory.congr_hom (Topology.realizationQuotientIso X).inv_hom_id x

private theorem nervePoint_map {P : Type u} [Category.{v} P] {m n : SimplexCategory}
    (f : m ⟶ n) (a : (nerve P).obj (op n)) (w : Aff m) :
    nervePoint ((nerve P).map f.op a) w = nervePoint a (w.map f) :=
  (ConcreteCategory.congr_hom (Topology.simplexOperators f a) (ULift.up w)).symm

private def posetSimplex {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (a : Fin (n.len + 1) →o P) : (nerve P).obj (op n) :=
  a.monotone.functor

private def simplexOrder {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (a : (nerve P).obj (op n)) : Fin (n.len + 1) →o P :=
  ⟨a.obj, fun _ _ h => leOfHom (a.map (homOfLE h))⟩

private theorem posetSimplex_ext {P : Type u} [PartialOrder P] {n : SimplexCategory}
    {a b : (nerve P).obj (op n)} (h : ∀ i, simplexOrder a i = simplexOrder b i) :
    a = b :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

private def distributionCocone (P : Type u) [PartialOrder P] :
    Cocone (Topology.simplexDiagram (nerve P)) where
  pt := TopCat.of (StdSimplex ℝ P)
  ι :=
    { app j := TopCat.ofHom ⟨fun w => w.down.map (simplexOrder j.unop.2),
        (StdSimplex.continuous_map ℝ _).comp Homeomorph.ulift.continuous⟩
      naturality := by
        intro i j f
        ext w : 1
        let g : i.unop.1.unop ⟶ j.unop.1.unop := f.unop.1.unop
        have hg : (nerve P).map g.op j.unop.2 = i.unop.2 := f.unop.2
        change (w.down.map g).map (simplexOrder j.unop.2) = w.down.map (simplexOrder i.unop.2)
        rw [StdSimplex.map_map, ← hg]
        rfl }

private def distribution (P : Type u) [PartialOrder P] : C(B P, StdSimplex ℝ P) :=
  ((Topology.realizationCoconeIsColimit (nerve P)).desc (distributionCocone P)).hom

private theorem distribution_point {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (a : (nerve P).obj (op n)) (w : Aff n) :
    distribution P (nervePoint a w) = w.map (simplexOrder a) :=
  ConcreteCategory.congr_hom ((Topology.realizationCoconeIsColimit (nerve P)).fac
    (distributionCocone P) (op ((nerve P).elementsMk (op n) a))) (ULift.up w)

private lemma support_distribution_map {J P : Type*} (w : StdSimplex ℝ J) (f : J → P) :
    ((w.map f).weights.support : Set P) = f '' w.weights.support := by
  classical
  ext p
  constructor
  · contrapose!
    intro h
    exact Finsupp.notMem_support_iff.mpr (Finsupp.mapDomain_of_notMem_image_support h)
  · rintro ⟨j, hj, rfl⟩
    change f j ∈ (w.weights.mapDomain f).support
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_eq_sum]
    have hj' : 0 < w.weights j :=
      lt_of_le_of_ne (w.weights_nonneg _) (Finsupp.mem_support_iff.mp hj).symm
    exact (lt_of_lt_of_le hj' (Finset.single_le_sum (s := w.weights.support.filter (fun i => f i = f j))
      (f := w.weights) (fun i _ => w.weights_nonneg i) (Finset.mem_filter.mpr ⟨hj, rfl⟩))).ne'

private lemma distribution_chain {P : Type u} [PartialOrder P] (z : B P) :
    IsChain (· ≤ ·) ((distribution P z).weights.support : Set P) := by
  obtain ⟨n, a, w, rfl⟩ := realization_rep z
  change IsChain (· ≤ ·) ((distribution P (nervePoint a w)).weights.support : Set P)
  rw [distribution_point (P := P) a w, support_distribution_map]
  exact (simplexOrder (P := P) a).monotone.isChain_range.mono (Set.image_subset_range _ _)

private theorem support_positive {P : Type*} (z : StdSimplex ℝ P) :
    0 < z.weights.support.card := by
  apply Finset.card_pos.mpr
  apply Finsupp.support_nonempty_iff.mpr
  intro h
  simpa [h] using z.total

private abbrev supportDimension {P : Type*} (z : StdSimplex ℝ P) : SimplexCategory :=
  ⦋z.weights.support.card - 1⦌

private def supportEnum {P : Type*} [PartialOrder P] [DecidableLE P]
    (z : StdSimplex ℝ P) (h : IsChain (· ≤ ·) (z.weights.support : Set P)) :
    Fin ((supportDimension z).len + 1) ≃o ↥(z.weights.support : Set P) :=
  letI := IsChain.linearOrder (s := (z.weights.support : Set P))
    (fun _ ha _ hb hn => (h ha hb hn).imp
      (fun hh => lt_of_le_of_ne hh hn) (fun hh => lt_of_le_of_ne hh hn.symm))
  Fintype.orderIsoFinOfCardEq _ (by
    have hp := support_positive z
    change Fintype.card ↥z.weights.support = z.weights.support.card - 1 + 1
    rw [Fintype.card_coe, Nat.sub_add_cancel (by omega)])

private def enumOrder {P : Type*} [PartialOrder P] [DecidableLE P]
    {z : StdSimplex ℝ P} (h : IsChain (· ≤ ·) (z.weights.support : Set P)) :
    Fin ((supportDimension z).len + 1) →o P :=
  ⟨fun j => (supportEnum z h j).val, (supportEnum z h).monotone⟩

private theorem enumWeight {P : Type*} [PartialOrder P] [DecidableLE P]
    {z : StdSimplex ℝ P} (h : IsChain (· ≤ ·) (z.weights.support : Set P)) :
    ∃ w : Aff (supportDimension z), w.map (enumOrder h) = z := by
  apply (StdSimplex.mem_range_map_iff _ _).mpr
  intro i hi
  apply Finsupp.notMem_support_iff.mp
  intro hm
  exact hi ⟨(supportEnum z h).symm ⟨i, hm⟩,
    congrArg Subtype.val ((supportEnum z h).apply_symm_apply ⟨i, hm⟩)⟩

private theorem enumMap_injective {P : Type*} [PartialOrder P] [DecidableLE P]
    {z : StdSimplex ℝ P} (h : IsChain (· ≤ ·) (z.weights.support : Set P)) :
    Function.Injective (StdSimplex.map (R := ℝ) (enumOrder h)) := by
  intro p q hq
  ext : 1
  ext i
  have he : Function.Injective (enumOrder h) :=
    Subtype.val_injective.comp (supportEnum z h).injective
  simpa [StdSimplex.map, he] using congrArg (fun t : StdSimplex ℝ P =>
    t.weights (enumOrder h i)) hq

/-- Remove zero weights and group equal vertices using the ordered support of the resulting distribution. -/
private theorem nervePoint_eq_of_distribution {P : Type u} [PartialOrder P] [DecidableLE P]
    (x : B P) {z : StdSimplex ℝ P} (hx : distribution P x = z)
    (hz : IsChain (· ≤ ·) (z.weights.support : Set P))
    (wz : Aff (supportDimension z)) (hwz : wz.map (enumOrder hz) = z) :
    x = nervePoint (posetSimplex (enumOrder hz)) wz := by
  obtain ⟨n, a, w, rfl⟩ := realization_rep x
  change distribution P (nervePoint a w) = z at hx
  rw [distribution_point (P := P) a w] at hx
  let hw : IsChain (· ≤ ·) (w.weights.support : Set (Fin (n.len + 1))) :=
    (fun _ _ _ _ _ => le_total _ _)
  obtain ⟨c, hc⟩ := enumWeight hw
  let f : supportDimension w ⟶ n := SimplexCategory.Hom.mk (enumOrder hw)
  have hwmap : w = c.map f := hc.symm
  have hmem (j : Fin ((supportDimension w).len + 1)) :
      simplexOrder (P := P) a (f j) ∈ z.weights.support := by
    rw [← hx]
    exact show simplexOrder (P := P) a (f j) ∈ ((w.map (simplexOrder (P := P) a)).weights.support : Set P) from
      (support_distribution_map w (simplexOrder (P := P) a)).symm ▸
        ⟨f j, (supportEnum w hw j).property, rfl⟩
  let g : supportDimension w ⟶ supportDimension z :=
    SimplexCategory.Hom.mk ⟨fun j => (supportEnum z hz).symm ⟨simplexOrder (P := P) a (f j), hmem j⟩,
      fun i j h => (supportEnum z hz).symm.monotone
        ((simplexOrder (P := P) a).monotone (f.toOrderHom.monotone h))⟩
  have hfg (j : Fin ((supportDimension w).len + 1)) :
      enumOrder hz (g j) = simplexOrder (P := P) a (f j) :=
    congrArg Subtype.val ((supportEnum z hz).apply_symm_apply ⟨_, hmem j⟩)
  have hsimplex : (nerve P).map f.op a = (nerve P).map g.op (posetSimplex (enumOrder hz)) :=
    posetSimplex_ext (fun j => (hfg j).symm)
  have hweights : c.map g = wz := by
    apply enumMap_injective hz
    calc
      _ = c.map (fun j => simplexOrder (P := P) a (f j)) := by
        rw [StdSimplex.map_map]
        congr 1
        funext j
        exact hfg j
      _ = w.map (simplexOrder (P := P) a) :=
        (StdSimplex.map_map _ _ _).symm.trans (congrArg _ hc)
      _ = z := hx
      _ = _ := hwz.symm
  change nervePoint a w = _
  calc
    _ = nervePoint a (c.map f) := congrArg (nervePoint a) hwmap
    _ = nervePoint ((nerve P).map f.op a) c := (nervePoint_map f a c).symm
    _ = nervePoint ((nerve P).map g.op (posetSimplex (enumOrder hz))) c :=
      congrArg (fun b => nervePoint b c) hsimplex
    _ = nervePoint (posetSimplex (enumOrder hz)) (c.map g) := nervePoint_map g _ c
    _ = _ := congrArg (nervePoint _) hweights

private theorem finitePosetCompact (P : Type u) [PartialOrder P] [Fintype P] :
    CompactSpace (B P) := by
  classical
  let J := Σ n : Fin (Fintype.card P), ((nerve P).obj (op ⦋n.val⦌))
  have hfin (n : Fin (Fintype.card P)) : Finite ((nerve P).obj (op ⦋n.val⦌)) :=
    Finite.of_injective (fun a => (simplexOrder a : Fin (n.val+1) → P)) (fun a b h =>
      posetSimplex_ext (P := P) (congrFun h))
  have : Finite J := inferInstance
  let g (j : J) (w : Aff ⦋j.1.val⦌) : B P := nervePoint j.2 w
  refine ⟨?_⟩
  have hc : (Set.univ : Set (B P)) = ⋃ j : J, Set.range (g j) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨w, hw⟩ := enumWeight (distribution_chain x)
    have hn : (distribution P x).weights.support.card - 1 < Fintype.card P := by
      have hp := support_positive (distribution P x)
      have hb := Finset.card_le_univ (distribution P x).weights.support
      omega
    exact ⟨⟨⟨_, hn⟩, posetSimplex (enumOrder (distribution_chain x))⟩, w,
      (nervePoint_eq_of_distribution x rfl _ w hw).symm⟩
  rw [hc]
  apply isCompact_iUnion
  intro j
  exact isCompact_range ((Topology.simplexMap j.2).hom.continuous.comp
    Homeomorph.ulift.symm.continuous)

/-- The geometric realization of a finite poset is the space of distributions supported on chains. -/
private def distributionHomeo (P : Type u) [PartialOrder P] [Fintype P] :
    B P ≃ₜ {z : StdSimplex ℝ P // IsChain (· ≤ ·) (z.weights.support : Set P)} := by
  classical
  let f (z : B P) : {w : StdSimplex ℝ P // IsChain (· ≤ ·) (w.weights.support : Set P)} :=
    ⟨distribution P z, distribution_chain z⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hxy := congrArg Subtype.val h
      obtain ⟨w, hw⟩ := enumWeight (distribution_chain y)
      exact (nervePoint_eq_of_distribution x hxy _ w hw).trans
        (nervePoint_eq_of_distribution y rfl _ w hw).symm
    · rintro ⟨y, hy⟩
      obtain ⟨w, hw⟩ := enumWeight hy
      exact ⟨nervePoint (posetSimplex (enumOrder hy)) w,
        Subtype.ext ((distribution_point _ _).trans hw)⟩
  have := finitePosetCompact P
  letI : T2Space (StdSimplex ℝ P) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).t2Space
  have hcont : Continuous f := (distribution P).continuous.subtype_mk _
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed hcont hcont.isClosedMap

private theorem fst_weights {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
    (w : StdSimplex ℝ (S × T)) (i : S) :
    (w.map Prod.fst).weights i = ∑ j : T, w.weights (i, j) := by
  change (w.weights.mapDomain Prod.fst) i = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finsupp.single_apply]
  rw [Fintype.sum_prod_type_right]
  simp

private theorem snd_weights {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (w : StdSimplex ℝ (S × T)) (j : T) :
    (w.map Prod.snd).weights j = ∑ i : S, w.weights (i, j) := by
  change (w.weights.mapDomain Prod.snd) j = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finsupp.single_apply]
  rw [Fintype.sum_prod_type]
  simp

/-- For a chain-supported coupling, two marginals determine the distribution.
Opposite differences in one column would give opposite orderings of their rows. -/
private theorem chainMarginals_injective {m : ℕ}
    {v w : StdSimplex ℝ (Fin m × Fin 2)}
    (hv : IsChain (· ≤ ·) (v.weights.support : Set (Fin m × Fin 2)))
    (hw : IsChain (· ≤ ·) (w.weights.support : Set (Fin m × Fin 2)))
    (h₀ : v.map Prod.fst = w.map Prod.fst) (h₁ : v.map Prod.snd = w.map Prod.snd) : v = w := by
  have hrow (i : Fin m) : v.weights (i,0) + v.weights (i,1) =
      w.weights (i,0) + w.weights (i,1) := by
    simpa only [fst_weights, Fin.sum_univ_two] using
      congrArg (fun a : StdSimplex ℝ (Fin m) => a.weights i) h₀
  have hcol : ∑ i : Fin m, v.weights (i,0) = ∑ i : Fin m, w.weights (i,0) := by
    simpa only [snd_weights] using congrArg (fun a : StdSimplex ℝ (Fin 2) => a.weights 0) h₁
  by_contra hvw
  have hd : ∃ i, v.weights (i,0) ≠ w.weights (i,0) := by
    contrapose! hvw
    ext : 1
    ext ⟨i,j⟩
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨hvw i, by linarith [hvw i, hrow i]⟩
  have hcross : (∃ i, w.weights (i,0) < v.weights (i,0)) ∧
      (∃ j, v.weights (j,0) < w.weights (j,0)) := by
    obtain ⟨k, hk⟩ := hd
    constructor
    · by_contra! h
      have hh : v.weights (k,0) < w.weights (k,0) := lt_of_le_of_ne (h k) hk
      exact (Finset.sum_lt_sum (fun i _ => h i) ⟨k, Finset.mem_univ _, hh⟩).ne hcol
    · by_contra! h
      have hh : w.weights (k,0) < v.weights (k,0) := lt_of_le_of_ne (h k) hk.symm
      exact (Finset.sum_lt_sum (fun i _ => h i) ⟨k, Finset.mem_univ _, hh⟩).ne hcol.symm
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcross
  have hvi : 0 < v.weights (i,0) := lt_of_le_of_lt (w.weights_nonneg _) hi
  have hvj : 0 < v.weights (j,1) := by linarith [hrow j, w.weights_nonneg (j,1)]
  have hwi : 0 < w.weights (i,1) := by linarith [hrow i, v.weights_nonneg (i,1)]
  have hwj : 0 < w.weights (j,0) := lt_of_le_of_lt (v.weights_nonneg _) hj
  have h10 : ¬ (1 : Fin 2) ≤ 0 := by decide
  have hij : i ≤ j := by
    rcases hv.total (Finsupp.mem_support_iff.mpr hvi.ne') (Finsupp.mem_support_iff.mpr hvj.ne') with h | h
    · exact h.1
    · exact (h10 h.2).elim
  have hji : j ≤ i := by
    rcases hw.total (Finsupp.mem_support_iff.mpr hwj.ne') (Finsupp.mem_support_iff.mpr hwi.ne') with h | h
    · exact h.1
    · exact (h10 h.2).elim
  cases le_antisymm hij hji
  exact (not_lt_of_ge hi.le) hj

/-- Spread each row through a consecutive unit interval, and cut these intervals
at the threshold giving the required mass in the first column. -/
private theorem chainMarginals_surjective {m : ℕ}
    (a : StdSimplex ℝ (Fin m)) (b : StdSimplex ℝ (Fin 2)) :
    ∃ w : StdSimplex ℝ (Fin m × Fin 2),
      IsChain (· ≤ ·) (w.weights.support : Set (Fin m × Fin 2)) ∧
      w.map Prod.fst = a ∧ w.map Prod.snd = b := by
  let clamp (i : Fin m) (s : ℝ) := min 1 (max 0 (s - i.val))
  have clamp_lo (i : Fin m) (s : ℝ) : 0 ≤ clamp i s := le_min zero_le_one (le_max_left _ _)
  have clamp_hi (i : Fin m) (s : ℝ) : clamp i s ≤ 1 := min_le_left _ _
  let mass (s : ℝ) := ∑ i : Fin m, a.weights i * clamp i s
  have hmass : Continuous mass := by
    unfold mass clamp
    fun_prop
  have hzero : mass 0 = 0 := by simp [mass, clamp]
  have hmax : mass m = 1 := by
    rw [← a.total_of_fintype]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    simp [clamp, min_eq_left (le_max_of_le_right (by linarith : (1 : ℝ) ≤ m - i.val))]
  have hb : b.weights 0 ∈ Set.Icc (mass 0) (mass m) := by
    rw [hzero, hmax]
    exact ⟨b.weights_nonneg _, b.weights_apply_le_one _⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (Nat.cast_nonneg m) hmass.continuousOn hb
  let weights (p : Fin m × Fin 2) : ℝ :=
    if p.2 = 0 then a.weights p.1 * clamp p.1 s
    else a.weights p.1 * (1 - clamp p.1 s)
  have hweights (i : Fin m) : weights (i,0) + weights (i,1) = a.weights i := by
    simp [weights]
    ring
  let w : StdSimplex ℝ (Fin m × Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm weights
      nonneg := fun p => by
        change 0 ≤ weights p
        simp only [weights]
        split_ifs
        · exact mul_nonneg (a.weights_nonneg _) (clamp_lo _ _)
        · exact mul_nonneg (a.weights_nonneg _) (sub_nonneg.mpr (clamp_hi _ _))
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
        change ∑ i : Fin m, (∑ j : Fin 2, weights (i,j)) = 1
        simp only [Fin.sum_univ_two, hweights, StdSimplex.total_of_fintype] }
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro ⟨i,c⟩ hp ⟨j,d⟩ hq _
    have hcross (i j : Fin m) (hi : w.weights (i,0) ≠ 0) (hj : w.weights (j,1) ≠ 0) :
        i ≤ j := by
      by_contra! h
      have hcast : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
      change weights (i,0) ≠ 0 at hi
      change weights (j,1) ≠ 0 at hj
      have hs₀ : (i.val : ℝ) < s := by
        by_contra! hi'
        have hh : s - i.val ≤ 0 := by linarith
        simp [weights, clamp, max_eq_left hh] at hi
      have hs₁ : s < (j.val : ℝ) + 1 := by
        by_contra! hj'
        have hh : (1 : ℝ) ≤ s - j.val := by linarith
        simp [weights, clamp, min_eq_left (le_max_of_le_right hh)] at hj
      linarith
    have hc : c = 0 ∨ c = 1 := by omega
    have hd : d = 0 ∨ d = 1 := by omega
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (le_total i j).imp (fun h => ⟨h, le_rfl⟩) (fun h => ⟨h, le_rfl⟩)
    · exact Or.inl ⟨hcross i j (Finsupp.mem_support_iff.mp hp)
        (Finsupp.mem_support_iff.mp hq), h01⟩
    · exact Or.inr ⟨hcross j i (Finsupp.mem_support_iff.mp hq)
        (Finsupp.mem_support_iff.mp hp), h01⟩
    · exact (le_total i j).imp (fun h => ⟨h, le_rfl⟩) (fun h => ⟨h, le_rfl⟩)
  · ext : 1
    ext i
    rw [fst_weights, Fin.sum_univ_two]
    exact hweights i
  · have hb₀ : (w.map Prod.snd).weights 0 = b.weights 0 := by
      rw [snd_weights]
      exact hs
    ext : 1
    ext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨hb₀, by linarith [b.total_fin_two, (w.map Prod.snd).total_fin_two]⟩

private def liftDistribution {P : Type*} [PartialOrder P] :
    {w : StdSimplex ℝ (ULift.{u} P) // IsChain (· ≤ ·) (w.weights.support : Set (ULift P))} ≃ₜ
      {w : StdSimplex ℝ P // IsChain (· ≤ ·) (w.weights.support : Set P)} where
  toFun w := ⟨w.val.map ULift.down, by
    rw [support_distribution_map]
    exact IsChain.image_of_map_rel _ _ ULift.down (fun _ _ h => h) w.property⟩
  invFun w := ⟨w.val.map ULift.up, by
    rw [support_distribution_map]
    exact IsChain.image_of_map_rel _ _ ULift.up (fun _ _ h => h) w.property⟩
  left_inv w := Subtype.ext (by
    change (w.val.map ULift.down).map ULift.up = w.val
    exact (StdSimplex.map_map _ _ _).trans (StdSimplex.map_id w.val))
  right_inv w := Subtype.ext (by
    change (w.val.map ULift.up).map ULift.down = w.val
    exact (StdSimplex.map_map _ _ _).trans (StdSimplex.map_id w.val))
  continuous_toFun := ((StdSimplex.continuous_map ℝ ULift.down).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((StdSimplex.continuous_map ℝ ULift.up).comp
    continuous_subtype_val).subtype_mk _

private abbrev Prism (n : SimplexCategory) := ULift.{u} (Fin (n.len + 1) × Fin 2)

private def prismDistribution (n : SimplexCategory) :
    B (Prism.{u} n) ≃ₜ
      {w : StdSimplex ℝ (Fin (n.len + 1) × Fin 2) //
        IsChain (· ≤ ·) (w.weights.support : Set (Fin (n.len + 1) × Fin 2))} :=
  (distributionHomeo _).trans liftDistribution

private def prismProjection (n : SimplexCategory) :
    C(B (Prism.{u} n), Aff n × StdSimplex ℝ (Fin 2)) :=
  let f := (prismDistribution.{u} n).continuous.subtype_val
  ⟨fun p => ((prismDistribution n p).val.map Prod.fst, (prismDistribution n p).val.map Prod.snd),
    ((StdSimplex.continuous_map ℝ Prod.fst).comp f).prodMk
      ((StdSimplex.continuous_map ℝ Prod.snd).comp f)⟩

private def prismHomeo (n : SimplexCategory) :
    B (Prism.{u} n) ≃ₜ Aff n × StdSimplex ℝ (Fin 2) := by
  let f := prismProjection.{u} n
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply (prismDistribution n).injective
      apply Subtype.ext
      exact chainMarginals_injective ((prismDistribution n x).property)
        ((prismDistribution n y).property) (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨a,b⟩
      obtain ⟨w, hw, hwa, hwb⟩ := chainMarginals_surjective a b
      refine ⟨(prismDistribution n).symm ⟨w,hw⟩, ?_⟩
      change (((prismDistribution n) ((prismDistribution n).symm ⟨w,hw⟩)).val.map Prod.fst,
        ((prismDistribution n) ((prismDistribution n).symm ⟨w,hw⟩)).val.map Prod.snd) = _
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext hwa hwb
  have := finitePosetCompact (Prism.{u} n)
  letI : T2Space (Aff n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  letI : T2Space (StdSimplex ℝ (Fin 2)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap

/-- A simplex of a nerve of a lifted finite poset acts on a target nerve
with the same realization universe. -/
private def nerveFromPoset {P : Type (max u v)} [PartialOrder P]
    {D : Type u} [Category.{v} D] (F : P ⥤ D) : nerve P ⟶ nerve D :=
  { app _ := ↾fun a ↦ a ⋙ F }

private theorem distribution_natural {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (F : P ⥤ Q) (x : B P) :
    distribution Q (Topology.realization.map (nerveMap F) x) =
      (distribution P x).map F.obj := by
  obtain ⟨n, a, w, rfl⟩ := realization_rep x
  let b := (nerveMap F).app (op n) a
  have hh : Topology.realization.map (nerveMap F) (nervePoint a w) = nervePoint b w :=
    ConcreteCategory.congr_hom (Topology.simplexMapNaturality (nerveMap F) a) (ULift.up w)
  calc
    _ = distribution Q (nervePoint b w) := congrArg _ hh
    _ = w.map (simplexOrder b) := distribution_point b w
    _ = (w.map (simplexOrder (P := P) a)).map F.obj :=
      (StdSimplex.map_map w (simplexOrder (P := P) a) F.obj).symm
    _ = _ := congrArg (StdSimplex.map F.obj) (distribution_point (P := P) a w).symm

private def prismOperator {m n : SimplexCategory} (f : m ⟶ n) :
    Prism.{u} m ⥤ Prism.{u} n :=
  (show Monotone (fun p : Prism.{u} m => (ULift.up (f p.down.1, p.down.2) : Prism.{u} n)) from
    fun _ _ h => ⟨f.toOrderHom.monotone h.1, h.2⟩).functor

private theorem prismOperator_apply {m n : SimplexCategory} (f : m ⟶ n)
    (a : Aff m) (b : StdSimplex ℝ (Fin 2)) :
    Topology.realization.map (nerveMap (prismOperator.{u} f)) ((prismHomeo.{u} m).symm (a,b)) =
      (prismHomeo.{u} n).symm (a.map f, b) := by
  apply (prismHomeo n).injective
  let x := (prismHomeo.{u} m).symm (a,b)
  have hx : prismProjection m x = (a,b) := (prismHomeo m).apply_symm_apply _
  have hcomm (z : B (Prism.{u} m)) :
      prismProjection n (Topology.realization.map (nerveMap (prismOperator f)) z) =
        ((prismProjection m z).1.map f, (prismProjection m z).2) := by
    have hd := distribution_natural (prismOperator f) z
    change
      (((distribution _ (Topology.realization.map (nerveMap (prismOperator f)) z)).map
        ULift.down).map Prod.fst,
      ((distribution _ (Topology.realization.map (nerveMap (prismOperator f)) z)).map
        ULift.down).map Prod.snd) =
      ((((distribution _ z).map ULift.down).map Prod.fst).map f,
      ((distribution _ z).map ULift.down).map Prod.snd)
    rw [hd]
    simp only [StdSimplex.map_map]
    rfl
  exact (hcomm x).trans ((congrArg (fun p : Aff m × StdSimplex ℝ (Fin 2) =>
    (p.1.map f, p.2)) hx).trans ((prismHomeo n).apply_symm_apply _).symm)

private def prismLane (n : SimplexCategory) (b : Fin 2) :
    (nerve (Prism.{u} n)).obj (op n) :=
  posetSimplex ⟨fun i => ULift.up (i,b), fun _ _ h => ⟨h, le_rfl⟩⟩

private theorem prismHomeo_lane (n : SimplexCategory) (b : Fin 2) (w : Aff n) :
    (prismHomeo.{u} n).symm (w, StdSimplex.single b) = nervePoint (prismLane n b) w := by
  apply (prismHomeo n).injective
  refine ((prismHomeo n).apply_symm_apply _).trans ?_
  change (w, StdSimplex.single b) =
    (((distribution _ (nervePoint (prismLane n b) w)).map ULift.down).map Prod.fst,
      ((distribution _ (nervePoint (prismLane n b) w)).map ULift.down).map Prod.snd)
  rw [distribution_point (P := Prism n)]
  simp only [StdSimplex.map_map]
  exact (Prod.ext (StdSimplex.map_id _) (StdSimplex.map_const _ _)).symm

private def intervalDistribution : C(I, StdSimplex ℝ (Fin 2)) :=
  ⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩

@[simp] private theorem intervalDistribution_zero :
    intervalDistribution 0 = StdSimplex.single 0 :=
  StdSimplex.homeomorphI_symm_zero

@[simp] private theorem intervalDistribution_one :
    intervalDistribution 1 = StdSimplex.single 1 :=
  StdSimplex.homeomorphI_symm_one

section ClassifyingHomotopy

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

private def laneObject (F G : C ⥤ D) (c : C) (j : Fin 2) : D :=
  Fin.cases (F.obj c) (fun _ => G.obj c) j

private def laneIso (e : F ≅ G) (c : C) (j : Fin 2) : F.obj c ≅ laneObject F G c j :=
  Fin.cases (motive := fun j => F.obj c ≅ laneObject F G c j)
    (Iso.refl _) (fun _ => e.app c) j

private def prismFunctor (e : F ≅ G) {n : SimplexCategory} (a : (nerve C).obj (op n)) :
    Prism.{max u v} n ⥤ D where
  obj p := laneObject F G (a.obj p.down.1) p.down.2
  map {p q} f := (laneIso e (a.obj p.down.1) p.down.2).inv ≫
    F.map (a.map (homOfLE f.le.1)) ≫ (laneIso e (a.obj q.down.1) q.down.2).hom
  map_id _ := by simp
  map_comp _ _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp_assoc, ← a.map_comp]
    rfl

private theorem prismFunctor_natural (e : F ≅ G) {m n : SimplexCategory} (f : m ⟶ n)
    (a : (nerve C).obj (op n)) :
    prismOperator f ⋙ prismFunctor e a = prismFunctor e ((nerve C).map f.op a) := by
  rfl

private def isoCell (e : F ≅ G) {n : SimplexCategory} (a : (nerve C).obj (op n)) :
    C(Aff n × I, B D) :=
  (Topology.realization.map (nerveFromPoset (prismFunctor e a))).hom.comp
    ⟨fun p => (prismHomeo.{max u v} n).symm (p.1, intervalDistribution p.2),
      (prismHomeo.{max u v} n).symm.continuous.comp
        (continuous_fst.prodMk (intervalDistribution.continuous.comp continuous_snd))⟩

private theorem isoCell_natural (e : F ≅ G) {m n : SimplexCategory} (f : m ⟶ n)
    (a : (nerve C).obj (op n)) (w : Aff m) (t : I) :
    isoCell e a (w.map f, t) = isoCell e ((nerve C).map f.op a) (w,t) := by
  change Topology.realization.map (nerveFromPoset (prismFunctor e a))
    ((prismHomeo n).symm (w.map f, intervalDistribution t)) =
    Topology.realization.map (nerveFromPoset (prismFunctor e ((nerve C).map f.op a)))
      ((prismHomeo m).symm (w, intervalDistribution t))
  rw [← prismOperator_apply.{max u v} f, ← TopCat.comp_app, ← Functor.map_comp]
  have hmap : nerveMap (prismOperator.{max u v} f) ≫ nerveFromPoset (prismFunctor e a) =
      nerveFromPoset (prismOperator f ⋙ prismFunctor e a) := rfl
  rw [hmap, prismFunctor_natural]

private def isoCocone (e : F ≅ G) : Cocone (Topology.simplexDiagram (nerve C)) where
  pt := TopCat.of C(I, B D)
  ι :=
    { app j := TopCat.ofHom ((isoCell e j.unop.2).curry.comp
        ⟨ULift.down, Homeomorph.ulift.continuous⟩)
      naturality := by
        intro i j f
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro w
        apply ContinuousMap.ext
        intro t
        let g : i.unop.1.unop ⟶ j.unop.1.unop := f.unop.1.unop
        have hg : (nerve C).map g.op j.unop.2 = i.unop.2 := f.unop.2
        change isoCell e j.unop.2 (w.down.map g,t) = isoCell e i.unop.2 (w.down,t)
        exact (isoCell_natural e g _ _ _).trans
          (congrArg (fun a => isoCell e a (w.down,t)) hg) }

private def isoLift (e : F ≅ G) : C(I × B C, B D) :=
  ((Topology.realizationCoconeIsColimit (nerve C)).desc (isoCocone e)).hom.uncurry.comp
    ⟨Prod.swap, continuous_swap⟩

private theorem isoLift_point (e : F ≅ G) {n : SimplexCategory}
    (a : (nerve C).obj (op n)) (w : Aff n) (t : I) :
    isoLift e (t, nervePoint a w) = isoCell e a (w,t) := by
  have hh := ConcreteCategory.congr_hom ((Topology.realizationCoconeIsColimit (nerve C)).fac
    (isoCocone e) (op ((nerve C).elementsMk (op n) a))) (ULift.up w)
  rw [TopCat.comp_app] at hh
  exact congrArg (fun f : C(I, B D) => f t) hh

private theorem isoCell_zero (e : F ≅ G) {n : SimplexCategory}
    (a : (nerve C).obj (op n)) (w : Aff n) :
    isoCell e a (w,0) = Topology.realization.map (nerveMap F) (nervePoint a w) := by
  change Topology.realization.map (nerveFromPoset (prismFunctor e a))
    ((prismHomeo n).symm (w, intervalDistribution 0)) = _
  rw [intervalDistribution_zero, prismHomeo_lane]
  have hl := ConcreteCategory.congr_hom (Topology.simplexMapNaturality
    (nerveFromPoset (prismFunctor e a)) (prismLane n 0)) (ULift.up w)
  have hr := ConcreteCategory.congr_hom (Topology.simplexMapNaturality (nerveMap F) a) (ULift.up w)
  rw [TopCat.comp_app] at hl hr
  rw [hl, hr]
  apply congrArg (fun q : (nerve D).obj (op n) => nervePoint q w)
  change prismLane n 0 ⋙ prismFunctor e a = a ⋙ F
  refine CategoryTheory.Functor.ext (F := prismLane n 0 ⋙ prismFunctor e a)
    (G := a ⋙ F) (fun _ => rfl) ?_
  intro i j f
  simp [prismLane, posetSimplex, prismFunctor, laneIso, laneObject]
  exact congrArg (fun g : i ⟶ j => F.map (a.map g)) (Subsingleton.elim _ _)

private theorem isoCell_one (e : F ≅ G) {n : SimplexCategory}
    (a : (nerve C).obj (op n)) (w : Aff n) :
    isoCell e a (w,1) = Topology.realization.map (nerveMap G) (nervePoint a w) := by
  change Topology.realization.map (nerveFromPoset (prismFunctor e a))
    ((prismHomeo n).symm (w, intervalDistribution 1)) = _
  rw [intervalDistribution_one, prismHomeo_lane]
  have hl := ConcreteCategory.congr_hom (Topology.simplexMapNaturality
    (nerveFromPoset (prismFunctor e a)) (prismLane n 1)) (ULift.up w)
  have hr := ConcreteCategory.congr_hom (Topology.simplexMapNaturality (nerveMap G) a) (ULift.up w)
  rw [TopCat.comp_app] at hl hr
  rw [hl, hr]
  apply congrArg (fun q : (nerve D).obj (op n) => nervePoint q w)
  change prismLane n 1 ⋙ prismFunctor e a = a ⋙ G
  refine CategoryTheory.Functor.ext (F := prismLane n 1 ⋙ prismFunctor e a)
    (G := a ⋙ G) (fun _ => rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (e.app (a.obj i)).inv ≫ F.map (a.map f) ≫ (e.app (a.obj j)).hom = G.map (a.map f)
  change e.inv.app (a.obj i) ≫ (F.map (a.map f) ≫ e.hom.app (a.obj j)) = G.map (a.map f)
  exact (congrArg (fun g => e.inv.app (a.obj i) ≫ g) (e.hom.naturality (a.map f))).trans (by simp)

/-- A natural isomorphism realizes to an ordinary homotopy by the simplex prism. -/
def classifyingIsoHomotopy (e : F ≅ G) :
    (Topology.realization.map (nerveMap F)).hom.Homotopy
      (Topology.realization.map (nerveMap G)).hom where
  toContinuousMap := isoLift e
  map_zero_left x := by
    obtain ⟨n, a, w, rfl⟩ := realization_rep x
    exact (isoLift_point e a w 0).trans (isoCell_zero e a w)
  map_one_left x := by
    obtain ⟨n, a, w, rfl⟩ := realization_rep x
    exact (isoLift_point e a w 1).trans (isoCell_one e a w)

private def prismVertical : (nerve (Prism.{u} ⦋0⦌)).obj (op ⦋1⦌) :=
  posetSimplex ⟨fun i => ULift.up (0,i), fun _ _ h => ⟨le_rfl,h⟩⟩

private theorem prismHomeo_vertical (w : Aff ⦋0⦌) (t : I) :
    (prismHomeo.{u} ⦋0⦌).symm (w, intervalDistribution t) =
      nervePoint prismVertical (intervalDistribution t) := by
  apply (prismHomeo ⦋0⦌).injective
  refine ((prismHomeo ⦋0⦌).apply_symm_apply _).trans ?_
  change (w, intervalDistribution t) =
    (((distribution _ (nervePoint prismVertical (intervalDistribution t))).map
      ULift.down).map Prod.fst,
     ((distribution _ (nervePoint prismVertical (intervalDistribution t))).map
      ULift.down).map Prod.snd)
  rw [distribution_point (P := Prism ⦋0⦌)]
  simp only [StdSimplex.map_map]
  exact Prod.ext (Subsingleton.elim _ _) (StdSimplex.map_id _).symm

private theorem nervePoint_vertex (c : C) (w : Aff ⦋0⦌) :
    nervePoint (ComposableArrows.mk₀ c) w = Topology.classifyingVertex c := by
  let a : (nerve C).obj (op ⦋0⦌) := ComposableArrows.mk₀ c
  let f : SSet.stdSimplex.obj ⦋0⦌ ⟶ nerve C := SSet.yonedaEquiv.symm a
  exact congrArg (Topology.realization.map f) (Subsingleton.elim _ _)

private theorem nervePoint_classifyingEdge {c d : D} (f : c ⟶ d) (t : I) :
    nervePoint (ComposableArrows.mk₁ f) (intervalDistribution t) = Topology.classifyingEdge f t :=
  rfl

/-- At a vertex, the realized homotopy traverses the edge of the isomorphism component. -/
theorem classifyingIsoHomotopy_trace (e : F ≅ G) (c : C) (t : I) :
    classifyingIsoHomotopy e (t, Topology.classifyingVertex c) =
      Topology.classifyingEdge (e.hom.app c) t := by
  let a := ComposableArrows.mk₀ c
  let w : Aff ⦋0⦌ := default
  change isoLift e (t, Topology.classifyingVertex c) = _
  rw [← nervePoint_vertex c w, isoLift_point]
  change Topology.realization.map (nerveFromPoset (prismFunctor e a))
    ((prismHomeo ⦋0⦌).symm (w, intervalDistribution t)) = _
  rw [prismHomeo_vertical]
  let p := prismVertical.{max u v}
  let b := (nerveFromPoset (prismFunctor e a)).app (op ⦋1⦌) p
  have hb : b = ComposableArrows.mk₁ (e.hom.app c) := by
    refine ComposableArrows.ext₁ (F := b) rfl rfl ?_
    change 𝟙 (F.obj c) ≫ F.map (𝟙 c) ≫ e.hom.app c =
      𝟙 (F.obj c) ≫ e.hom.app c ≫ 𝟙 (G.obj c)
    simp
  have hh : Topology.realization.map (nerveFromPoset (prismFunctor e a))
      (nervePoint p (intervalDistribution t)) = nervePoint b (intervalDistribution t) :=
    ConcreteCategory.congr_hom (Topology.simplexMapNaturality
      (nerveFromPoset (prismFunctor e a)) p) (ULift.up (intervalDistribution t))
  exact hh.trans ((congrArg (fun q => nervePoint q (intervalDistribution t)) hb).trans
    (nervePoint_classifyingEdge _ _))

private theorem classifyingEdge_id (c : D) (t : I) :
    Topology.classifyingEdge (𝟙 c) t = Topology.classifyingVertex c := by
  rw [← nervePoint_classifyingEdge]
  let f : ⦋1⦌ ⟶ ⦋0⦌ := default
  have hf : (nerve D).map f.op (ComposableArrows.mk₀ c) = ComposableArrows.mk₁ (𝟙 c) := by
    refine ComposableArrows.ext₁
      (F := (nerve D).map f.op (ComposableArrows.mk₀ c)) rfl rfl ?_
    change 𝟙 c = 𝟙 c ≫ 𝟙 c ≫ 𝟙 c
    simp
  exact (congrArg (fun q => nervePoint q (intervalDistribution t)) hf.symm).trans
    ((nervePoint_map f _ _).trans (nervePoint_vertex c _))

private theorem classifyingEdge_heq {x y x' y' : D} {f : x ⟶ y} {g : x' ⟶ y'}
    (hx : x = x') (hy : y = y') (h : HEq f g) (t : I) :
    Topology.classifyingEdge f t = Topology.classifyingEdge g t := by
  cases hx
  cases hy
  cases h
  rfl

theorem classifyingIsoHomotopy_fixed (e : F ≅ G) (c : C) (d : D)
    (hF : F.obj c = d) (hG : G.obj c = d) (he : HEq (e.hom.app c) (𝟙 d)) (t : I) :
    classifyingIsoHomotopy e (t, Topology.classifyingVertex c) = Topology.classifyingVertex d :=
  (classifyingIsoHomotopy_trace e c t).trans
    ((classifyingEdge_heq hF hG he t).trans (classifyingEdge_id d t))

end ClassifyingHomotopy
end RealizationPrisms

section Functoriality

variable {E D : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructure E} {B : ExactStructure D} {F : E ⥤ D}

private def qZero (A : ExactStructure E) : QuillenCategory A :=
  QuillenCategory.of A A.zeroObject

private def mapZeroIso (hF : A.IsExactFunctor B F) : F.obj A.zeroObject ≅ B.zeroObject :=
  letI : F.Additive := hF.additive
  (F.map_isZero A.isZero_zeroObject).iso B.isZero_zeroObject

open scoped Classical in
private def correctedObject (F : E ⥤ D) (A : ExactStructure E) (B : ExactStructure D)
    (X : QuillenCategory A) : QuillenCategory B :=
  if X = qZero A then qZero B else QuillenCategory.of B (F.obj X.obj)

private theorem correctedObject_zero (F : E ⥤ D) (A : ExactStructure E) (B : ExactStructure D) :
    correctedObject F A B (qZero A) = qZero B := by
  simp [correctedObject]

open scoped Classical in
private def correction (hF : A.IsExactFunctor B F) (X : QuillenCategory A) :
    (QuillenCategory.map hF).obj X ≅ correctedObject F A B X :=
  if h : X = qZero A then
    eqToIso (congrArg (QuillenCategory.map hF).obj h) ≪≫
      QuillenCategory.ofIso (X := (QuillenCategory.map hF).obj (qZero A))
        (Y := qZero B) (mapZeroIso hF) ≪≫
      eqToIso (by simp [correctedObject, h])
  else eqToIso (by simp [correctedObject, h]; rfl)

/-- The induced Q-functor with its image of the chosen zero replaced by the
target's chosen zero, using their unique isomorphism. -/
def pointedQFunctor (hF : A.IsExactFunctor B F) :
    QuillenCategory A ⥤ QuillenCategory B where
  obj := correctedObject F A B
  map {X Y} f := (correction hF X).inv ≫ (QuillenCategory.map hF).map f ≫
    (correction hF Y).hom
  map_id X := by simp
  map_comp f g := by simp

def pointedQIso (hF : A.IsExactFunctor B F) :
    QuillenCategory.map hF ≅ pointedQFunctor hF :=
  NatIso.ofComponents (correction hF) (by intro X Y f; simp [pointedQFunctor])

/-- The chosen strictly pointed representative of the exact-functor action. -/
def pointedQAction (hF : A.IsExactFunctor B F) : Specs.C04.PointedQAction A B F hF where
  underlying := QuillenCategory.map hF
  underlying_induced := QuillenCategory.induced_map hF
  pointed := pointedQFunctor hF
  point_eq := correctedObject_zero F A B
  comparison := pointedQIso hF
  zeroIso := mapZeroIso hF
  comparison_at_zero := by
    change HEq (correction hF (qZero A)).hom _
    simp only [correction, dite_eq_left rfl, eqToIso_refl, Iso.refl_trans, Iso.trans_hom, eqToIso.hom]
    exact comp_eqToHom_heq _ _

/-- The realized pointed map before applying the loop-space functor. -/
def bqMap (hF : A.IsExactFunctor B F) : Topology.BasedMap (zeroVertex A) (zeroVertex B) where
  map := (Topology.basedClassifyingMap (pointedQFunctor hF) (qZero A)).map
  point := (Topology.basedClassifyingMap (pointedQFunctor hF) (qZero A)).point.trans
    (congrArg Topology.classifyingVertex (correctedObject_zero F A B))

theorem bqMap_formula (hF : A.IsExactFunctor B F) :
    (bqMap hF).map = Specs.C04.bqUnderlyingMap (pointedQAction hF) := rfl

/-- The continuous map on actual compact-open loop spaces. -/
def spaceMap (hF : A.IsExactFunctor B F) :
    Topology.BasedMap (KBasepoint A) (KBasepoint B) :=
  Topology.loopMap (bqMap hF)

/-- The induced group homomorphism in every nonnegative degree. -/
def groupMap (hF : A.IsExactFunctor B F) (n : ℕ) : KGroup A n →* KGroup B n :=
  Topology.piSuccMap n (bqMap hF)

/-- Two Q-arrows between zero objects coincide. Both middle objects are
zero, since their right legs are monic with zero codomain. -/
private theorem zeroHomSubsingleton {X Y : QuillenCategory A} (hx : IsZero X.obj)
    (hy : IsZero Y.obj) : Subsingleton (X ⟶ Y) := by
  constructor
  intro f g
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
  obtain ⟨T, rfl⟩ := QuillenCategory.exists_span g
  have zeroApex (R : QuillenCategory.Span A X.obj Y.obj) : IsZero R.apex := by
    have : Mono R.r := A.mono_of_admissibleMono R.wr
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono R.r).mp
    exact hy.eq_of_tgt _ _
  apply QuillenCategory.ofSpan_eq_iff.mpr
  exact ⟨(zeroApex S).iso (zeroApex T), hx.eq_of_tgt _ _, hy.eq_of_tgt _ _⟩

private theorem pointedQFunctor_zero (hF : A.IsExactFunctor B F) :
    (pointedQFunctor hF).obj (qZero A) = qZero B :=
  correctedObject_zero F A B

/-- Composition of pointed Q-functors, with compatibility at the marked object. -/
theorem pointedQFunctor_comp
    {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    {T : ExactStructure H} {G : D ⥤ H}
    (hF : A.IsExactFunctor B F) (hG : B.IsExactFunctor T G)
    (hFG : A.IsExactFunctor T (F ⋙ G)) :
    ∃ e : pointedQFunctor hFG ≅ pointedQFunctor hF ⋙ pointedQFunctor hG,
      HEq (e.hom.app (qZero A)) (𝟙 (qZero T)) := by
  let e := (pointedQIso hFG).symm ≪≫ eqToIso (QuillenCategory.map_comp hF hG hFG) ≪≫
    Functor.isoWhiskerRight (pointedQIso hF) (QuillenCategory.map hG) ≪≫
    Functor.isoWhiskerLeft (pointedQFunctor hF) (pointedQIso hG)
  refine ⟨e, ?_⟩
  have h₁ : (pointedQFunctor hFG).obj (qZero A) = qZero T := pointedQFunctor_zero hFG
  have h₂ : (pointedQFunctor hF ⋙ pointedQFunctor hG).obj (qZero A) = qZero T :=
    (congrArg (pointedQFunctor hG).obj (pointedQFunctor_zero hF)).trans (pointedQFunctor_zero hG)
  have := zeroHomSubsingleton (A := T) (X := qZero T) (Y := qZero T)
    T.isZero_zeroObject T.isZero_zeroObject
  have hh : eqToHom h₁.symm ≫ e.hom.app (qZero A) ≫ eqToHom h₂ = 𝟙 (qZero T) :=
    Subsingleton.elim _ _
  exact ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm).trans (heq_of_eq hh)

theorem pointedQFunctor_id (h : A.IsExactFunctor A (𝟭 E)) :
    pointedQFunctor h = 𝟭 (QuillenCategory A) := by
  classical
  have ho (X : QuillenCategory A) : correctedObject (𝟭 E) A A X = X := by
    by_cases hx : X = qZero A
    · simp [correctedObject, hx]
    · simp [correctedObject, hx]
      cases X
      rfl
  have hc (X : QuillenCategory A) :
      (correction h X).hom =
        eqToHom (show (QuillenCategory.map h).obj X = correctedObject (𝟭 E) A A X from
          congrArg (fun Q => Q.obj X) (QuillenCategory.map_id h) |>.trans (ho X).symm) := by
    by_cases hx : X = qZero A
    · subst X
      have := zeroHomSubsingleton (A := A)
        (X := (QuillenCategory.map h).obj (qZero A))
        (Y := correctedObject (𝟭 E) A A (qZero A))
        A.isZero_zeroObject (by rw [correctedObject_zero]; exact A.isZero_zeroObject)
      exact Subsingleton.elim _ _
    · simp [correction, hx]
  apply Functor.hext ho
  intro X Y f
  have hq : HEq ((QuillenCategory.map h).map f) f := by
    have aux (Q Q' : QuillenCategory A ⥤ QuillenCategory A) (hh : Q = Q') :
        HEq (Q.map f) (Q'.map f) := by subst Q'; rfl
    exact aux _ _ (QuillenCategory.map_id h)
  change HEq ((correction h X).inv ≫ (QuillenCategory.map h).map f ≫ (correction h Y).hom) f
  have hcinv : ∀ Z, (correction h Z).inv = eqToHom
      (show correctedObject (𝟭 E) A A Z = (QuillenCategory.map h).obj Z from
        (ho Z).trans (congrArg (fun Q => Q.obj Z) (QuillenCategory.map_id h)).symm) := by
    intro Z
    apply (cancel_mono (correction h Z).hom).mp
    rw [Iso.inv_hom_id, hc]
    simp
  rw [hcinv, hc]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans hq)

end Functoriality
section PointedHomotopy

open P202Specs.Topology (PointedMap)
open ContinuousMap

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

private theorem basedMap_ext {f g : Topology.BasedMap x y} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem loopMap_id (x : X) :
    (Topology.loopMap (PointedMap.id x)).map = ContinuousMap.id _ := by
  ext p t
  rfl

private theorem loopMap_comp (f : Topology.BasedMap x y) (g : Topology.BasedMap y z) :
    (Topology.loopMap (g.comp f)).map =
      (Topology.loopMap g).map.comp (Topology.loopMap f).map := by
  ext p t
  rfl

private theorem piSuccMap_id (x : X) (n : ℕ) :
    Topology.piSuccMap n (PointedMap.id x) = MonoidHom.id _ := by
  ext a
  induction a using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk _ (P202Specs.Topology.cubeMap (PointedMap.id x) p) = Quotient.mk _ p
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)

private theorem piSuccMap_comp (f : Topology.BasedMap x y) (g : Topology.BasedMap y z) (n : ℕ) :
    Topology.piSuccMap n (g.comp f) = (Topology.piSuccMap n g).comp (Topology.piSuccMap n f) := by
  ext a
  induction a using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk _ (P202Specs.Topology.cubeMap (g.comp f) p) =
      Quotient.mk _ (P202Specs.Topology.cubeMap g (P202Specs.Topology.cubeMap f p))
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)

private theorem piSuccMap_of_homotopy {f g : Topology.BasedMap x y}
    (h : f.map.HomotopicRel g.map {x}) (n : ℕ) :
    Topology.piSuccMap n f = Topology.piSuccMap n g := by
  obtain ⟨H⟩ := h
  ext a
  induction a using Quotient.inductionOn with
  | _ p =>
    change Quotient.mk _ (P202Specs.Topology.cubeMap f p) =
      Quotient.mk _ (P202Specs.Topology.cubeMap g p)
    apply Quotient.sound
    refine ⟨{
      toFun := fun t => H (t.1, p t.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
      map_zero_left := fun t => H.apply_zero (p t)
      map_one_left := fun t => H.apply_one (p t)
      prop' := ?_ }⟩
    intro s t ht
    change H (s, p t) = f.map (p t)
    rw [GenLoop.boundary p t ht]
    exact H.eq_fst s (Set.mem_singleton x)

private def loopHomotopy {f g : Topology.BasedMap x y} (H : f.map.HomotopyRel g.map {x}) :
    (Topology.loopMap f).map.HomotopyRel (Topology.loopMap g).map {Path.refl x} where
  toFun p := ⟨⟨fun t => H (p.1, p.2 t), H.continuous.comp
    (continuous_const.prodMk p.2.continuous)⟩,
    by
      change H (p.1, p.2 0) = y
      exact (congrArg (fun r => H (p.1,r)) p.2.source).trans
        ((H.eq_fst p.1 (Set.mem_singleton x)).trans f.point),
    by
      change H (p.1, p.2 1) = y
      exact (congrArg (fun r => H (p.1,r)) p.2.target).trans
        ((H.eq_fst p.1 (Set.mem_singleton x)).trans f.point)⟩
  continuous_toFun := Path.continuous_uncurry_iff.mp (H.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  map_zero_left p := Path.ext (funext fun t => H.apply_zero (p t))
  map_one_left p := Path.ext (funext fun t => H.apply_one (p t))
  prop' s p hp := by
    obtain rfl : p = Path.refl x := hp
    exact Path.ext (funext fun t => H.eq_fst s (Set.mem_singleton x))

end PointedHomotopy

section ActionLaws

open P202Specs.Topology (PointedMap)

variable {E D H : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
  {A : ExactStructure E} {B : ExactStructure D} {T : ExactStructure H}
  {F : E ⥤ D} {G : D ⥤ H}

theorem bqMap_id (h : A.IsExactFunctor A (𝟭 E)) :
    bqMap h = PointedMap.id (zeroVertex A) := by
  apply basedMap_ext
  change (Topology.classifyingSpace.map (pointedQFunctor h).toCatHom).hom = ContinuousMap.id _
  rw [pointedQFunctor_id]
  change (Topology.classifyingSpace.map (𝟙 (Cat.of (QuillenCategory A)))).hom =
    ContinuousMap.id _
  exact congrArg (fun f : BQ A ⟶ BQ A => f.hom) (Topology.classifyingSpace.map_id _)

/-- The unadjusted classifying map and the pointed representative are homotopic.
The trace of the marked vertex is the edge of the zero-object isomorphism. -/
theorem bqMap_pointing (hF : A.IsExactFunctor B F) :
    ∃ h : (Topology.classifyingSpace.map (QuillenCategory.map hF).toCatHom).hom.Homotopy
      (bqMap hF).map,
      ∀ t : I, h (t, zeroVertex A) =
        Topology.classifyingEdge
          (QuillenCategory.ofIso (X := (QuillenCategory.map hF).obj (qZero A))
            (Y := qZero B) (mapZeroIso hF)).hom t := by
  refine ⟨classifyingIsoHomotopy (pointedQIso hF), fun t => ?_⟩
  have hc := (pointedQAction hF).comparison_at_zero
  exact (classifyingIsoHomotopy_trace (pointedQIso hF) (qZero A) t).trans
    (classifyingEdge_heq rfl (pointedQFunctor_zero hF) hc t)

theorem bqMap_comp (hF : A.IsExactFunctor B F) (hG : B.IsExactFunctor T G)
    (hFG : A.IsExactFunctor T (F ⋙ G)) :
    (bqMap hFG).map.HomotopicRel ((bqMap hG).comp (bqMap hF)).map {zeroVertex A} := by
  obtain ⟨e, he⟩ := pointedQFunctor_comp hF hG hFG
  have hc : (Topology.classifyingSpace.map
      (pointedQFunctor hF ⋙ pointedQFunctor hG).toCatHom).hom =
      ((bqMap hG).comp (bqMap hF)).map := by
    change (Topology.classifyingSpace.map
      ((pointedQFunctor hF).toCatHom ≫ (pointedQFunctor hG).toCatHom)).hom = _
    rw [CategoryTheory.Functor.map_comp]
    rfl
  refine ⟨{
    toHomotopy := (classifyingIsoHomotopy e).cast rfl hc
    prop' := ?_ }⟩
  intro t x hx
  obtain rfl : x = zeroVertex A := hx
  exact (classifyingIsoHomotopy_fixed e (qZero A) (qZero T) (pointedQFunctor_zero hFG)
    ((congrArg (pointedQFunctor hG).obj (pointedQFunctor_zero hF)).trans (pointedQFunctor_zero hG))
    he t).trans (bqMap hFG).point.symm

theorem spaceMap_id (h : A.IsExactFunctor A (𝟭 E)) :
    (spaceMap h).map = ContinuousMap.id _ := by
  change (Topology.loopMap (bqMap h)).map = _
  rw [bqMap_id]
  exact loopMap_id _

/-- The Q-loop-space construction respects composition in the based homotopy category. -/
theorem spaceMap_comp (hF : A.IsExactFunctor B F) (hG : B.IsExactFunctor T G)
    (hFG : A.IsExactFunctor T (F ⋙ G)) :
    (spaceMap hFG).map.HomotopicRel ((spaceMap hG).map.comp (spaceMap hF).map) {KBasepoint A} :=
  ⟨(loopHomotopy (bqMap_comp hF hG hFG).some).cast rfl (loopMap_comp (bqMap hF) (bqMap hG))⟩

theorem groupMap_id (h : A.IsExactFunctor A (𝟭 E)) (n : ℕ) :
    groupMap h n = MonoidHom.id (KGroup A n) := by
  change Topology.piSuccMap n (bqMap h) = _
  rw [bqMap_id]
  exact piSuccMap_id _ n

theorem groupMap_comp (hF : A.IsExactFunctor B F) (hG : B.IsExactFunctor T G)
    (hFG : A.IsExactFunctor T (F ⋙ G)) (n : ℕ) :
    groupMap hFG n = (groupMap hG n).comp (groupMap hF n) :=
  (piSuccMap_of_homotopy (bqMap_comp hF hG hFG) n).trans (piSuccMap_comp _ _ n)

/-- The linked exact-functor maps on classifying spaces, loop spaces and groups. -/
def exactMaps (hF : A.IsExactFunctor B F) : Specs.C04.ExactMaps hF where
  q := pointedQAction hF
  bq := bqMap hF
  space := spaceMap hF
  group := groupMap hF
  bq_formula := bqMap_formula hF
  space_formula := rfl
  group_formula _ := rfl
  pointing := ⟨classifyingIsoHomotopy (pointedQIso hF),
    classifyingIsoHomotopy_trace (pointedQIso hF) (qZero A)⟩

theorem exactFunctorialAction : Specs.C04.ExactFunctorialAction.{u,v} := by
  refine ⟨@exactMaps, ?_, ?_⟩
  · intro E _ _ _ A h
    exact ⟨congrArg P202Specs.Topology.PointedMap.map (bqMap_id h), spaceMap_id h, groupMap_id h⟩
  · intro E D H _ _ _ _ _ _ _ _ _ A B T F G hF hG hFG
    exact ⟨bqMap_comp hF hG hFG, spaceMap_comp hF hG hFG, groupMap_comp hF hG hFG⟩

end ActionLaws

end KTheoryFoundations.QuillenKSpace
