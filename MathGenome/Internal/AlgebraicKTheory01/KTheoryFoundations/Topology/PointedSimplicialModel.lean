import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.WeakEquivalenceThroughSkeleta
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PointedSimplicialModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.Order.Preorder.Chain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation

noncomputable section

open CategoryTheory Opposite Convexity P202.Cellular Topology
open scoped Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.Topology

/-- The order complex of a poset consists of its finite nonempty chains. -/
def orderComplex (V : Type u) [PartialOrder V] : AbstractSimplicialComplex V where
  simplices := {s | s.Nonempty ∧ IsChain (· < ·) (s : Set V)}
  nonempty := fun _ hs ↦ hs.1
  face := fun hs hts ht ↦ ⟨ht, hs.2.mono (by exact_mod_cast hts)⟩

@[simp]
theorem singleton_mem_orderComplex {V : Type u} [PartialOrder V] (b : V) :
    ({b} : Finset V) ∈ (orderComplex V).simplices := by
  refine ⟨Finset.singleton_nonempty _, ?_⟩
  rw [Finset.coe_singleton]
  exact IsChain.singleton

namespace OrderComplex

variable {V : Type u} [PartialOrder V]

open private realizationChart realizationChart_zero realizationChart_map
  realizationLift realizationLift_chart realizationChart_continuous_iff
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev Coordinates (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

private theorem monotone_simplex {n : SimplexCategory} (x : (nerve V).obj (op n)) :
    Monotone x.obj := fun _ _ h ↦ leOfHom (x.map (homOfLE h))

private def simplexRange {n : SimplexCategory} (x : (nerve V).obj (op n)) :
    (orderComplex V).Simplex := by
  classical
  refine ⟨Finset.univ.image x.obj, Finset.univ_nonempty.image _, ?_⟩
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  rcases le_total i j with hij | hji
  · exact Or.inl (lt_of_le_of_ne (monotone_simplex x hij) hab)
  · exact Or.inr (lt_of_le_of_ne (monotone_simplex x hji) hab.symm)

private def rangeVertex {n : SimplexCategory} (x : (nerve V).obj (op n))
    (i : Fin (n.len + 1)) : (simplexRange x).val :=
  ⟨x.obj i, by classical exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private def chainCoordinates {n : SimplexCategory} (x : (nerve V).obj (op n))
    (t : Coordinates n) : (orderComplex V).Realization :=
  (orderComplex V).simplexChart (simplexRange x) (t.map (rangeVertex x))

private theorem chainCoordinates_val {n : SimplexCategory} (x : (nerve V).obj (op n))
    (t : Coordinates n) : (chainCoordinates x t).val = t.map x.obj :=
  StdSimplex.map_map _ _ _

private theorem chainCoordinates_map {m n : SimplexCategory} (a : m ⟶ n)
    (x : (nerve V).obj (op n)) (t : Coordinates m) :
    chainCoordinates ((nerve V).map a.op x) t = chainCoordinates x (t.map a) := by
  apply Subtype.ext
  rw [chainCoordinates_val, chainCoordinates_val, StdSimplex.map_map]
  rfl

/-- Push forward the barycentric coordinates of each simplex along its chain of vertices. -/
def fromNerve (V : Type u) [PartialOrder V] :
    C(realization.obj (nerve V), (orderComplex V).Realization) where
  toFun := realizationLift (nerve V) (fun x t ↦ chainCoordinates x t)
    (fun a x t ↦ chainCoordinates_map a x t)
  continuous_toFun := by
    rw [realizationChart_continuous_iff]
    intro n x
    have h : (realizationLift (nerve V) (fun x t ↦ chainCoordinates x t)
        (fun a x t ↦ chainCoordinates_map a x t)) ∘ realizationChart x =
        chainCoordinates x := by
      funext t
      exact realizationLift_chart _ _ x t
    rw [h]
    exact (P202.Topology.simplicialChartContinuous _ _).comp
      (StdSimplex.continuous_map ℝ _)

private theorem fromNerve_chart {n : SimplexCategory} (x : (nerve V).obj (op n))
    (t : Coordinates n) : fromNerve V (realizationChart x t) = chainCoordinates x t :=
  realizationLift_chart _ (fun a x t ↦ chainCoordinates_map a x t) x t

/-- The vertex indexed by an element of the poset in the weak order complex. -/
def vertexPoint (b : V) : (orderComplex V).Realization :=
  ⟨StdSimplex.single b, by
    classical
    simp [StdSimplex.single]⟩

@[simp]
theorem fromNerve_vertex (b : V) :
    fromNerve V (vertex (X := nerve V) (nerveEquiv.symm b)) = vertexPoint b := by
  let x : (nerve V).obj (op ⦋0⦌) := nerveEquiv.symm b
  let t : Coordinates ⦋0⦌ := StdSimplex.single (0 : Fin 1)
  change fromNerve V (vertex x) = vertexPoint b
  rw [← realizationChart_zero x t, fromNerve_chart]
  apply Subtype.ext
  rw [chainCoordinates_val]
  exact StdSimplex.map_single _ _

private def dimension (s : (orderComplex V).Simplex) : SimplexCategory :=
  ⦋s.val.card - 1⦌

private def enumerate (s : (orderComplex V).Simplex) :
    Fin ((dimension s).len + 1) ≃o s.val := by
  classical
  letI : LinearOrder s.val := (show IsChain (· < ·) (s.val : Set V) from s.prop.2).linearOrder
  apply Fintype.orderIsoFinOfCardEq
  rw [Fintype.card_coe]
  exact (Nat.sub_add_cancel (Finset.card_pos.mpr s.prop.1)).symm

private def orderedSimplex (s : (orderComplex V).Simplex) :
    (nerve V).obj (op (dimension s)) :=
  ((show Monotone (Subtype.val : s.val → V) from fun _ _ h ↦ h).comp
    (enumerate s).monotone).functor

private def operatorOfChain {n : SimplexCategory} (x : (nerve V).obj (op n))
    (s : (orderComplex V).Simplex) (h : ∀ i, x.obj i ∈ s.val) : n ⟶ dimension s :=
  SimplexCategory.Hom.mk ⟨fun i ↦ (enumerate s).symm ⟨x.obj i, h i⟩,
    fun _ _ hij ↦ (enumerate s).symm.monotone
      (show _ ≤ _ from monotone_simplex x hij)⟩

private theorem operatorOfChain_eq {n : SimplexCategory} (x : (nerve V).obj (op n))
    (s : (orderComplex V).Simplex) (h : ∀ i, x.obj i ∈ s.val) :
    (nerve V).map (operatorOfChain x s h).op (orderedSimplex s) = x := by
  apply nerve.ext_of_isThin
  funext i
  change ((enumerate s) ((enumerate s).symm ⟨x.obj i, h i⟩)).val = x.obj i
  simp

private theorem chart_injective (s : (orderComplex V).Simplex) :
    Function.Injective ((orderComplex V).simplexChart s) := by
  intro p q hpq
  apply StdSimplex.ext
  apply Finsupp.mapDomain_injective Subtype.val_injective
  exact congrArg (fun x : (orderComplex V).Realization ↦ x.val.weights) hpq

private def supportSimplex (p : (orderComplex V).Realization) :
    (orderComplex V).Simplex :=
  ⟨p.val.weights.support, p.prop⟩

private theorem exists_chart_support (p : (orderComplex V).Realization) :
    ∃ t, (orderComplex V).simplexChart (supportSimplex p) t = p := by
  have hp : p.val ∈ Set.range
      (StdSimplex.map (Subtype.val : (supportSimplex p).val → V)) := by
    apply (StdSimplex.mem_range_map_iff _ _).2
    intro v hv
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hv ⟨⟨v, h⟩, rfl⟩
  obtain ⟨t, ht⟩ := hp
  exact ⟨t, Subtype.ext ht⟩

private def inverseFun (p : (orderComplex V).Realization) : realization.obj (nerve V) :=
  let s := supportSimplex p
  realizationChart (orderedSimplex s)
    ((exists_chart_support p).choose.map (enumerate s).symm)

/-- The inverse on any closed simplex is the canonical parametrization of its
increasing list of vertices in the nerve. -/
private theorem inverseFun_chart (s : (orderComplex V).Simplex)
    (t : (orderComplex V).GeometricSimplex s) :
    inverseFun ((orderComplex V).simplexChart s t) =
      realizationChart (orderedSimplex s) (t.map (enumerate s).symm) := by
  classical
  let p := (orderComplex V).simplexChart s t
  let r := supportSimplex p
  let w := (exists_chart_support p).choose
  have hsub : r.val ⊆ s.val := by
    intro x hx
    have h' : x ∈ t.weights.support.image (Subtype.val : s.val → V) :=
      Finsupp.mapDomain_support hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h'
    exact y.prop
  let inc : r.val → s.val := fun i ↦ ⟨i.val, hsub i.prop⟩
  let a := operatorOfChain (orderedSimplex r) s
    (fun i ↦ hsub ((enumerate r) i).prop)
  have ha : (nerve V).map a.op (orderedSimplex s) = orderedSimplex r :=
    operatorOfChain_eq _ _ _
  have ht : w.map inc = t := by
    apply chart_injective s
    apply Subtype.ext
    change (w.map inc).map Subtype.val = t.map Subtype.val
    rw [StdSimplex.map_map]
    exact congrArg (fun z : (orderComplex V).Realization ↦ z.val)
      (exists_chart_support p).choose_spec
  change realizationChart (orderedSimplex r) (w.map (enumerate r).symm) = _
  rw [← ha, realizationChart_map, ← ht, StdSimplex.map_map, StdSimplex.map_map]
  congr 1
  apply congrArg (StdSimplex.map · w)
  funext j
  change (enumerate s).symm
    (inc ((enumerate r) ((enumerate r).symm j))) = (enumerate s).symm (inc j)
  simp

/-- Realize each finite chain by the corresponding simplex of the nerve. -/
def toNerve (V : Type u) [PartialOrder V] :
    C((orderComplex V).Realization, realization.obj (nerve V)) where
  toFun := inverseFun
  continuous_toFun := by
    rw [continuous_iSup_dom]
    intro s
    rw [continuous_coinduced_dom]
    have h : inverseFun ∘ (orderComplex V).simplexChart s =
        realizationChart (orderedSimplex s) ∘ StdSimplex.map (enumerate s).symm :=
      funext (inverseFun_chart s)
    rw [h]
    exact (realizationChart (orderedSimplex s)).continuous.comp (StdSimplex.continuous_map ℝ _)

private theorem fromNerve_toNerve (p : (orderComplex V).Realization) :
    fromNerve V (toNerve V p) = p := by
  obtain ⟨t, ht⟩ := exists_chart_support p
  conv_lhs => rw [← ht]
  change fromNerve V (inverseFun ((orderComplex V).simplexChart _ t)) = _
  rw [inverseFun_chart, fromNerve_chart]
  apply Subtype.ext
  rw [chainCoordinates_val, StdSimplex.map_map]
  calc
    _ = t.map (Subtype.val : (supportSimplex p).val → V) := by
      change t.map (fun j ↦ ((enumerate _) ((enumerate _).symm j)).val) = _
      simp
    _ = p.val := congrArg Subtype.val ht

private theorem toNerve_fromNerve (p : realization.obj (nerve V)) :
    toNerve V (fromNerve V p) = p := by
  obtain ⟨n, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (nerve V) p
  change toNerve V (fromNerve V (realizationChart x t)) = realizationChart x t
  rw [fromNerve_chart]
  change inverseFun ((orderComplex V).simplexChart (simplexRange x)
    (t.map (rangeVertex x))) = _
  rw [inverseFun_chart, StdSimplex.map_map]
  let a := operatorOfChain x (simplexRange x) (fun i ↦ (rangeVertex x i).prop)
  have ha : (nerve V).map a.op (orderedSimplex (simplexRange x)) = x :=
    operatorOfChain_eq _ _ _
  conv_rhs => rw [← ha, realizationChart_map]
  rfl

/-- A poset nerve realizes to the weak simplicial complex of its finite chains. -/
def nerveHomeomorph (V : Type u) [PartialOrder V] :
    realization.obj (nerve V) ≃ₜ (orderComplex V).Realization where
  toFun := fromNerve V
  invFun := toNerve V
  left_inv := toNerve_fromNerve
  right_inv := fromNerve_toNerve
  continuous_toFun := (fromNerve V).continuous
  continuous_invFun := (toNerve V).continuous

@[simp]
theorem nerveHomeomorph_vertex (b : V) :
    nerveHomeomorph V (vertex (X := nerve V) (nerveEquiv.symm b)) = vertexPoint b :=
  fromNerve_vertex b

end OrderComplex

private def basedHomotopyEquivOfHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (e : X ≃ₜ Y) (h : e x = y) : BasedHomotopyEquiv x y where
  forward := ⟨⟨e, e.continuous⟩, h⟩
  backward := ⟨⟨e.symm, e.symm.continuous⟩,
    (congrArg e.symm h).symm.trans (e.symm_apply_apply x)⟩
  left := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id X) _).cast
    (by ext z; exact (e.symm_apply_apply z).symm) rfl
  right := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id Y) _).cast
    (by ext z; exact (e.apply_symm_apply z).symm) rfl

/-- The realization of a poset nerve carries the required pointed model at
every simplicial vertex. -/
theorem pointedSimplicialModel_nerve {V : Type u} [PartialOrder V]
    (a : (nerve V) _⦋0⦌) :
    ∃ (K : AbstractSimplicialComplex V) (b : V)
      (hb : ({b} : Finset V) ∈ K.simplices),
      let p : K.Realization := ⟨StdSimplex.single b, by
        simpa [StdSimplex.single] using hb⟩
      Nonempty (BasedHomotopyEquiv (vertex a) p) := by
  obtain ⟨b, rfl⟩ := (@nerveEquiv V _).symm.surjective a
  exact ⟨orderComplex V, b, singleton_mem_orderComplex b,
    ⟨basedHomotopyEquivOfHomeomorph (OrderComplex.nerveHomeomorph V)
      (OrderComplex.nerveHomeomorph_vertex b)⟩⟩

section FatRealization

open private realizationChart realizationChart_zero realizationChart_map
  realizationChart_continuous_iff realizationChart_naturality
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def faceHom {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1)) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk a.toOrderHom

/-- Retain every simplex and glue only injective face operators. -/
def underlyingDeltaComplex (X : SSet.{u}) : DeltaComplex.{u} where
  Simplex n := X _⦋n⦌
  face a x := X.map (faceHom a).op x
  face_id n x := by
    have h : faceHom (OrderEmbedding.id (Fin (n + 1))) = 𝟙 ⦋n⦌ := by
      ext i
      rfl
    simp [h]
  face_comp a b x := by
    have h : faceHom (a.comp b) = faceHom a ≫ faceHom b := by
      ext i
      rfl
    rw [h, op_comp, Functor.map_comp]
    rfl

/-- The face-only realization with its weak quotient topology. -/
abbrev FatRealization (X : SSet.{u}) := (underlyingDeltaComplex X).Realization

/-- The marked zero-cell of the face-only realization. -/
def fatVertex {X : SSet.{u}} (a : X _⦋0⦌) : FatRealization X :=
  (underlyingDeltaComplex X).simplexChart 0 a (StdSimplex.single (0 : Fin 1))

namespace DeltaComplex

/-- The face category keeps each face embedding as a separate arrow, even
when two faces of the same simplex have the same label. -/
structure FaceCategory (D : P202.Cellular.DeltaComplex.{u}) where
  dim : ℕ
  label : D.Simplex dim

namespace FaceCategory

variable {D : P202.Cellular.DeltaComplex.{u}}

instance : Category.{0} (FaceCategory D) where
  Hom x y := {a : Fin (x.dim + 1) ↪o Fin (y.dim + 1) // D.face a y.label = x.label}
  id x := ⟨OrderEmbedding.id _, D.face_id _ _⟩
  comp f g := ⟨f.val.comp g.val, by rw [← D.face_comp, g.prop, f.prop]⟩
  id_comp _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  comp_id _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- The ordered inclusion of the positions of the source face. -/
def embedding {x y : FaceCategory D} (f : x ⟶ y) : Fin (x.dim + 1) ↪o Fin (y.dim + 1) :=
  f.val

theorem label_face {x y : FaceCategory D} (f : x ⟶ y) :
    D.face (embedding f) y.label = x.label := f.prop

/-- The face category maps faithfully to the simplex category. -/
def forgetToSimplex (D : P202.Cellular.DeltaComplex.{u}) : FaceCategory D ⥤ SimplexCategory where
  obj x := ⦋x.dim⦌
  map f := faceHom (embedding f)
  map_id _ := SimplexCategory.Hom.ext _ _ rfl
  map_comp _ _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

instance (D : P202.Cellular.DeltaComplex.{u}) : (forgetToSimplex D).Faithful where
  map_injective h := Subtype.ext (DFunLike.ext _ _ fun i ↦
    SimplexCategory.congr_toOrderHom_apply h i)

instance {x y : FaceCategory D} (f : x ⟶ y) : Mono ((forgetToSimplex D).map f) :=
  SimplexCategory.mono_iff_injective.mpr (embedding f).injective

theorem dim_le {x y : FaceCategory D} (f : x ⟶ y) : x.dim ≤ y.dim :=
  SimplexCategory.len_le_of_mono ((forgetToSimplex D).map f)

theorem eq_of_dim_eq {x y : FaceCategory D} (f : x ⟶ y) (hd : x.dim = y.dim) : x = y := by
  cases x with
  | mk m x =>
    cases y with
    | mk n y =>
      change m = n at hd
      subst n
      let a : ⦋m⦌ ⟶ ⦋m⦌ := (forgetToSimplex D).map f
      have : Mono a := inferInstanceAs (Mono ((forgetToSimplex D).map f))
      have hmap : a = 𝟙 ⦋m⦌ := SimplexCategory.eq_id_of_mono a
      have h : embedding f = OrderEmbedding.id _ := DFunLike.ext _ _ fun i ↦
        SimplexCategory.congr_toOrderHom_apply hmap i
      have he := label_face f
      rw [h, D.face_id] at he
      cases he
      rfl

theorem hom_eqToHom_of_dim_eq {x y : FaceCategory D} (f : x ⟶ y) (hd : x.dim = y.dim) :
    f = eqToHom (eq_of_dim_eq f hd) := by
  have he := eq_of_dim_eq f hd
  subst y
  apply (forgetToSimplex D).map_injective
  exact (SimplexCategory.eq_id_of_mono ((forgetToSimplex D).map f)).trans
    ((forgetToSimplex D).map_id x).symm

private theorem degenerate_of_dim_eq {n : ℕ} (x : (nerve (FaceCategory D)) _⦋n + 1⦌)
    (i : Fin (n + 1)) (h : (x.obj i.castSucc).dim = (x.obj i.succ).dim) :
    x ∈ (nerve (FaceCategory D)).degenerate (n + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ]
  refine Set.mem_iUnion.mpr ⟨i, (nerve (FaceCategory D)).δ i.castSucc x, ?_⟩
  let g : Fin (n + 2) →o Fin (n + 2) :=
    (SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc).toOrderHom
  let y : ComposableArrows (FaceCategory D) (n + 1) := g.monotone.functor ⋙ x
  change y = x
  let u (j : Fin (n + 2)) := i.castSucc.succAbove (i.predAbove j)
  have hu (j : Fin (n + 2)) : g j = u j := rfl
  have hu₀ : u i.castSucc = i.succ := by simp [u]
  have hu₁ {j : Fin (n + 2)} (hj : j ≠ i.castSucc) : u j = j :=
    Fin.succAbove_predAbove hj
  have hle (j : Fin (n + 2)) : j ≤ g j := by
    rw [hu]
    by_cases hj : j = i.castSucc
    · rw [hj, hu₀]
      exact i.castSucc_le_succ
    · rw [hu₁ hj]
  have hrank (j : Fin (n + 2)) : (x.obj j).dim = (x.obj (g j)).dim := by
    rw [hu]
    by_cases hj : j = i.castSucc
    · rwa [hj, hu₀]
    · rw [hu₁ hj]
  have he (j : Fin (n + 2)) : x.obj j = y.obj j :=
    eq_of_dim_eq (x.map (homOfLE (hle j))) (hrank j)
  symm
  refine Functor.ext_of_iso (NatIso.ofComponents (fun j ↦ eqToIso (he j)) ?_) he
    (fun _ ↦ rfl)
  intro j k a
  have hmap (j : Fin (n + 2)) : eqToHom (he j) = x.map (homOfLE (hle j)) :=
    (hom_eqToHom_of_dim_eq _ (hrank j)).symm
  simp only [eqToIso.hom, hmap]
  change x.map a ≫ x.map (homOfLE (hle k)) =
    x.map (homOfLE (hle j)) ≫ x.map (homOfLE (g.monotone (leOfHom a)))
  rw [← x.map_comp, ← x.map_comp]
  congr 1

/-- In a nondegenerate flag, dimensions strictly increase. -/
theorem strictMono_dim_of_nonDegenerate {n : ℕ} {x : (nerve (FaceCategory D)) _⦋n⦌}
    (hx : x ∈ (nerve (FaceCategory D)).nonDegenerate n) :
    StrictMono (fun i ↦ (x.obj i).dim) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  refine lt_of_le_of_ne (dim_le (x.map (homOfLE i.castSucc_le_succ))) ?_
  intro hi
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact ((SSet.mem_degenerate_iff_notMem_nonDegenerate (nerve (FaceCategory D)) x).mp (degenerate_of_dim_eq x i hi)) hx

/-- The nerve of the face category is nonsingular even when a face label
has several occurrences in the same simplex of the original delta complex. -/
instance (D : P202.Cellular.DeltaComplex.{u}) : (nerve (FaceCategory D)).Nonsingular where
  mono := by
    intro n ⟨x, hx⟩
    have hi : Function.Injective x.obj :=
      fun _ _ h ↦ (strictMono_dim_of_nonDegenerate hx).injective (congrArg FaceCategory.dim h)
    simp only [NatTrans.mono_iff_mono_app, mono_iff_injective]
    intro ⟨⟨k⟩⟩ a b hab
    ext j : 1
    exact hi (Functor.congr_obj hab j)

end FaceCategory

end DeltaComplex

namespace DeltaComplex.FaceCategory

variable {D : P202.Cellular.DeltaComplex.{u}}

open private realizationLift realizationLift_chart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private continuous_iConvexComb_finite iConvexComb_weights
  from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation

private def barycenter (n : ℕ) : StandardSimplex n :=
  StdSimplex.subBarycenter Finset.univ Finset.univ_nonempty

private abbrev lastObject {n : SimplexCategory}
    (x : (nerve (FaceCategory D)).obj (op n)) := x.obj (Fin.last n.len)

private def lastFace {n : SimplexCategory} (x : (nerve (FaceCategory D)).obj (op n))
    (i : Fin (n.len + 1)) : x.obj i ⟶ lastObject x :=
  x.map (homOfLE (Fin.le_last i))

private def flagBarycenter {n : SimplexCategory} (x : (nerve (FaceCategory D)).obj (op n))
    (i : Fin (n.len + 1)) : StandardSimplex (lastObject x).dim :=
  (barycenter (x.obj i).dim).map (embedding (lastFace x i))

private def flagPoint {n : SimplexCategory} (x : (nerve (FaceCategory D)).obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))) : D.Realization :=
  D.simplexChart (lastObject x).dim (lastObject x).label (t.iConvexComb (flagBarycenter x))

set_option maxHeartbeats 600000 in
private theorem flagPoint_map {m n : SimplexCategory} (a : m ⟶ n)
    (x : (nerve (FaceCategory D)).obj (op n)) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    flagPoint ((nerve (FaceCategory D)).map a.op x) t = flagPoint x (t.map a) := by
  let y := (nerve (FaceCategory D)).map a.op x
  let f : lastObject y ⟶ lastObject x := lastFace x (a (Fin.last m.len))
  have hlabel := label_face f
  have hface := P202.Topology.deltaFaceCompatibility D (embedding f) (lastObject x).label
    (t.iConvexComb (flagBarycenter y))
  change flagPoint y t = _
  unfold flagPoint
  calc
    _ = D.simplexChart (lastObject x).dim (lastObject x).label
        ((t.iConvexComb (flagBarycenter y)).map (embedding f)) :=
      (congrArg (fun label ↦ D.simplexChart (lastObject y).dim label
        (t.iConvexComb (flagBarycenter y))) hlabel).symm.trans hface
    _ = _ := by
      apply congrArg (D.simplexChart (lastObject x).dim (lastObject x).label)
      rw [map_iConvexComb, iConvexComb_map]
      apply iConvexComb_congr
      intro j _
      have hh : lastFace y j ≫ f = lastFace x (a j) := by
        let a₁ : (a j) ⟶ (a (Fin.last m.len)) :=
          homOfLE (a.toOrderHom.monotone (Fin.le_last j))
        let a₂ : (a (Fin.last m.len)) ⟶ Fin.last n.len := homOfLE (Fin.le_last _)
        have he : a₁ ≫ a₂ = homOfLE (Fin.le_last (a j)) := Subsingleton.elim _ _
        exact (x.map_comp a₁ a₂).symm.trans (congrArg x.map he)
      change ((barycenter (x.obj (a j)).dim).map (embedding (lastFace y j))).map
          (embedding f) = (barycenter (x.obj (a j)).dim).map (embedding (lastFace x (a j)))
      refine (StdSimplex.map_map _ _ _).trans ?_
      exact congrArg (fun g : x.obj (a j) ⟶ lastObject x ↦
        (barycenter (x.obj (a j)).dim).map (embedding g)) hh

/-- Evaluate a flag by sending each entry to the barycenter of its face in
the last entry, then taking the given affine combination. -/
def barycentricRealizationMap (D : P202.Cellular.DeltaComplex.{u}) :
    C(realization.obj (nerve (FaceCategory D)), D.Realization) where
  toFun := realizationLift (nerve (FaceCategory D)) (fun x t ↦ flagPoint x t)
    (fun a x t ↦ flagPoint_map a x t)
  continuous_toFun := by
    rw [realizationChart_continuous_iff]
    intro n x
    have hc : (realizationLift (nerve (FaceCategory D)) (fun x t ↦ flagPoint x t)
        (fun a x t ↦ flagPoint_map a x t)) ∘ realizationChart x = flagPoint x :=
      funext fun t ↦ realizationLift_chart _ (fun a x t ↦ flagPoint_map a x t) x t
    rw [hc]
    exact (P202.Topology.deltaChartContinuous D _ _).comp
      (continuous_iConvexComb_finite (flagBarycenter x))

private def fullSimplex (n : ℕ) : AbstractSimplicialComplex (Fin (n + 1)) where
  simplices := {s | s.Nonempty}
  nonempty _ hs := hs
  face _ _ ht := ht

private instance (n : ℕ) : PartialOrder (fullSimplex n).Simplex :=
  PartialOrder.lift Subtype.val Subtype.val_injective

private theorem face_card_eq {n : ℕ} (s : (fullSimplex n).Simplex) :
    s.val.card = (s.val.card - 1) + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.mpr s.prop)).symm

private def enumFace {n : ℕ} (s : (fullSimplex n).Simplex) :
    Fin ((s.val.card - 1) + 1) ≃o s.val :=
  s.val.orderIsoOfFin (face_card_eq s)

private def faceInclusion {n : ℕ} (s : (fullSimplex n).Simplex) :
    Fin ((s.val.card - 1) + 1) ↪o Fin (n + 1) :=
  s.val.orderEmbOfFin (face_card_eq s)

private def inclusionOfLe {n : ℕ} {s t : (fullSimplex n).Simplex} (h : s ≤ t) :
    Fin ((s.val.card - 1) + 1) ↪o Fin ((t.val.card - 1) + 1) :=
  (enumFace s).toOrderEmbedding.trans
    ((OrderEmbedding.ofStrictMono (fun i : s.val ↦ (⟨i.val, h i.prop⟩ : t.val))
      (fun _ _ hi ↦ hi)).trans (enumFace t).symm.toOrderEmbedding)

private theorem inclusionOfLe_comp {n : ℕ} {s t : (fullSimplex n).Simplex}
    (h : s ≤ t) : (inclusionOfLe h).comp (faceInclusion t) = faceInclusion s := by
  apply DFunLike.ext
  intro i
  change ((enumFace t) ((enumFace t).symm ⟨(enumFace s i).val, h (enumFace s i).prop⟩)).val =
    (enumFace s i).val
  rw [OrderIso.apply_symm_apply]

/-- The face poset of the closed geometric simplex maps to the face category
by using the given simplex as its largest face. -/
private def simplexFaces (c : FaceCategory D) : (fullSimplex c.dim).Simplex ⥤ FaceCategory D where
  obj s := ⟨s.val.card - 1, D.face (faceInclusion s) c.label⟩
  map f := ⟨inclusionOfLe (leOfHom f), by
    rw [D.face_comp, inclusionOfLe_comp]⟩
  map_id s := by
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    change (enumFace s).symm ⟨(enumFace s i).val, _⟩ = i
    exact (enumFace s).symm_apply_apply i
  map_comp f g := by
    apply Subtype.ext
    apply DFunLike.ext
    intro i
    have hfg : ∀ j, faceInclusion _ (inclusionOfLe (leOfHom (f ≫ g)) j) =
        faceInclusion _ ((inclusionOfLe (leOfHom f)).comp (inclusionOfLe (leOfHom g)) j) := by
      intro j
      have h₁ := DFunLike.congr_fun (inclusionOfLe_comp (leOfHom (f ≫ g))) j
      have h₂ := DFunLike.congr_fun (inclusionOfLe_comp (leOfHom g))
        ((inclusionOfLe (leOfHom f)) j)
      have h₃ := DFunLike.congr_fun (inclusionOfLe_comp (leOfHom f)) j
      exact h₁.trans (h₃.symm.trans h₂.symm)
    exact (faceInclusion _).injective (hfg i)

private theorem barycenter_faceInclusion {n : ℕ} (s : (fullSimplex n).Simplex) :
    (barycenter (s.val.card - 1)).map (faceInclusion s) = (fullSimplex n).simplexBarycenter s := by
  apply StdSimplex.ext
  simp only [StdSimplex.weights_map, AbstractSimplicialComplex.simplexBarycenter,
    barycenter, StdSimplex.weights_subBarycenter, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, Finset.card_univ, Fintype.card_fin, ← face_card_eq s]
  have h := (Finset.sum_map Finset.univ (faceInclusion s).toEmbedding
    (fun i ↦ Finsupp.single i ((s.val.card : ℝ)⁻¹))).symm
  rw [show Finset.univ.map (faceInclusion s).toEmbedding = s.val from
    Finset.map_orderEmbOfFin_univ s.val (face_card_eq s)] at h
  exact h

private abbrev Faces (n : ℕ) := ULift.{u} (fullSimplex n).Simplex

private def nerveMapToSmallHoms {A B : Type u} [Category.{u} A] [Category.{0} B]
    (F : A ⥤ B) : (nerve A : SSet.{u}) ⟶ nerve B where
  app _ := ↾fun x ↦ x ⋙ F
  naturality _ _ _ := rfl

private def liftedSimplexFaces (c : FaceCategory D) : Faces.{u} c.dim ⥤ FaceCategory D :=
  (show Monotone (ULift.down : Faces.{u} c.dim → (fullSimplex c.dim).Simplex) from
    fun _ _ h ↦ h).functor ⋙ simplexFaces c

private def liftSubdivisionCoordinates {n : ℕ} (p : (fullSimplex n).barycentricSubdivision.Realization) :
    (orderComplex (Faces.{u} n)).Realization := by
  classical
  refine ⟨p.val.map ULift.up, StdSimplex.support_weights_nonempty _, ?_⟩
  intro a ha b hb hne
  have hsupport : (p.val.map (ULift.up : (fullSimplex n).Simplex → Faces.{u} n)).weights.support =
      p.val.weights.support.image ULift.up :=
    Finsupp.mapDomain_support_of_injective ULift.up_injective _
  rw [hsupport] at ha hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain h | h := p.prop.2 a' ha' b' hb'
  · exact Or.inl (lt_of_le_of_ne (show (ULift.up.{u} a' : Faces.{u} n) ≤ ULift.up b' from h) hne)
  · exact Or.inr (lt_of_le_of_ne (show (ULift.up.{u} b' : Faces.{u} n) ≤ ULift.up a' from h) hne.symm)

private def lowerSubdivisionCoordinates {n : ℕ} (p : (orderComplex (Faces.{u} n)).Realization) :
    (fullSimplex n).barycentricSubdivision.Realization := by
  classical
  refine ⟨p.val.map ULift.down, StdSimplex.support_weights_nonempty _, ?_⟩
  intro a ha b hb
  have hs : (p.val.map ULift.down).weights.support = p.val.weights.support.image ULift.down :=
    Finsupp.mapDomain_support_of_injective ULift.down_injective _
  rw [hs] at ha hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain rfl | h := eq_or_ne a' b'
  · exact Or.inl (fun _ hv ↦ hv)
  · exact (p.prop.2 ha' hb' h).imp (fun h' ↦ h'.le) (fun h' ↦ h'.le)

private def closedSimplexCoordinates (n : ℕ) (p : (orderComplex (Faces.{u} n)).Realization) :
    StandardSimplex n :=
  p.val.iConvexComb (fun s ↦ (fullSimplex n).simplexBarycenter s.down)

private theorem closedSimplexCoordinates_bijective (n : ℕ) :
    Function.Bijective (closedSimplexCoordinates.{u} n) := by
  let K := fullSimplex n
  constructor
  · intro p q hpq
    have hsub : K.subdivisionMap (lowerSubdivisionCoordinates p) =
        K.subdivisionMap (lowerSubdivisionCoordinates q) := by
      apply Subtype.ext
      change (p.val.map ULift.down).iConvexComb K.simplexBarycenter =
        (q.val.map ULift.down).iConvexComb K.simplexBarycenter
      simpa only [iConvexComb_map, closedSimplexCoordinates, K] using hpq
    have he := P202.Topology.subdivisionMap_injective K hsub
    have hw : p.val.map ULift.down = q.val.map ULift.down := congrArg Subtype.val he
    apply Subtype.ext
    have hid : (fun x : Faces.{u} n ↦ ULift.up.{u} x.down) = id := funext fun _ ↦ rfl
    simpa only [StdSimplex.map_map, hid, StdSimplex.map_id] using
      congrArg (StdSimplex.map (ULift.up.{u} : (fullSimplex n).Simplex → Faces.{u} n)) hw
  · intro t
    let w : K.Realization := ⟨t, t.support_weights_nonempty⟩
    obtain ⟨p, hp⟩ := P202.Topology.subdivisionMap_surjective K w
    refine ⟨liftSubdivisionCoordinates p, ?_⟩
    change (p.val.map ULift.up).iConvexComb
      (fun s : Faces.{u} n ↦ K.simplexBarycenter s.down) = t
    rw [iConvexComb_map]
    exact congrArg Subtype.val hp

private def closedSimplexHomeomorph (n : ℕ) :
    (orderComplex (Faces.{u} n)).Realization ≃ₜ StandardSimplex n := by
  let K := orderComplex (Faces.{u} n)
  let : CompactSpace K.Realization :=
    ⟨P202.Topology.finiteRealization_compact K (Set.toFinite _)⟩
  let : T2Space (StandardSimplex n) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  let e := Equiv.ofBijective _ (closedSimplexCoordinates_bijective.{u} n)
  have he : Continuous (closedSimplexCoordinates.{u} n) :=
    (continuous_iConvexComb_finite _).comp (P202.Topology.continuous_realization_coordinates K)
  exact (show Continuous e from he).homeoOfEquivCompactToT2

private theorem closedSimplexHomeomorph_apply {n : ℕ}
    (p : (orderComplex (Faces.{u} n)).Realization) :
    closedSimplexHomeomorph n p = closedSimplexCoordinates n p :=
  rfl

private def imageFace {b c : FaceCategory D} (f : b ⟶ c) : (fullSimplex c.dim).Simplex :=
  ⟨Finset.univ.image (embedding f), Finset.univ_nonempty.image _⟩

private theorem imageFace_comp_le {a b c : FaceCategory D} (f : a ⟶ b) (g : b ⟶ c) :
    imageFace (f ≫ g) ≤ imageFace g := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨embedding f j, Finset.mem_univ _, rfl⟩

private def toImageFace {b c : FaceCategory D} (f : b ⟶ c) :
    Fin (b.dim + 1) ≃o (imageFace f).val :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono (fun i ↦ (⟨embedding f i,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : (imageFace f).val))
      (embedding f).strictMono) (by
        rintro ⟨i, hi⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨j, rfl⟩)

private def enumerateImage {b c : FaceCategory D} (f : b ⟶ c) :
    (simplexFaces c).obj (imageFace f) ⟶ b := by
  let e := (enumFace (imageFace f)).trans (toImageFace f).symm
  have he : e.toOrderEmbedding.comp (embedding f) = faceInclusion (imageFace f) := by
    apply DFunLike.ext
    intro i
    change ((toImageFace f) ((toImageFace f).symm (enumFace (imageFace f) i))).val =
      (enumFace (imageFace f) i).val
    rw [OrderIso.apply_symm_apply]
  refine ⟨e.toOrderEmbedding, ?_⟩
  change D.face e.toOrderEmbedding b.label = D.face (faceInclusion (imageFace f)) c.label
  rw [← label_face f, D.face_comp, he]

private def imageFaceHom {b c : FaceCategory D} (f : b ⟶ c) :
    (simplexFaces c).obj (imageFace f) ⟶ c :=
  ⟨faceInclusion (imageFace f), rfl⟩

private theorem enumerateImage_comp {b c : FaceCategory D} (f : b ⟶ c) :
    enumerateImage f ≫ f = imageFaceHom f := by
  apply Subtype.ext
  apply DFunLike.ext
  intro i
  change ((toImageFace f) ((toImageFace f).symm (enumFace (imageFace f) i))).val =
    (enumFace (imageFace f) i).val
  rw [OrderIso.apply_symm_apply]

private theorem enumerateImage_dim {b c : FaceCategory D} (f : b ⟶ c) :
    ((simplexFaces c).obj (imageFace f)).dim = b.dim := by
  change (Finset.univ.image (embedding f)).card - 1 = b.dim
  rw [Finset.card_image_of_injective _ (embedding f).injective, Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]

private theorem imageFaceHom_naturality {a b c : FaceCategory D} (f : a ⟶ b) (g : b ⟶ c)
    (k : a ⟶ c) (hk : f ≫ g = k) (h : imageFace k ≤ imageFace g) :
    (simplexFaces c).map (homOfLE h) ≫ imageFaceHom g = imageFaceHom k := by
  subst k
  exact Subtype.ext (inclusionOfLe_comp h)

private theorem lastFace_comp {n : SimplexCategory} (x : (nerve (FaceCategory D)).obj (op n))
    {i j : Fin (n.len + 1)} (f : i ⟶ j) :
    x.map f ≫ lastFace x j = lastFace x i := by
  have h : f ≫ homOfLE (Fin.le_last j) = homOfLE (Fin.le_last i) := Subsingleton.elim _ _
  exact (x.map_comp f _).symm.trans (congrArg x.map h)

private def imageFlag {n : SimplexCategory} (x : (nerve (FaceCategory D)).obj (op n)) :
    (nerve (Faces.{u} (lastObject x).dim)).obj (op n) :=
  (show Monotone (fun i : Fin (n.len + 1) ↦ ULift.up.{u} (imageFace (lastFace x i))) from by
    intro i j hij
    change imageFace (lastFace x i) ≤ imageFace (lastFace x j)
    rw [← lastFace_comp x (homOfLE hij)]
    exact imageFace_comp_le _ _).functor

private instance {a b : FaceCategory D} (f : a ⟶ b) : Mono f :=
  (forgetToSimplex D).mono_of_mono_map (inferInstanceAs (Mono ((forgetToSimplex D).map f)))

private theorem imageFlag_map {n : SimplexCategory}
    (x : (nerve (FaceCategory D)).obj (op n)) :
    (nerveMapToSmallHoms (liftedSimplexFaces (lastObject x))).app _ (imageFlag x) = x := by
  let y : ComposableArrows (FaceCategory D) n.len := imageFlag x ⋙ liftedSimplexFaces (lastObject x)
  change y = x
  have he (i : Fin (n.len + 1)) : y.obj i = x.obj i :=
    eq_of_dim_eq (enumerateImage (lastFace x i)) (enumerateImage_dim (lastFace x i))
  have ha (i : Fin (n.len + 1)) : eqToHom (he i) = enumerateImage (lastFace x i) :=
    (hom_eqToHom_of_dim_eq _ (enumerateImage_dim (lastFace x i))).symm
  refine Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (he i)) ?_) he (fun _ ↦ rfl)
  intro i j f
  simp only [eqToIso.hom, ha]
  apply (cancel_mono (lastFace x j)).mp
  have hface : imageFace (lastFace x i) ≤ imageFace (lastFace x j) := by
    rw [← lastFace_comp x f]
    exact imageFace_comp_le _ _
  have hl : y.map f ≫ imageFaceHom (lastFace x j) = imageFaceHom (lastFace x i) :=
    imageFaceHom_naturality (x.map f) (lastFace x j) (lastFace x i) (lastFace_comp x f) hface
  have hleft : (y.map f ≫ enumerateImage (lastFace x j)) ≫ lastFace x j =
      imageFaceHom (lastFace x i) :=
    (Category.assoc _ _ _).trans
      ((congrArg (y.map f ≫ ·) (enumerateImage_comp (lastFace x j))).trans hl)
  have hright : (enumerateImage (lastFace x i) ≫ x.map f) ≫ lastFace x j =
      imageFaceHom (lastFace x i) :=
    (Category.assoc _ _ _).trans ((congrArg (enumerateImage (lastFace x i) ≫ ·)
      (lastFace_comp x f)).trans (enumerateImage_comp (lastFace x i)))
  exact hleft.trans hright.symm

private theorem barycentricRealizationMap_chart {n : SimplexCategory}
    (x : (nerve (FaceCategory D)).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    barycentricRealizationMap D (realizationChart x t) = flagPoint x t :=
  realizationLift_chart _ (fun a x t ↦ flagPoint_map a x t) x t

private theorem barycentricRealizationMap_simplexFaces (c : FaceCategory D)
    (z : realization.obj (nerve (Faces.{u} c.dim))) :
    barycentricRealizationMap D (realization.map (nerveMapToSmallHoms (liftedSimplexFaces c)) z) =
      D.simplexChart c.dim c.label ((OrderComplex.fromNerve _ z).val.iConvexComb
        (fun v ↦ (fullSimplex c.dim).simplexBarycenter v.down)) := by
  obtain ⟨n, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq _ z
  change barycentricRealizationMap D
      (realization.map (nerveMapToSmallHoms (liftedSimplexFaces c)) (realizationChart x t)) =
    D.simplexChart c.dim c.label
      ((OrderComplex.fromNerve _ (realizationChart x t)).val.iConvexComb
        (fun v ↦ (fullSimplex c.dim).simplexBarycenter v.down))
  rw [realizationChart_naturality, barycentricRealizationMap_chart,
    OrderComplex.fromNerve_chart, OrderComplex.chainCoordinates_val, iConvexComb_map]
  let y := (nerveMapToSmallHoms (liftedSimplexFaces c)).app _ x
  let s := (x.obj (Fin.last n.len)).down
  change flagPoint y t = _
  unfold flagPoint
  calc
    _ = D.simplexChart c.dim c.label ((t.iConvexComb (flagBarycenter y)).map (faceInclusion s)) :=
      P202.Topology.deltaFaceCompatibility D (faceInclusion s) c.label _
    _ = _ := by
      apply congrArg (D.simplexChart c.dim c.label)
      refine (map_iConvexComb (f := faceInclusion s) t (flagBarycenter y)).trans ?_
      apply iConvexComb_congr
      intro i _
      have hix : x.obj i ≤ x.obj (Fin.last n.len) :=
        leOfHom (x.map (homOfLE (Fin.le_last i)))
      have hi : (x.obj i).down ≤ s := hix
      change ((barycenter ((x.obj i).down.val.card - 1)).map
        (inclusionOfLe hi)).map (faceInclusion s) =
        (fullSimplex c.dim).simplexBarycenter (x.obj i).down
      refine (StdSimplex.map_map _ _ _).trans ?_
      have h := congrArg (fun e : Fin ((x.obj i).down.val.card - 1 + 1) ↪o Fin (c.dim + 1) ↦
        (barycenter ((x.obj i).down.val.card - 1)).map e)
        (inclusionOfLe_comp hi)
      exact h.trans (barycenter_faceInclusion (x.obj i).down)

private def fromClosedSimplex (c : FaceCategory D) :
    C(StandardSimplex c.dim, realization.obj (nerve (FaceCategory D))) :=
  (realization.map (nerveMapToSmallHoms (liftedSimplexFaces c))).hom.comp
    ((OrderComplex.toNerve (Faces.{u} c.dim)).comp
      ⟨(closedSimplexHomeomorph c.dim).symm, (closedSimplexHomeomorph c.dim).symm.continuous⟩)

private theorem barycentricRealizationMap_fromClosedSimplex
    (c : FaceCategory D) (t : StandardSimplex c.dim) :
    barycentricRealizationMap D (fromClosedSimplex c t) = D.simplexChart c.dim c.label t := by
  let p := (closedSimplexHomeomorph c.dim).symm t
  change barycentricRealizationMap D (realization.map (nerveMapToSmallHoms (liftedSimplexFaces c))
    (OrderComplex.toNerve (Faces.{u} c.dim) p)) = _
  rw [barycentricRealizationMap_simplexFaces, OrderComplex.fromNerve_toNerve]
  exact congrArg (D.simplexChart c.dim c.label) ((closedSimplexHomeomorph c.dim).apply_symm_apply t)

/-- Every point of a labelled closed simplex is the evaluation of some flag
in the barycentric subdivision of that simplex. -/
theorem barycentricRealizationMap_surjective (D : P202.Cellular.DeltaComplex.{u}) :
    Function.Surjective (barycentricRealizationMap D) := by
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨n, c, t⟩
  exact ⟨fromClosedSimplex ⟨n, c⟩ t, barycentricRealizationMap_fromClosedSimplex ⟨n, c⟩ t⟩

private theorem barycenter_map_of_dim_eq {b c : FaceCategory D} (f : b ⟶ c) (hd : b.dim = c.dim) :
    (barycenter b.dim).map (embedding f) = barycenter c.dim := by
  have he := hom_eqToHom_of_dim_eq f hd
  have hb := eq_of_dim_eq f hd
  subst c
  change f = 𝟙 b at he
  subst f
  exact StdSimplex.map_id _

private theorem imageFace_barycenter {b c : FaceCategory D} (f : b ⟶ c) :
    (fullSimplex c.dim).simplexBarycenter (imageFace f) = (barycenter b.dim).map (embedding f) := by
  have hm := congrArg (fun g : (simplexFaces c).obj (imageFace f) ⟶ c ↦
    (barycenter ((simplexFaces c).obj (imageFace f)).dim).map (embedding g)) (enumerateImage_comp f)
  have h := barycenter_map_of_dim_eq (enumerateImage f) (enumerateImage_dim f)
  exact (barycenter_faceInclusion _).symm.trans (hm.symm.trans
    ((StdSimplex.map_map _ (embedding (enumerateImage f) : _ → _) (embedding f : _ → _)).symm.trans
      (congrArg (StdSimplex.map (embedding f)) h)))

private theorem imageFlag_coordinates {n : SimplexCategory}
    (x : (nerve (FaceCategory D)).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    closedSimplexCoordinates (lastObject x).dim
        (OrderComplex.fromNerve _ (realizationChart (imageFlag x) t)) =
      t.iConvexComb (flagBarycenter x) := by
  rw [closedSimplexCoordinates, OrderComplex.fromNerve_chart, OrderComplex.chainCoordinates_val,
    iConvexComb_map]
  exact iConvexComb_congr (fun i _ ↦ imageFace_barycenter (lastFace x i))

private theorem fromClosedSimplex_flag {n : SimplexCategory}
    (x : (nerve (FaceCategory D)).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    fromClosedSimplex (lastObject x) (t.iConvexComb (flagBarycenter x)) = realizationChart x t := by
  let q := realizationChart (imageFlag x) t
  have hw : (closedSimplexHomeomorph (lastObject x).dim).symm (t.iConvexComb (flagBarycenter x)) =
      OrderComplex.fromNerve _ q := by
    apply (closedSimplexHomeomorph (lastObject x).dim).injective
    rw [Homeomorph.apply_symm_apply, closedSimplexHomeomorph_apply]
    exact (imageFlag_coordinates x t).symm
  change realization.map (nerveMapToSmallHoms (liftedSimplexFaces (lastObject x)))
    (OrderComplex.toNerve _ ((closedSimplexHomeomorph _).symm _)) = _
  rw [hw, OrderComplex.toNerve_fromNerve]
  exact (realizationChart_naturality _ (imageFlag x) t).trans
    (congrArg (fun z ↦ realizationChart z t) (imageFlag_map x))

private theorem flagCoordinates_pos {n : SimplexCategory}
    (x : (nerve (FaceCategory D)).obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1)))
    (ht : ∀ i, 0 < t.weights i) :
    t.iConvexComb (flagBarycenter x) ∈ standardSimplexInterior (lastObject x).dim := by
  classical
  intro i
  let j := Fin.last n.len
  let b := lastObject x
  have htop : lastFace x j = 𝟙 b := (x.map_id j)
  have hb : flagBarycenter x j = barycenter b.dim :=
    (congrArg (fun f : b ⟶ b ↦ (barycenter b.dim).map (embedding f)) htop).trans
      (StdSimplex.map_id _)
  have hi : 0 < (flagBarycenter x j).weights i := by
    rw [hb, barycenter, P202.Topology.subBarycenter_weight_of_mem _ _ (Finset.mem_univ i)]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr Finset.univ_nonempty))
  have hsum := congrArg (fun w : Fin (b.dim + 1) →₀ ℝ ↦ w i)
    (iConvexComb_weights t (flagBarycenter x))
  have hsum' : (t.iConvexComb (flagBarycenter x)).weights i =
      ∑ k ∈ t.weights.support, t.weights k * (flagBarycenter x k).weights i := by
    simpa only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] using hsum
  exact hsum'.symm ▸ (mul_pos (ht j) hi).trans_le (Finset.single_le_sum
    (f := fun j ↦ t.weights j * (flagBarycenter x j).weights i)
    (fun k _ ↦ mul_nonneg (t.nonneg k) ((flagBarycenter x k).nonneg i))
    (Finsupp.mem_support_iff.mpr (ht j).ne'))

open private interiorRealizationEquiv from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- Each point has a unique flag representative after imposing the simplex
operators. The top cell is determined by the positive barycentric weights. -/
theorem barycentricRealizationMap_injective (D : P202.Cellular.DeltaComplex.{u}) :
    Function.Injective (barycentricRealizationMap D) := by
  intro p q hpq
  obtain ⟨⟨n, x, t, ht⟩, rfl⟩ := (interiorRealizationEquiv (nerve (FaceCategory D))).surjective p
  obtain ⟨⟨m, y, s, hs⟩, rfl⟩ := (interiorRealizationEquiv (nerve (FaceCategory D))).surjective q
  change barycentricRealizationMap D (realizationChart x.val t) =
    barycentricRealizationMap D (realizationChart y.val s) at hpq
  rw [barycentricRealizationMap_chart, barycentricRealizationMap_chart] at hpq
  have he := P202.Topology.DeltaSupport.interior_quotient_unique D
    (flagCoordinates_pos x.val t ht) (flagCoordinates_pos y.val s hs) hpq
  let lift (r : D.SimplexSum) := fromClosedSimplex (⟨r.1, r.2.1⟩ : FaceCategory D) r.2.2
  exact (fromClosedSimplex_flag x.val t).symm.trans
    ((congrArg lift he).trans (fromClosedSimplex_flag y.val s))

/-- The first barycentric subdivision of a delta complex realizes
homeomorphically, as the nerve of its category of face incidences. -/
def barycentricHomeomorph (D : P202.Cellular.DeltaComplex.{u}) :
    realization.obj (nerve (FaceCategory D)) ≃ₜ D.Realization := by
  let e := Equiv.ofBijective (barycentricRealizationMap D)
    ⟨barycentricRealizationMap_injective D, barycentricRealizationMap_surjective D⟩
  have hi (n : ℕ) (c : D.Simplex n) : e.symm ∘ D.simplexChart n c = fromClosedSimplex ⟨n, c⟩ := by
    funext t
    apply e.injective
    exact (e.apply_symm_apply _).trans (barycentricRealizationMap_fromClosedSimplex ⟨n, c⟩ t).symm
  refine ⟨e, (barycentricRealizationMap D).continuous, ?_⟩
  apply continuous_def.mpr
  intro S hS
  apply (P202.Topology.deltaWeakTopology D _).mpr
  intro n c
  change IsOpen ((e.symm ∘ D.simplexChart n c) ⁻¹' S)
  rw [hi]
  exact hS.preimage (fromClosedSimplex ⟨n, c⟩).continuous

@[simp]
theorem barycentricHomeomorph_vertex (D : P202.Cellular.DeltaComplex.{u}) (a : D.Simplex 0) :
    barycentricHomeomorph D (vertex (X := nerve (FaceCategory D)) (nerveEquiv.symm ⟨0, a⟩)) =
      D.simplexChart 0 a (StdSimplex.single 0) := by
  let x : (nerve (FaceCategory D)).obj (op ⦋0⦌) := nerveEquiv.symm ⟨0, a⟩
  let t := StdSimplex.single (R := ℝ) (0 : Fin 1)
  change barycentricRealizationMap D (vertex x) = D.simplexChart 0 a t
  rw [← realizationChart_zero x t, barycentricRealizationMap_chart]
  exact congrArg (D.simplexChart 0 a) (Subsingleton.elim _ _)

end DeltaComplex.FaceCategory

private def deltaRealizationLift (D : DeltaComplex.{u}) {Y : Type v} [TopologicalSpace Y]
    (f : ∀ n, D.Simplex n → StandardSimplex n → Y)
    (hface : ∀ {m n} (a : Fin (m + 1) ↪o Fin (n + 1)) (c : D.Simplex n)
      (t : StandardSimplex m), f m (D.face a c) t = f n c (orderedAffineFace a t))
    (hcont : ∀ n c, Continuous (f n c)) : C(D.Realization, Y) where
  toFun := Quotient.lift (fun p : D.SimplexSum ↦ f p.1 p.2.1 p.2.2) (by
    intro p q hpq
    change Relation.EqvGen D.FaceRelation p q at hpq
    induction hpq with
    | rel p q h =>
      cases h with
      | face a c t => exact hface a c t
    | refl p => rfl
    | symm p q _ h => exact h.symm
    | trans p q r _ _ h₁ h₂ => exact h₁.trans h₂)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun n ↦
    continuous_sigma fun c ↦ hcont n c)

/-- Forget the distinction between degenerate simplices and their reductions. -/
def fatToRealization (X : SSet.{u}) : C(FatRealization X, realization.obj X) :=
  deltaRealizationLift (underlyingDeltaComplex X)
    (fun _ a t ↦ realizationChart a t)
    (fun a x t ↦ realizationChart_map (faceHom a) x t)
    (fun _ a ↦ (realizationChart a).continuous)

@[simp]
theorem fatToRealization_chart {X : SSet.{u}} {n : ℕ} (a : X _⦋n⦌)
    (t : StandardSimplex n) :
    fatToRealization X ((underlyingDeltaComplex X).simplexChart n a t) =
      simplexMap a (ULift.up t) :=
  rfl

@[simp]
theorem fatToRealization_vertex {X : SSet.{u}} (a : X _⦋0⦌) :
    fatToRealization X (fatVertex a) = vertex a :=
  realizationChart_zero a _

theorem fatToRealization_isQuotientMap (X : SSet.{u}) : IsQuotientMap (fatToRealization X) where
  surjective := by
    intro x
    obtain ⟨n, a, ⟨t⟩, rfl⟩ := exists_simplexMap_eq X x
    cases n with
    | mk n => exact ⟨(underlyingDeltaComplex X).simplexChart n a t, rfl⟩
  isCoinducing := ⟨by
    apply le_antisymm
    · let h : @Continuous _ _ inferInstance
          (TopologicalSpace.coinduced (fatToRealization X) inferInstance) (fatToRealization X) :=
        continuous_iff_coinduced_le.mpr le_rfl
      have hid : @Continuous _ _ inferInstance
          (TopologicalSpace.coinduced (fatToRealization X) inferInstance)
          (id : realization.obj X → realization.obj X) := by
        rw [realizationChart_continuous_iff]
        rintro ⟨n⟩ a
        have hcomp := @Continuous.comp (StandardSimplex n) (FatRealization X)
          (realization.obj X) _ _ (TopologicalSpace.coinduced (fatToRealization X) inferInstance)
          _ _ h (P202.Topology.deltaChartContinuous (underlyingDeltaComplex X) n a)
        exact hcomp
      simpa only [coinduced_id] using continuous_iff_coinduced_le.mp hid
    · exact continuous_iff_coinduced_le.mp (fatToRealization X).continuous⟩

/-- A simplicial map acts on the face-only realization by changing each
simplex label and retaining its barycentric coordinates. -/
def fatRealizationMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    C(FatRealization X, FatRealization Y) :=
  deltaRealizationLift (underlyingDeltaComplex X)
    (fun n x t ↦ (underlyingDeltaComplex Y).simplexChart n (f.app _ x) t)
    (by
      intro m n a x t
      change X _⦋n⦌ at x
      have hf := NatTrans.naturality_apply f (faceHom a).op x
      change (underlyingDeltaComplex Y).simplexChart m (f.app _ (X.map (faceHom a).op x)) t = _
      exact (congrArg (fun z : Y _⦋m⦌ ↦ (underlyingDeltaComplex Y).simplexChart m z t)
        hf).trans (P202.Topology.deltaFaceCompatibility (underlyingDeltaComplex Y) a (f.app _ x) t))
    (fun n x ↦ P202.Topology.deltaChartContinuous (underlyingDeltaComplex Y) n (f.app _ x))

@[simp]
theorem fatRealizationMap_chart {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (a : X _⦋n⦌) (t : StandardSimplex n) :
    fatRealizationMap f ((underlyingDeltaComplex X).simplexChart n a t) =
      (underlyingDeltaComplex Y).simplexChart n (f.app _ a) t :=
  rfl

/-- The fat realization is functorial in the simplicial set. -/
def fatRealizationFunctor : SSet.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (FatRealization X)
  map f := TopCat.ofHom (fatRealizationMap f)
  map_id X := by
    ext x
    refine Quotient.inductionOn x ?_
    rintro ⟨n, a, t⟩
    rfl
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x ?_
    rintro ⟨n, a, t⟩
    rfl

/-- Fat realization on the representable simplicial sets. -/
private abbrev fatSimplexDiagram : SimplexCategory ⥤ TopCat.{u} :=
  SSet.stdSimplex ⋙ fatRealizationFunctor

/-- Singular simplices parametrized by the fat standard simplices. -/
private abbrev fatSingular : TopCat.{u} ⥤ SSet.{u} where
  obj Y :=
    { obj := fun n ↦ fatSimplexDiagram.obj n.unop ⟶ Y
      map := fun f ↦ ↾fun h ↦ fatSimplexDiagram.map f.unop ≫ h
      map_id := by
        intro n
        apply ConcreteCategory.hom_ext
        intro h
        exact (congrArg (· ≫ h) (fatSimplexDiagram.map_id n.unop)).trans (Category.id_comp _)
      map_comp := by
        intro n m k f g
        apply ConcreteCategory.hom_ext
        intro h
        exact (congrArg (· ≫ h) (fatSimplexDiagram.map_comp g.unop f.unop)).trans
          (Category.assoc _ _ _) }
  map g :=
    { app := fun _ ↦ ↾fun h ↦ h ≫ g
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        intro h
        change (fatSimplexDiagram.map f.unop ≫ h) ≫ g =
          fatSimplexDiagram.map f.unop ≫ (h ≫ g)
        exact Category.assoc _ _ _ }
  map_id := by
    intro Y
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro f
    change f ≫ 𝟙 Y = f
    exact Category.comp_id f
  map_comp := by
    intro Y Z T f g
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro h
    change h ≫ (f ≫ g) = (h ≫ f) ≫ g
    exact (Category.assoc h f g).symm

private def labelledFatChart (n : ℕ) (t : StandardSimplex n) :
    FatRealization (Δ[n] : SSet.{u}) :=
  (underlyingDeltaComplex (Δ[n] : SSet.{u})).simplexChart n
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) t

private theorem fatSimplexMap_labelledFatChart {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (t : StandardSimplex m) :
    fatSimplexDiagram.map a (labelledFatChart m t) =
      (underlyingDeltaComplex (Δ[n] : SSet.{u})).simplexChart m
        (SSet.stdSimplex.objEquiv.symm a) t := by
  change fatRealizationMap (SSet.stdSimplex.map a) (labelledFatChart m t) = _
  rw [labelledFatChart, fatRealizationMap_chart]
  exact congrArg
    (fun x : (Δ[n] : SSet.{u}) _⦋m⦌ ↦ (underlyingDeltaComplex (Δ[n] : SSet.{u})).simplexChart m x t)
    (by rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp])

private theorem fatSimplexMap_labelledFatChart_face {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1))
    (t : StandardSimplex m) :
    fatSimplexDiagram.{u}.map (faceHom a) (labelledFatChart m t) = labelledFatChart n (t.map a) := by
  have h := P202.Topology.deltaFaceCompatibility (underlyingDeltaComplex (Δ[n] : SSet.{u}))
    a (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) t
  rw [fatSimplexMap_labelledFatChart]
  refine Eq.trans ?_ h
  apply congrArg (fun x : (Δ[n] : SSet.{u}) _⦋m⦌ ↦
    (underlyingDeltaComplex (Δ[n] : SSet.{u})).simplexChart m x t)
  change SSet.stdSimplex.objEquiv.symm (faceHom a) = (Δ[n] : SSet.{u}).map
    (faceHom a).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
  rfl

private def fatAdjunctionForward {X : SSet.{u}} {Y : TopCat.{u}}
    (f : fatRealizationFunctor.obj X ⟶ Y) : X ⟶ fatSingular.obj Y where
  app _ := ↾fun a ↦ fatRealizationFunctor.map (SSet.yonedaEquiv.symm a) ≫ f
  naturality := by
    intro m n a
    apply ConcreteCategory.hom_ext
    intro x
    change fatRealizationFunctor.map (SSet.yonedaEquiv.symm (X.map a x)) ≫ f =
      fatSimplexDiagram.map a.unop ≫ fatRealizationFunctor.map (SSet.yonedaEquiv.symm x) ≫ f
    have h : SSet.stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm x =
        SSet.yonedaEquiv.symm (X.map a x) := SSet.yonedaEquiv_symm_naturality_left a.unop x
    exact (congrArg (fun g ↦ fatRealizationFunctor.map g ≫ f) h.symm).trans
      ((congrArg (· ≫ f) (fatRealizationFunctor.map_comp _ _)).trans (Category.assoc _ _ _))

private def fatAdjunctionBackward {X : SSet.{u}} {Y : TopCat.{u}}
    (f : X ⟶ fatSingular.obj Y) : fatRealizationFunctor.obj X ⟶ Y :=
  TopCat.ofHom (deltaRealizationLift (underlyingDeltaComplex X)
    (fun n x t ↦ f.app (op ⦋n⦌) x (labelledFatChart n t))
    (by
      intro m n a x t
      change X _⦋n⦌ at x
      have h := NatTrans.naturality_apply f (faceHom a).op x
      have hc := congrArg (fun g : fatSimplexDiagram.obj ⦋m⦌ ⟶ Y ↦ g (labelledFatChart m t)) h
      exact hc.trans (congrArg (f.app _ x) (fatSimplexMap_labelledFatChart_face a t)))
    (fun n x ↦ (f.app _ x).hom.continuous.comp
      (P202.Topology.deltaChartContinuous (underlyingDeltaComplex (Δ[n] : SSet.{u})) n _)))

/-- The face-only quotient preserves colimits, via the singular functor
parametrized by fat standard simplices. -/
private def fatRealizationAdjunction : fatRealizationFunctor.{u} ⊣ fatSingular.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fatAdjunctionForward
          invFun := fatAdjunctionBackward
          left_inv := by
            intro f
            ext z
            refine Quotient.inductionOn z ?_
            rintro ⟨n, a, t⟩
            change X _⦋n⦌ at a
            change f (fatRealizationMap (SSet.yonedaEquiv.symm a) (labelledFatChart n t)) =
              f ((underlyingDeltaComplex X).simplexChart n a t)
            rw [labelledFatChart, fatRealizationMap_chart]
            exact congrArg (fun a : X _⦋n⦌ ↦ f ((underlyingDeltaComplex X).simplexChart n a t))
              (by simp)
          right_inv := by
            intro f
            ext n : 1
            apply ConcreteCategory.hom_ext
            intro a
            apply ConcreteCategory.hom_ext
            intro z
            obtain ⟨⟨n⟩⟩ := n
            refine Quotient.inductionOn z ?_
            rintro ⟨m, x, t⟩
            change (Δ[n] : SSet.{u}) _⦋m⦌ at x
            let g : ⦋m⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv x
            change f.app (op ⦋m⦌) ((SSet.yonedaEquiv.symm a).app (op ⦋m⦌) x)
              (labelledFatChart m t) =
                f.app (op ⦋n⦌) a ((underlyingDeltaComplex (Δ[n] : SSet.{u})).simplexChart m x t)
            have h := NatTrans.naturality_apply f g.op a
            have hval := congrArg (fun h : fatSimplexDiagram.obj ⦋m⦌ ⟶ Y ↦ h (labelledFatChart m t)) h
            have ht := (fatSimplexMap_labelledFatChart.{u} g t).trans
              (congrArg (fun y : (Δ[n] : SSet.{u}) _⦋m⦌ ↦
                (underlyingDeltaComplex (Δ[n] : SSet.{u})).simplexChart m y t)
                (SSet.stdSimplex.objEquiv.symm_apply_apply x))
            exact hval.trans (congrArg (f.app (op ⦋n⦌) a) ht) }
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        ext z
        refine Quotient.inductionOn z ?_
        rintro ⟨n, x, t⟩
        rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        ext n : 1
        apply ConcreteCategory.hom_ext
        intro x
        rfl }

instance : fatRealizationFunctor.{u}.IsLeftAdjoint := fatRealizationAdjunction.isLeftAdjoint

theorem fatToRealization_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x : FatRealization X) :
    fatToRealization Y (fatRealizationMap f x) = realization.map f (fatToRealization X x) := by
  refine Quotient.inductionOn x ?_
  rintro ⟨n, a, t⟩
  exact (realizationChart_naturality f a t).symm

private theorem sourceChart_of_fatRealizationMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (p : FatRealization X) {n : ℕ} {y : Y _⦋n⦌} {t : StandardSimplex n}
    (ht : t ∈ standardSimplexInterior n)
    (h : fatRealizationMap f p = (underlyingDeltaComplex Y).simplexChart n y t) :
    ∃ x : X _⦋n⦌, f.app _ x = y ∧ (underlyingDeltaComplex X).simplexChart n x t = p := by
  obtain ⟨m, x, s, hs, hp⟩ := P202.Topology.deltaInteriorCover (underlyingDeltaComplex X) p
  have he := P202.Topology.DeltaSupport.interior_quotient_unique (underlyingDeltaComplex Y)
    hs ht ((fatRealizationMap_chart f x s).symm.trans
      ((congrArg (fatRealizationMap f) hp).trans h))
  have hmn : m = n := congrArg Sigma.fst he
  subst m
  have he' := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hs' : s = t := congrArg
    (fun p : Σ _ : (underlyingDeltaComplex Y).Simplex n, StandardSimplex n ↦ p.2) he'
  exact ⟨x, congrArg Sigma.fst he', hs' ▸ hp⟩

private theorem fatRealizationMap_injective {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective (fatRealizationMap f) := by
  intro p q hpq
  obtain ⟨n, y, t, ht, rfl⟩ := P202.Topology.deltaInteriorCover (underlyingDeltaComplex X) q
  obtain ⟨x, hx, hp⟩ := sourceChart_of_fatRealizationMap f p ht
    (hpq.trans (fatRealizationMap_chart f y t))
  have he := injective_of_mono (f.app (op ⦋n⦌)) hx
  cases he
  exact hp.symm

/-- A monomorphism realizes in the face-only model as inclusion of a CW
subcomplex, with the subspace topology on its image. -/
theorem fatRealizationMap_subcomplex {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    IsClosedEmbedding (fatRealizationMap f) ∧
      ∃ C : CWStructure (FatRealization Y),
        ∃ A : @Subcomplex (FatRealization Y) _ C, A.carrier = Set.range (fatRealizationMap f) := by
  let D := underlyingDeltaComplex Y
  obtain ⟨C, indices, h⟩ := P202.Topology.deltaRealizationCW D
  let : CWStructure (FatRealization Y) := C
  let cells (n : ℕ) : Set (Cell (FatRealization Y) n) :=
    {b | indices n b ∈ Set.range (f.app (op ⦋n⦌))}
  have hcarrier : (⋃ (n : ℕ) (b : cells n), openCell (FatRealization Y) n b.val) =
      Set.range (fatRealizationMap f) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, b, hb⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨t, _, ht⟩ := (h n b.val).1 ▸ hb
      obtain ⟨x, hx⟩ := b.prop
      exact ⟨(underlyingDeltaComplex X).simplexChart n x t,
        (fatRealizationMap_chart f x t).trans
          ((congrArg (fun y ↦ D.simplexChart n y t) hx).trans ht)⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨n, x, t, ht, rfl⟩ := P202.Topology.deltaInteriorCover (underlyingDeltaComplex X) p
      let b : Cell (FatRealization Y) n := (indices n).symm (f.app (op ⦋n⦌) x)
      have hb : indices n b = f.app (op ⦋n⦌) x := (indices n).apply_symm_apply _
      have hc : b ∈ cells n := ⟨x, hb.symm⟩
      refine Set.mem_iUnion₂.mpr ⟨n, ⟨b, hc⟩, ?_⟩
      change fatRealizationMap f ((underlyingDeltaComplex X).simplexChart n x t) ∈
        openCell (FatRealization Y) n b
      exact (h n b).1.symm ▸ ⟨t, ht,
        (congrArg (fun y ↦ D.simplexChart n y t) hb).trans (fatRealizationMap_chart f x t).symm⟩
  let A : Subcomplex (FatRealization Y) :=
    { cells := cells
      contains_closures := by
        intro n b hb
        rw [hcarrier, P202.Topology.closureOpenCell n b]
        obtain ⟨x, hx⟩ := hb
        obtain ⟨e, he⟩ := (h n b).2
        rintro z ⟨s, rfl⟩
        refine ⟨(underlyingDeltaComplex X).simplexChart n x (e s), ?_⟩
        exact (fatRealizationMap_chart f x (e s)).trans
          ((congrArg (fun y ↦ D.simplexChart n y (e s)) hx).trans (congrFun he s).symm) }
  have hA : A.carrier = Set.range (fatRealizationMap f) := hcarrier
  refine ⟨?_, C, A, hA⟩
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (fatRealizationMap f).continuous
    (fatRealizationMap_injective f)
  intro S hS
  let B := (fatRealizationMap f) '' S
  have hsub : B ⊆ A.carrier := by
    rw [hA]
    exact Set.image_subset_range _ _
  have hBc : IsClosed ((Subtype.val : A.carrier → FatRealization Y) ⁻¹' B) := by
    apply (P202.Topology.subcomplexWeakTopology A B hsub).mpr
    intro n b hb
    obtain ⟨x, hx⟩ := hb
    obtain ⟨e, he⟩ := (h n b).2
    have hfactor : (characteristic (FatRealization Y) n b : Disk n → FatRealization Y) =
        fatRealizationMap f ∘ (underlyingDeltaComplex X).simplexChart n x ∘ e := by
      funext s
      exact (congrFun he s).trans
        ((congrArg (fun y ↦ D.simplexChart n y (e s)) hx.symm).trans
          (fatRealizationMap_chart f x (e s)).symm)
    rw [hfactor, Set.preimage_comp, Set.preimage_image_eq _ (fatRealizationMap_injective f)]
    exact hS.preimage ((P202.Topology.deltaChartContinuous _ n x).comp e.continuous)
  have hm : IsClosedEmbedding (Subtype.val : A.carrier → FatRealization Y) :=
    (P202.Topology.subcomplexClosed A).isClosedEmbedding_subtypeVal
  have hh := hm.isClosedMap _ hBc
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hsub] at hh
  exact hh

open CategoryTheory.Limits SSet.relativeCellComplexOfMono in
/-- Fat realization preserves the same simplicial skeletal pushouts as
ordinary realization. The attached pieces here are the fat simplices. -/
theorem fatRealizedSkeletonPushout {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ) :
    IsPushout (fatRealizationFunctor.map (t i n)) (fatRealizationFunctor.map (l i n))
      (fatRealizationFunctor.map (r i n)) (fatRealizationFunctor.map (b i n)) :=
  fatRealizationFunctor.map_isPushout (SSet.relativeCellComplexOfMono.isPushout i n)

/-- A compact subset of the fat realization lies in a simplicial skeleton.
The skeleton here is taken before fat realization, as required for comparison
with the ordinary skeletal attachments. -/
theorem compactFatRealization_in_skeleton {X : SSet.{u}} {K : Set (FatRealization X)}
    (hK : IsCompact K) :
    ∃ n, K ⊆ Set.range (fatRealizationMap (X.skeleton n).ι) := by
  classical
  let D := underlyingDeltaComplex X
  obtain ⟨C, indices, hc⟩ := P202.Topology.deltaRealizationCW D
  let : CWStructure (FatRealization X) := C
  obtain ⟨A, hA, hKA⟩ := P202.Topology.compactContainedInFiniteSubcomplex K hK
  let s := hA.toFinset
  let n := s.sup Sigma.fst + 1
  refine ⟨n, ?_⟩
  intro p hp
  obtain ⟨m, c, hc'⟩ := Set.mem_iUnion₂.mp (hKA hp)
  have hms : (⟨m, c.val⟩ : Σ k, Cell (FatRealization X) k) ∈ s :=
    hA.mem_toFinset.mpr c.prop
  have hm : m < n := Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hms)
  obtain ⟨t, _, rfl⟩ := (hc m c.val).1 ▸ hc'
  let x : (X.skeleton n : SSet.{u}) _⦋m⦌ :=
    ⟨indices m c.val, X.mem_skeleton (indices m c.val) hm⟩
  exact ⟨(underlyingDeltaComplex (X.skeleton n : SSet.{u})).simplexChart m x t, rfl⟩

/-- Each marked point of the fat realization belongs to the zero-cell
indexed by its original simplicial vertex. -/
theorem fatVertex_zeroCell {X : SSet.{u}} (a : X _⦋0⦌) :
    ∃ C : CWStructure (FatRealization X),
      ∃ b : C.Cell 0, fatVertex a ∈ @openCell (FatRealization X) _ C.toCellStructure 0 b := by
  let D := underlyingDeltaComplex X
  obtain ⟨C, indices, h⟩ := P202.Topology.deltaRealizationCW D
  let b := (indices 0).symm a
  have hb : indices 0 b = a := (indices 0).apply_symm_apply a
  refine ⟨C, b, ?_⟩
  rw [(h 0 b).1, hb]
  refine ⟨StdSimplex.single (0 : Fin 1), ?_, rfl⟩
  intro i
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  rw [hi]
  simp

private def appendLastFace {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1)) :
    Fin (m + 2) ↪o Fin (n + 2) :=
  OrderEmbedding.ofStrictMono (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ (a i).castSucc)) (by
    intro i j hij
    refine Fin.lastCases ?_ (fun j ↦ ?_) j hij
    · refine Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim) (fun i _ ↦ ?_) i
      simp
    · refine Fin.lastCases (fun h ↦ ?_) (fun i h ↦ ?_) i
      · exact ((not_lt_of_ge (Fin.le_last j.castSucc)) h).elim
      · simpa using a.strictMono (Fin.castSucc_lt_castSucc_iff.mp h))

private def appendTerminal {m n : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) :
    (Δ[n] : SSet.{u}) _⦋m + 1⦌ := by
  let f (i : Fin (m + 2)) : Fin (n + 1) := Fin.lastCases (Fin.last n) (fun j ↦ x j) i
  have hf : Monotone f := by
    intro i j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · intro _
      simpa [f] using Fin.le_last (f i)
    · refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · intro h
        exact ((Fin.castSucc_lt_last j).not_ge h).elim
      · intro h
        simpa [f] using SSet.stdSimplex.monotone_apply x (Fin.castSucc_le_castSucc_iff.mp h)
  exact SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨f, hf⟩)

private theorem appendLastFace_castSucc {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1))
    (i : Fin (m + 1)) : appendLastFace a i.castSucc = (a i).castSucc := by
  change Fin.lastCases (motive := fun _ : Fin (m + 2) ↦ Fin (n + 2))
    (Fin.last (n + 1)) (fun i ↦ (a i).castSucc) i.castSucc = _
  simp

private theorem appendLastFace_last {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1)) :
    appendLastFace a (Fin.last (m + 1)) = Fin.last (n + 1) := by
  change Fin.lastCases (motive := fun _ : Fin (m + 2) ↦ Fin (n + 2))
    (Fin.last (n + 1)) (fun i ↦ (a i).castSucc) (Fin.last (m + 1)) = _
  simp

private def coneCoordinates {m : ℕ} (t : StandardSimplex m) (s : I) :
    StandardSimplex (m + 1) :=
  convexCombPair (1 - (s : ℝ)) (s : ℝ) (sub_nonneg.mpr s.2.2) s.2.1
    (sub_add_cancel 1 _) (t.map Fin.castSucc) (StdSimplex.single (Fin.last (m + 1)))

private theorem continuous_coneCoordinates (m : ℕ) :
    Continuous (fun p : StandardSimplex m × I ↦ coneCoordinates p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply, coneCoordinates, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    (((StdSimplex.continuous_weights_apply ℝ i).comp
      (StdSimplex.continuous_map ℝ Fin.castSucc)).comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_snd).mul continuous_const)

private theorem coneCoordinates_face {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1))
    (t : StandardSimplex m) (s : I) :
    (coneCoordinates t s).map (appendLastFace a) = coneCoordinates (t.map a) s := by
  have hcasts := funext (appendLastFace_castSucc a)
  have hlast := appendLastFace_last a
  unfold coneCoordinates
  rw [(StdSimplex.isAffineMap_map ℝ (appendLastFace a : Fin (m + 2) → Fin (n + 2))).map_convexCombPair,
    StdSimplex.map_map, StdSimplex.map_map, StdSimplex.map_single, hcasts, hlast]

private theorem appendTerminal_face {m n k : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1))
    (x : (Δ[k] : SSet.{u}) _⦋n⦌) :
    (underlyingDeltaComplex (Δ[k] : SSet.{u})).face (appendLastFace a) (appendTerminal x) =
      appendTerminal ((underlyingDeltaComplex (Δ[k] : SSet.{u})).face a x) := by
  apply SSet.stdSimplex.ext
  intro i
  let ex (j : Fin (n + 2)) : Fin (k + 1) := Fin.lastCases (Fin.last k) (fun j ↦ x j) j
  let ea (j : Fin (m + 2)) : Fin (k + 1) := Fin.lastCases (Fin.last k) (fun j ↦ x (a j)) j
  change ex (appendLastFace a i) = ea i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [appendLastFace_last]
    simp [ex, ea]
  · rw [appendLastFace_castSucc]
    simp [ex, ea]

private abbrev standardDelta (n : ℕ) := underlyingDeltaComplex (Δ[n] : SSet.{u})

private def coneChart {n m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (t : StandardSimplex m) : C(I, (standardDelta.{u} n).Realization) where
  toFun s := (standardDelta n).simplexChart (m + 1) (appendTerminal x) (coneCoordinates t s)
  continuous_toFun := by
    have hp : Continuous (fun s : I ↦ (t, s)) :=
      Continuous.prodMk (continuous_const : Continuous (fun _ : I ↦ t)) continuous_id
    have hc := (continuous_coneCoordinates m).comp hp
    exact (P202.Topology.deltaChartContinuous (standardDelta n) (m + 1) (appendTerminal x)).comp hc

private def fatContraction (n : ℕ) :
    C((standardDelta.{u} n).Realization, C(I, (standardDelta.{u} n).Realization)) :=
  deltaRealizationLift (standardDelta n) (fun _ x ↦ coneChart x)
    (by
      intro m k a x t
      ext s : 1
      change (standardDelta n).simplexChart (m + 1)
        (appendTerminal ((standardDelta n).face a x)) (coneCoordinates t s) = _
      rw [← appendTerminal_face a x]
      refine (P202.Topology.deltaFaceCompatibility (standardDelta n) (appendLastFace a)
        (appendTerminal x) (coneCoordinates t s)).trans ?_
      exact congrArg ((standardDelta n).simplexChart (k + 1) (appendTerminal x))
        (coneCoordinates_face a t s))
    (by
      intro m x
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (P202.Topology.deltaChartContinuous (standardDelta n) (m + 1)
        (appendTerminal x)).comp (continuous_coneCoordinates m))

/-- The face-only realization of a standard simplex contracts to its last
vertex by appending that vertex to every ordered simplex. -/
theorem fatRealization_standardSimplex_contractible (n : ℕ) :
    ContractibleSpace (FatRealization (Δ[n] : SSet.{u})) := by
  let X : SSet.{u} := Δ[n]
  let D := standardDelta.{u} n
  let lastVertex : X _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨fatVertex lastVertex, ⟨{
    toFun := fun p ↦ fatContraction n p.2 p.1
    continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous
      (fatContraction n)).comp continuous_swap
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro p
    refine Quotient.inductionOn p ?_
    rintro ⟨m, x, t⟩
    change X _⦋m⦌ at x
    change D.simplexChart (m + 1) (appendTerminal x) (coneCoordinates t 0) =
      D.simplexChart m x t
    have hcoords : coneCoordinates t 0 = orderedAffineFace Fin.castSuccOrderEmb t := by
      simp [coneCoordinates, orderedAffineFace]
    rw [hcoords]
    refine (P202.Topology.deltaFaceCompatibility D Fin.castSuccOrderEmb (appendTerminal x) t).symm.trans ?_
    apply congrArg (fun z : D.Simplex m ↦ D.simplexChart m z t)
    apply SSet.stdSimplex.ext
    intro i
    change (appendTerminal x) i.castSucc = x i
    change Fin.lastCases (motive := fun _ : Fin (m + 2) ↦ Fin (n + 1))
      (Fin.last n) (fun i ↦ x i) i.castSucc = x i
    simp
  · intro p
    refine Quotient.inductionOn p ?_
    rintro ⟨m, x, t⟩
    change X _⦋m⦌ at x
    change D.simplexChart (m + 1) (appendTerminal x) (coneCoordinates t 1) =
      fatVertex lastVertex
    let a : Fin 1 ↪o Fin (m + 2) := OrderEmbedding.ofStrictMono
      (fun _ ↦ Fin.last (m + 1)) (fun i j h ↦ (ne_of_lt h (Subsingleton.elim i j)).elim)
    have hcoords : coneCoordinates t 1 = orderedAffineFace a (StdSimplex.single (0 : Fin 1)) := by
      have hs : ((1 : I) : ℝ) = 1 := rfl
      simp only [coneCoordinates, hs, sub_self, convexCombPair_zero, orderedAffineFace,
        StdSimplex.map_single]
      rfl
    rw [hcoords]
    refine (P202.Topology.deltaFaceCompatibility D a (appendTerminal x) _).symm.trans ?_
    apply congrArg (fun z : D.Simplex 0 ↦ D.simplexChart 0 z (StdSimplex.single (0 : Fin 1)))
    apply SSet.stdSimplex.ext
    intro i
    change Fin.lastCases (motive := fun _ : Fin (m + 2) ↦ Fin (n + 1))
      (Fin.last n) (fun i ↦ x i) (Fin.last (m + 1)) = Fin.last n
    simp

section Nonsingular

open private InteriorRepresentative InteriorRepresentative.mk interiorRealizationEquiv
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {X : SSet.{u}} [X.Nonsingular]

private theorem nonDegenerate_face {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1))
    (x : X.nonDegenerate n) : X.map (faceHom a).op x.val ∈ X.nonDegenerate m := by
  have : Mono (faceHom a) := SimplexCategory.mono_iff_injective.mpr a.injective
  let f := SSet.yonedaEquiv.symm x.val
  have : Mono f := SSet.Nonsingular.mono' x.val x.prop
  let y : (Δ[n] : SSet.{u}) _⦋m⦌ := SSet.stdSimplex.objEquiv.symm (faceHom a)
  have hy : y ∈ (Δ[n] : SSet.{u}).nonDegenerate m :=
    (SSet.stdSimplex.mem_nonDegenerate_iff_mono y).mpr
      (by simpa only [y, Equiv.apply_symm_apply] using ‹Mono (faceHom a)›)
  exact (SSet.nonDegenerate_iff_of_mono f y).mpr hy

/-- In a nonsingular simplicial set the ordered faces of nondegenerate
simplices are nondegenerate. This delta complex uses exactly those cells. -/
private def nonDegenerateDeltaComplex (X : SSet.{u}) [X.Nonsingular] : DeltaComplex.{u} where
  Simplex n := X.nonDegenerate n
  face a x := ⟨X.map (faceHom a).op x.val, nonDegenerate_face a x⟩
  face_id n x := Subtype.ext ((underlyingDeltaComplex X).face_id n x.val)
  face_comp a b x := Subtype.ext ((underlyingDeltaComplex X).face_comp a b x.val)

/-- Comparison of the face-only realization on nondegenerate cells with the
ordinary realization of a nonsingular simplicial set. -/
private def nonDegenerateRealization (X : SSet.{u}) [X.Nonsingular] :
    C((nonDegenerateDeltaComplex X).Realization, realization.obj X) :=
  deltaRealizationLift (nonDegenerateDeltaComplex X)
    (fun _ (a : X.nonDegenerate _) t ↦ realizationChart a.val t)
    (fun a x t ↦ realizationChart_map (faceHom a) x.val t)
    (fun _ x ↦ (realizationChart x.val).continuous)

private theorem nonDegenerateRealization_injective (X : SSet.{u}) [X.Nonsingular] :
    Function.Injective (nonDegenerateRealization X) := by
  intro p q h
  let D := nonDegenerateDeltaComplex X
  obtain ⟨n, x, t, ht, rfl⟩ := P202.Topology.deltaInteriorCover D p
  obtain ⟨m, y, s, hs, rfl⟩ := P202.Topology.deltaInteriorCover D q
  have he : interiorRealizationEquiv X (InteriorRepresentative.mk n x t ht) =
      interiorRealizationEquiv X (InteriorRepresentative.mk m y s hs) := h
  let g (z : InteriorRepresentative X) : D.Realization := by
    rcases z with ⟨k, c, v, _⟩
    exact D.simplexChart k c v
  exact congrArg g ((interiorRealizationEquiv X).injective he)

private theorem nonDegenerateRealization_surjective (X : SSet.{u}) [X.Nonsingular] :
    Function.Surjective (nonDegenerateRealization X) := by
  intro z
  obtain ⟨⟨n, x, t, ht⟩, rfl⟩ := (interiorRealizationEquiv X).surjective z
  exact ⟨(nonDegenerateDeltaComplex X).simplexChart n x t, rfl⟩

private def nonDegenerateHomeomorph (X : SSet.{u}) [X.Nonsingular] :
    (nonDegenerateDeltaComplex X).Realization ≃ₜ realization.obj X := by
  let D := nonDegenerateDeltaComplex X
  let e := Equiv.ofBijective (nonDegenerateRealization X)
    ⟨nonDegenerateRealization_injective X, nonDegenerateRealization_surjective X⟩
  refine ⟨e, (nonDegenerateRealization X).continuous, ?_⟩
  rw [realizationChart_continuous_iff]
  rintro ⟨n⟩ x
  change X _⦋n⦌ at x
  obtain ⟨m, a, _, y, rfl⟩ := X.exists_nonDegenerate x
  have he : e.symm ∘ realizationChart (X.map a.op y.val) =
      D.simplexChart m y ∘ StdSimplex.map a := by
    funext t
    apply e.injective
    exact (e.apply_symm_apply _).trans (realizationChart_map a y.val t)
  change Continuous (e.symm ∘ realizationChart (X.map a.op y.val))
  rw [he]
  exact (P202.Topology.deltaChartContinuous D m y).comp (StdSimplex.continuous_map ℝ _)

open DeltaComplex.FaceCategory

private abbrev NonDegenerateFaceCategory (X : SSet.{u}) [X.Nonsingular] :=
  DeltaComplex.FaceCategory (nonDegenerateDeltaComplex X)

private def nonDegenerateFaceObject (x : X.N) : NonDegenerateFaceCategory X :=
  ⟨x.dim, ⟨x.simplex, x.nonDegenerate⟩⟩

private def nonDegeneratePosetObject (x : NonDegenerateFaceCategory X) : X.N :=
  SSet.N.mk x.label.val x.label.prop

private instance (b c : NonDegenerateFaceCategory X) : Subsingleton (b ⟶ c) := by
  constructor
  intro f g
  apply (forgetToSimplex (nonDegenerateDeltaComplex X)).map_injective
  change faceHom (embedding f) = faceHom (embedding g)
  apply SSet.Nonsingular.injective_map c.label.val c.label.prop
  exact (congrArg Subtype.val (label_face f)).trans (congrArg Subtype.val (label_face g)).symm

private def nonDegenerateFaceFunctor (X : SSet.{u}) [X.Nonsingular] :
    X.N ⥤ NonDegenerateFaceCategory X where
  obj := nonDegenerateFaceObject
  map f := by
    let a := SSet.N.monoOfLE (leOfHom f)
    have ha : Mono a := by
      change Mono (SSet.N.monoOfLE (leOfHom f))
      infer_instance
    have hi := SimplexCategory.mono_iff_injective.mp ha
    let b := OrderEmbedding.ofStrictMono a.toOrderHom (a.toOrderHom.monotone.strictMono_of_injective hi)
    have hb : faceHom b = a := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    refine ⟨b, Subtype.ext ?_⟩
    change X.map (faceHom b).op _ = _
    exact hb.symm ▸ SSet.N.map_monoOfLE (leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def nonDegeneratePosetFunctor (X : SSet.{u}) [X.Nonsingular] :
    NonDegenerateFaceCategory X ⥤ X.N where
  obj := nonDegeneratePosetObject
  map f := homOfLE (SSet.N.le_iff_exists_mono.mpr ⟨faceHom (embedding f),
    SimplexCategory.mono_iff_injective.mpr (embedding f).injective, congrArg Subtype.val (label_face f)⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def nonDegenerateNerveIso (X : SSet.{u}) [X.Nonsingular] :
    (nerve X.N : SSet.{u}) ≅ (nerve (NonDegenerateFaceCategory X) : SSet.{u}) where
  hom := nerveMapToSmallHoms (nonDegenerateFaceFunctor X)
  inv :=
    { app _ := ↾fun x ↦ x ⋙ nonDegeneratePosetFunctor X
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n x i
    rfl
  inv_hom_id := by
    let : Quiver.IsThin (NonDegenerateFaceCategory X) := fun _ _ ↦ inferInstance
    ext n x i
    rfl

/-- In the nonsingular case, the weak order complex of the nondegenerate
faces is homeomorphic to the actual realization. -/
private def nonsingularOrderComplexHomeomorph (X : SSet.{u}) [X.Nonsingular] :
    (orderComplex X.N).Realization ≃ₜ realization.obj X :=
  ((OrderComplex.nerveHomeomorph X.N).symm.trans
    (TopCat.homeoOfIso (realization.mapIso (nonDegenerateNerveIso X)))).trans
    ((barycentricHomeomorph _).trans (nonDegenerateHomeomorph X))

private def nonDegenerateVertex (a : X _⦋0⦌) : X.N := SSet.N.mk a (by simp)

private theorem nonsingularOrderComplexHomeomorph_vertex (a : X _⦋0⦌) :
    nonsingularOrderComplexHomeomorph X (OrderComplex.vertexPoint (nonDegenerateVertex a)) =
      vertex a := by
  let b := nonDegenerateVertex a
  let b₀ : (nerve X.N) _⦋0⦌ := nerveEquiv.symm b
  let c : (nonDegenerateDeltaComplex X).Simplex 0 := ⟨a, by simp⟩
  let c₀ : (nerve (NonDegenerateFaceCategory X)) _⦋0⦌ := nerveEquiv.symm ⟨0, c⟩
  have he : (OrderComplex.nerveHomeomorph X.N).symm (OrderComplex.vertexPoint b) = vertex b₀ :=
    (OrderComplex.nerveHomeomorph X.N).symm_apply_eq.mpr (OrderComplex.nerveHomeomorph_vertex b).symm
  have hv : (nonDegenerateNerveIso X).hom.app (op ⦋0⦌) b₀ = c₀ := ComposableArrows.ext₀ rfl
  have hh : realization.map (nonDegenerateNerveIso X).hom (vertex b₀) = vertex c₀ :=
    (vertexNaturality (nonDegenerateNerveIso X).hom b₀).trans (congrArg vertex hv)
  change nonDegenerateHomeomorph X (barycentricHomeomorph _
    (realization.map (nonDegenerateNerveIso X).hom
      ((OrderComplex.nerveHomeomorph X.N).symm (OrderComplex.vertexPoint b)))) = vertex a
  rw [he, hh]
  have hc : barycentricHomeomorph (nonDegenerateDeltaComplex X) (vertex c₀) =
      (nonDegenerateDeltaComplex X).simplexChart 0 c (StdSimplex.single 0) :=
    barycentricHomeomorph_vertex _ c
  rw [hc]
  exact realizationChart_zero a _

/-- The required pointed model for every nonsingular simplicial set. -/
theorem pointedSimplicialModel_nonsingular (a : X _⦋0⦌) :
    Nonempty (BasedHomotopyEquiv (vertex a) (OrderComplex.vertexPoint (nonDegenerateVertex a))) :=
  ⟨basedHomotopyEquivOfHomeomorph (nonsingularOrderComplexHomeomorph X).symm
    ((nonsingularOrderComplexHomeomorph X).symm_apply_eq.mpr
      (nonsingularOrderComplexHomeomorph_vertex a).symm)⟩

end Nonsingular

/-- Two barycentric subdivisions give a pointed abstract simplicial
triangulation for the face-only realization of every simplicial set. -/
theorem fatRealizationPointedSimplicialModel (X : SSet.{u}) (a : X _⦋0⦌) :
    ∃ (V : Type u) (K : AbstractSimplicialComplex V) (b : V)
      (hb : ({b} : Finset V) ∈ K.simplices),
      let p : K.Realization := ⟨StdSimplex.single b, by
        simpa [StdSimplex.single] using hb⟩
      ∃ e : K.Realization ≃ₜ FatRealization X, e p = fatVertex a := by
  let D := underlyingDeltaComplex X
  let Y : SSet.{u} := nerve (DeltaComplex.FaceCategory D)
  let a' : Y _⦋0⦌ := nerveEquiv.symm ⟨0, a⟩
  let b := nonDegenerateVertex a'
  let e := (nonsingularOrderComplexHomeomorph Y).trans
    (DeltaComplex.FaceCategory.barycentricHomeomorph D)
  refine ⟨Y.N, orderComplex Y.N, b, singleton_mem_orderComplex b, e, ?_⟩
  change DeltaComplex.FaceCategory.barycentricHomeomorph D
    (nonsingularOrderComplexHomeomorph Y (OrderComplex.vertexPoint b)) = fatVertex a
  rw [nonsingularOrderComplexHomeomorph_vertex a']
  exact DeltaComplex.FaceCategory.barycentricHomeomorph_vertex D a

private def basedHomotopyEquivTransHomeomorph {A : Type u} {B : Type v} {C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {a : A} {b : B} {c : C} (e : BasedHomotopyEquiv a b) (h : B ≃ₜ C) (hh : h b = c) :
    BasedHomotopyEquiv a c := by
  let F : BasedMap b c := ⟨⟨h, h.continuous⟩, hh⟩
  let G : BasedMap c b := ⟨⟨h.symm, h.symm.continuous⟩, (h.symm_apply_eq.mpr hh.symm)⟩
  refine ⟨F.comp e.forward, e.backward.comp G, ?_, ?_⟩
  · apply e.left.cast _ rfl
    ext x
    change e.backward.map (e.forward.map x) =
      e.backward.map (h.symm (h (e.forward.map x)))
    rw [h.symm_apply_apply]
  · let H : (((e.forward.comp e.backward).map).comp G.map).HomotopyRel
        ((ContinuousMap.id B).comp G.map) {c} :=
      { toHomotopy := e.right.toHomotopy.compContinuousMap G.map
        prop' := fun t z hz ↦ e.right.prop' t (G.map z) (by
          rw [Set.mem_singleton_iff.mp hz, G.point]
          exact Set.mem_singleton _) }
    exact (H.compContinuousMap F.map).cast (by ext x; rfl) (by
      ext x
      exact h.apply_symm_apply x)

/-- The remaining comparison is the pointed homotopy type of the
projection from face-only to ordinary realization. -/
theorem pointedSimplicialModel_of_fatToRealization
    (h : ∀ (X : SSet.{u}) (a : X _⦋0⦌), Nonempty (BasedHomotopyEquiv (fatVertex a) (vertex a))) :
    TopologyPointedSimplicialModelSpec.pointedSimplicialModel.{u} := by
  intro X a
  obtain ⟨V, K, b, hb, e, he⟩ := fatRealizationPointedSimplicialModel X a
  obtain ⟨f⟩ := h X a
  exact ⟨V, K, b, hb, ⟨basedHomotopyEquivTransHomeomorph
    ⟨f.backward, f.forward, f.right, f.left⟩ e.symm (e.symm_apply_eq.mpr he.symm)⟩⟩

section PathComponents

open private realizationLift realizationLift_chart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def simplexVertex {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n))
    (i : Fin (n.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n i).op x

private theorem simplexVertex_map {X : SSet.{u}} {m n : SimplexCategory} (a : m ⟶ n)
    (x : X.obj (op n)) (i : Fin (m.len + 1)) :
    simplexVertex (X.map a.op x) i = simplexVertex x (a i) := by
  unfold simplexVertex
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  rfl

private theorem fatVertex_eq_chart {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
    fatVertex (simplexVertex x i) = (underlyingDeltaComplex X).simplexChart n x (.single i) := by
  let a : Fin 1 ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono (fun _ ↦ i)
    (fun i j h ↦ (ne_of_lt h (Subsingleton.elim i j)).elim)
  have h : faceHom a = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
    ext j
    rfl
  have he := P202.Topology.deltaFaceCompatibility (underlyingDeltaComplex X) a x
    (StdSimplex.single (0 : Fin 1))
  change (underlyingDeltaComplex X).simplexChart 0 (X.map (faceHom a).op x) _ = _ at he
  rw [h] at he
  exact he.trans (congrArg ((underlyingDeltaComplex X).simplexChart n x)
    (StdSimplex.map_single _ (a : Fin 1 → Fin (n + 1))))

private theorem fatChart_joined_vertex {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌)
    (t : StandardSimplex n) (i : Fin (n + 1)) :
    Joined ((underlyingDeltaComplex X).simplexChart n x t) (fatVertex (simplexVertex x i)) := by
  rw [fatVertex_eq_chart]
  exact (PathConnectedSpace.joined t (StdSimplex.single i)).map
    (P202.Topology.deltaChartContinuous (underlyingDeltaComplex X) n x)

private def DiscreteFatComponents (X : SSet.{u}) := PiZero (FatRealization X)

private instance (X : SSet.{u}) : TopologicalSpace (DiscreteFatComponents X) := ⊥

private instance (X : SSet.{u}) : DiscreteTopology (DiscreteFatComponents X) := ⟨rfl⟩

private def fatComponent {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n)) :
    DiscreteFatComponents X :=
  ZerothHomotopy.mk (fatVertex (simplexVertex x 0))

private theorem fatComponent_map {X : SSet.{u}} {m n : SimplexCategory} (a : m ⟶ n)
    (x : X.obj (op n)) : fatComponent (X.map a.op x) = fatComponent x := by
  unfold fatComponent
  rw [simplexVertex_map]
  cases n with
  | mk n =>
    exact Quotient.sound
      ((fatChart_joined_vertex x (StdSimplex.single (0 : Fin (n + 1))) (a 0)).symm.trans
        (fatChart_joined_vertex x (StdSimplex.single 0) 0))

private def fatComponentOfRealization (X : SSet.{u}) :
    C(realization.obj X, DiscreteFatComponents X) where
  toFun := realizationLift X (fun x _ ↦ fatComponent x) (fun a x _ ↦ fatComponent_map a x)
  continuous_toFun := by
    rw [realizationChart_continuous_iff]
    intro n a
    have h : (realizationLift X (fun x _ ↦ fatComponent x) (fun a x _ ↦ fatComponent_map a x)) ∘
        realizationChart a = fun _ ↦ fatComponent a :=
      funext fun t ↦ realizationLift_chart _ (fun a x _ ↦ fatComponent_map a x) a t
    rw [h]
    exact continuous_const

private theorem fatComponentOfRealization_compare {X : SSet.{u}} (p : FatRealization X) :
    fatComponentOfRealization X (fatToRealization X p) = ZerothHomotopy.mk p := by
  refine Quotient.inductionOn p ?_
  rintro ⟨n, x, t⟩
  change fatComponentOfRealization X (realizationChart x t) = _
  have h : fatComponentOfRealization X (realizationChart x t) = fatComponent x :=
    realizationLift_chart (fun x _ ↦ fatComponent x) (fun a x _ ↦ fatComponent_map a x) x t
  exact h.trans (Quotient.sound (fatChart_joined_vertex x t 0).symm)

/-- The face-only and ordinary realizations have the same path components
under the comparison map. -/
theorem fatToRealization_piZero (X : SSet.{u}) :
    Function.Bijective (piZeroMap (fatToRealization X)) := by
  constructor
  · intro p q
    induction p using ZerothHomotopy.rec with
    | mk p =>
      induction q using ZerothHomotopy.rec with
      | mk q =>
        intro h
        have h' : Joined (fatToRealization X p) (fatToRealization X q) := Quotient.exact h
        obtain ⟨l⟩ := h'.map (fatComponentOfRealization X).continuous
        have he := (isPreconnected_range l.continuous).subsingleton
          (show fatComponentOfRealization X (fatToRealization X p) ∈ Set.range l from ⟨0, l.source⟩)
          (show fatComponentOfRealization X (fatToRealization X q) ∈ Set.range l from ⟨1, l.target⟩)
        exact (fatComponentOfRealization_compare p).symm.trans
          (he.trans (fatComponentOfRealization_compare q))
  · intro q
    induction q using ZerothHomotopy.rec with
    | mk q =>
      obtain ⟨p, rfl⟩ := (fatToRealization_isQuotientMap X).surjective q
      exact ⟨ZerothHomotopy.mk p, rfl⟩

end PathComponents

end FatRealization

section RealizationComparison

open CategoryTheory.Limits
open P202Specs.Topology (HasHomotopyInverse)
open P202.Topology (homotopyInverse_comp homeomorph_hasHomotopyInverse)
open P202Specs.Topology.HomotopyExtension (subcomplexInclusion)
open RealizationPushoutSpec (ClosedCofibration)

private def fatToRealizationNatTrans : fatRealizationFunctor.{u} ⟶ realization.{u} where
  app X := TopCat.ofHom (fatToRealization X)
  naturality := by
    intro X Y f
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fatToRealization_naturality f)

private theorem hasHomotopyInverse_of_contractible
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] [ContractibleSpace B] (f : C(A, B)) : HasHomotopyInverse f := by
  obtain ⟨a, ha⟩ := id_nullhomotopic A
  obtain ⟨b, hb⟩ := id_nullhomotopic B
  refine ⟨ContinuousMap.const B a, ?_, ?_⟩
  · exact ha.symm
  · have h : (ContinuousMap.const B (f a)).Homotopic (ContinuousMap.const B b) :=
      hb.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const B (f a)))
    exact h.trans hb.symm

open private realizationDiskHomeomorph from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization in
private theorem fatToRealization_standardSimplex_inverse (n : ℕ) :
    HasHomotopyInverse (fatToRealization (Δ[n] : SSet.{u})) := by
  let : ContractibleSpace (FatRealization (Δ[n] : SSet.{u})) :=
    fatRealization_standardSimplex_contractible n
  let : ContractibleSpace (P202.Cellular.Disk n) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let : ContractibleSpace (realization.obj (Δ[n] : SSet.{u})) :=
    ((SimplexCategory.toTopHomeo ⦋n⦌).trans (realizationDiskHomeomorph n).symm).contractibleSpace
  exact hasHomotopyInverse_of_contractible _

private theorem closedCofibration_of_subcomplex {A B : TopCat.{u}} (i : A ⟶ B)
    (hi : IsClosedEmbedding i) [CWStructure B] (S : Subcomplex B)
    (hS : S.carrier = Set.range i) : ClosedCofibration i := by
  refine ⟨hi, ?_⟩
  intro Z f g H
  let e : A ≃ₜ S := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS.symm)
  have he (a : A) : (e a : B) = i a := rfl
  have he' : i.hom.comp (e.symm : C(S, A)) = subcomplexInclusion S := by
    ext s
    exact (he (e.symm s)).symm.trans (congrArg Subtype.val (e.apply_symm_apply s))
  let H' := (H.compContinuousMap (e.symm : C(S, A))).cast
    (by rw [ContinuousMap.comp_assoc, he']) rfl
  obtain ⟨F, G, hG⟩ := P202.Topology.cwHomotopyExtension B Z S f _ H'
  refine ⟨F, G, fun t a ↦ ?_⟩
  rw [← he a, hG]
  change H (t, e.symm (e a)) = H (t, a)
  rw [e.symm_apply_apply]

private theorem thinRealizationMap_closedEmbedding {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    IsClosedEmbedding (realization.map f) := by
  let A := SSet.Subcomplex.range f
  let e := TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange f)))
  have he : IsClosedEmbedding e := e.isClosedEmbedding
  rw [← SSet.Subcomplex.toRange_ι f, Functor.map_comp]
  exact (realizationSubcomplexClosedEmbedding A).comp he

private theorem thinRealizationMap_closedCofibration {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    ClosedCofibration (realization.map f) := by
  let : CWStructure (realization.obj Y) := realizationCWStructure Y
  let A := SSet.Subcomplex.range f
  refine closedCofibration_of_subcomplex (realization.map f)
    (thinRealizationMap_closedEmbedding f) (realizationCWSubcomplex A) ?_
  rw [realizationCWSubcomplex_carrier]
  let e := TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange f)))
  have he : Function.Surjective (realization.map (SSet.Subcomplex.toRange f)) := e.surjective
  rw [← SSet.Subcomplex.toRange_ι f, Functor.map_comp]
  exact (he.range_comp (realization.map A.ι)).symm

private theorem fatRealizationMap_closedCofibration {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    ClosedCofibration (fatRealizationFunctor.map f) := by
  obtain ⟨hf, C, A, hA⟩ := fatRealizationMap_subcomplex f
  let : CWStructure (fatRealizationFunctor.obj Y) := C
  exact closedCofibration_of_subcomplex (fatRealizationFunctor.map f) hf A hA

private def coproductHomeomorph (F : SSet.{u} ⥤ TopCat.{u}) {J : Type u}
    (X : J → SSet.{u}) [PreservesColimit (Discrete.functor X) F] :
    F.obj (∐ X) ≃ₜ (Σ j, F.obj (X j)) :=
  TopCat.homeoOfIso ((isColimitOfHasCoproductOfPreservesColimit F X).coconePointUniqueUpToIso
    (TopCat.sigmaCofanIsColimit (fun j ↦ F.obj (X j))))

private theorem coproductHomeomorph_apply_ι (F : SSet.{u} ⥤ TopCat.{u}) {J : Type u}
    (X : J → SSet.{u}) [PreservesColimit (Discrete.functor X) F]
    (j : J) (x : F.obj (X j)) :
    coproductHomeomorph F X (F.map (Sigma.ι X j) x) = ⟨j, x⟩ := by
  have h := (isColimitOfHasCoproductOfPreservesColimit F X).comp_coconePointUniqueUpToIso_hom
    (TopCat.sigmaCofanIsColimit (fun j ↦ F.obj (X j))) ⟨j⟩
  exact congrArg (fun k : F.obj (X j) ⟶ TopCat.of (Σ i, F.obj (X i)) ↦ k x) h

private def sigmaContinuousMap {J : Type*} {A B : J → Type*}
    [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)]
    (f : ∀ j, C(A j, B j)) : C((Σ j, A j), (Σ j, B j)) where
  toFun p := ⟨p.1, f p.1 p.2⟩
  continuous_toFun := continuous_sigma (fun j ↦ continuous_sigmaMk.comp (f j).continuous)

private def sigmaHomotopy {J : Type*} {A B : J → Type*}
    [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)]
    {f g : ∀ j, C(A j, B j)} (H : ∀ j, (f j).Homotopy (g j)) :
    (sigmaContinuousMap f).Homotopy (sigmaContinuousMap g) where
  toFun p := ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
  continuous_toFun := by
    let h : (Σ j, A j × I) → (Σ j, B j) := fun p ↦ ⟨p.1, H p.1 p.2.swap⟩
    have hh : Continuous h :=
      continuous_sigma (fun j ↦ continuous_sigmaMk.comp ((H j).continuous.comp continuous_swap))
    exact hh.comp ((Homeomorph.sigmaProdDistrib (X := A) (Y := I)).continuous.comp continuous_swap)
  map_zero_left p := congrArg (Sigma.mk p.1) ((H p.1).apply_zero p.2)
  map_one_left p := congrArg (Sigma.mk p.1) ((H p.1).apply_one p.2)

private theorem fatToRealization_coproduct_inverse {J : Type u} (X : J → SSet.{u})
    (h : ∀ j, HasHomotopyInverse (fatToRealization (X j))) :
    HasHomotopyInverse (fatToRealization (∐ X)) := by
  choose g hg₁ hg₂ using h
  let f := sigmaContinuousMap (fun j ↦ fatToRealization (X j))
  let s := sigmaContinuousMap g
  have hs : HasHomotopyInverse f :=
    ⟨s, ⟨sigmaHomotopy (fun j ↦ (hg₁ j).some)⟩, ⟨sigmaHomotopy (fun j ↦ (hg₂ j).some)⟩⟩
  let e : FatRealization (∐ X) ≃ₜ (Σ j, FatRealization (X j)) :=
    coproductHomeomorph fatRealizationFunctor X
  let e' := coproductHomeomorph realization X
  let c : C(FatRealization (∐ X), (Σ j, FatRealization (X j))) := e
  have hmap : (e' : C(realization.obj (∐ X), _)).comp (fatToRealization (∐ X)) =
      f.comp c := by
    have h' (p : Σ j, FatRealization (X j)) :
        e' (fatToRealization (∐ X) (e.symm p)) = f p := by
      rcases p with ⟨j, x⟩
      have he : e.symm ⟨j, x⟩ = fatRealizationMap (Sigma.ι X j) x :=
        e.symm_apply_eq.mpr (coproductHomeomorph_apply_ι fatRealizationFunctor X j x).symm
      calc
        e' (fatToRealization (∐ X) (e.symm ⟨j, x⟩)) =
            e' (fatToRealization (∐ X) (fatRealizationMap (Sigma.ι X j) x)) :=
          congrArg (fun z ↦ e' (fatToRealization (∐ X) z)) he
        _ = e' (realization.map (Sigma.ι X j) (fatToRealization (X j) x)) :=
          congrArg e' (fatToRealization_naturality (Sigma.ι X j) x)
        _ = _ := coproductHomeomorph_apply_ι realization X j _
    apply ContinuousMap.ext
    intro p
    change e' (fatToRealization (∐ X) p) = f (e p)
    calc
      e' (fatToRealization (∐ X) p) = e' (fatToRealization (∐ X) (e.symm (e p))) :=
        congrArg (fun z ↦ e' (fatToRealization (∐ X) z)) (e.symm_apply_apply p).symm
      _ = f (e p) := h' (e p)
  have heq : fatToRealization (∐ X) =
      (e'.symm : C(_, realization.obj (∐ X))).comp (f.comp c) := by
    apply ContinuousMap.ext
    intro p
    change fatToRealization (∐ X) p = e'.symm (f (e p))
    apply e'.injective
    exact (ContinuousMap.congr_fun hmap p).trans (e'.apply_symm_apply (f (e p))).symm
  rw [heq]
  exact homotopyInverse_comp _ _
    (homotopyInverse_comp _ _ (homeomorph_hasHomotopyInverse e) hs)
    (homeomorph_hasHomotopyInverse e'.symm)

private theorem fatToRealization_inverse_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (h : HasHomotopyInverse (fatToRealization X)) :
    HasHomotopyInverse (fatToRealization Y) := by
  let ef : FatRealization X ≃ₜ FatRealization Y :=
    TopCat.homeoOfIso (fatRealizationFunctor.mapIso e)
  let et := TopCat.homeoOfIso (realization.mapIso e)
  let c : C(FatRealization Y, FatRealization X) := ef.symm
  have he : fatToRealization Y =
      (et : C(realization.obj X, realization.obj Y)).comp
        ((fatToRealization X).comp c) := by
    apply ContinuousMap.ext
    intro y
    change fatToRealization Y y = et (fatToRealization X (ef.symm y))
    calc
      fatToRealization Y y = fatToRealization Y (ef (ef.symm y)) :=
        congrArg (fatToRealization Y) (ef.apply_symm_apply y).symm
      _ = _ := fatToRealization_naturality e.hom (ef.symm y)
  rw [he]
  exact homotopyInverse_comp _ _
    (homotopyInverse_comp _ _ (homeomorph_hasHomotopyInverse ef.symm) h)
    (homeomorph_hasHomotopyInverse et)

private theorem hasDimensionLT_skeleton (X : SSet.{u}) (n : ℕ) :
    SSet.HasDimensionLT (X.skeleton n : SSet.{u}) n := by
  constructor
  intro m hm
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate, (X.skeleton n).mem_nonDegenerate_iff] at hx
  exact (not_lt_of_ge hm) ((X.mem_skeleton_obj_iff_of_nonDegenerate ⟨x.1, hx⟩ n).mp x.2)

private theorem skeleton_eq_top_of_hasDimensionLT (X : SSet.{u}) (n : ℕ)
    [X.HasDimensionLT n] : X.skeleton n = ⊤ := by
  rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ n]
  exact fun m hm x _ ↦ X.mem_skeleton x hm

open SSet.relativeCellComplexOfMono in
private theorem fatToRealization_hasHomotopyInverse_of_hasDimensionLT (n : ℕ)
    (X : SSet.{u}) [X.HasDimensionLT n] : HasHomotopyInverse (fatToRealization X) := by
  induction n generalizing X with
  | zero =>
    let : IsEmpty (realization.obj X) := ⟨fun x ↦ by
      obtain ⟨⟨m⟩, a, _, _⟩ := exists_simplexMap_eq X x
      obtain ⟨_, _, _, b, _⟩ := X.exists_nonDegenerate a
      exact Nat.not_lt_zero _ (X.dim_lt_of_nonDegenerate b 0)⟩
    let g : C(realization.obj X, FatRealization X) := ⟨isEmptyElim, continuous_of_discreteTopology⟩
    refine ⟨g, ?_, ?_⟩
    · have h : g.comp (fatToRealization X) = ContinuousMap.id (FatRealization X) :=
        ContinuousMap.ext (fun x ↦ isEmptyElim (fatToRealization X x))
      rw [h]
    · have h : (fatToRealization X).comp g = ContinuousMap.id (realization.obj X) :=
        ContinuousMap.ext (fun x ↦ isEmptyElim x)
      rw [h]
  | succ n ih =>
    let i : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X := (⊥ : X.Subcomplex).ι
    have hsk (m : ℕ) : SSet.skeletonOfMono i m = X.skeleton m := by
      simp [i, SSet.skeletonOfMono]
    let : SSet.HasDimensionLT (SSet.skeletonOfMono i n : SSet.{u}) n := by
      rw [hsk]
      exact hasDimensionLT_skeleton X n
    have hA : HasHomotopyInverse (fatToRealization (sigmaBoundary i n)) :=
      fatToRealization_coproduct_inverse _ (fun _ ↦ ih (∂Δ[n] : SSet.{u}))
    have hB : HasHomotopyInverse (fatToRealization (sigmaStdSimplex i n)) :=
      fatToRealization_coproduct_inverse _ (fun _ ↦ fatToRealization_standardSimplex_inverse n)
    have hP : HasHomotopyInverse (fatToRealization (SSet.skeletonOfMono i (n + 1))) := by
      let τ := fatToRealizationNatTrans
      exact realizationPushoutComparison_of_isPushout
        (fatRealizedSkeletonPushout i n) (realizedSkeletonPushout i n)
        (τ.naturality (t i n)) (τ.naturality (l i n))
        (τ.naturality (r i n)) (τ.naturality (b i n))
        (fatRealizationMap_closedCofibration (l i n)) (thinRealizationMap_closedCofibration (l i n))
        hA hB (ih (SSet.skeletonOfMono i n : SSet.{u}))
    let e := SSet.Subcomplex.eqToIso ((hsk (n + 1)).trans (skeleton_eq_top_of_hasDimensionLT X (n + 1)))
    exact fatToRealization_inverse_of_iso (e ≪≫ SSet.Subcomplex.topIso X) hP

open P202Specs.Topology (IsWeakHomotopyEquivalence PointedMap componentMap higherInduced)
open P202.Topology (componentMap_comp higherInduced_comp homeomorph_weakHomotopyEquivalence
  weakHomotopyEquivalence_of_homotopic)

private theorem isWeakEquivalence_of_hasHomotopyInverse
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} (hf : HasHomotopyInverse f) : IsWeakEquivalence f := by
  obtain ⟨g, hg₁, hg₂⟩ := hf
  have h₁ : IsWeakHomotopyEquivalence (g.comp f) :=
    weakHomotopyEquivalence_of_homotopic hg₁.symm (homeomorph_weakHomotopyEquivalence (.refl A))
  have h₂ : IsWeakHomotopyEquivalence (f.comp g) :=
    weakHomotopyEquivalence_of_homotopic hg₂.symm (homeomorph_weakHomotopyEquivalence (.refl B))
  apply (whiteheadCompatibility f).mpr
  constructor
  · have hgf : Function.Bijective (componentMap g ∘ componentMap f) := by
      simpa only [componentMap_comp] using h₁.1
    have hfg : Function.Injective (componentMap f ∘ componentMap g) := by
      simpa only [componentMap_comp] using h₂.1.injective
    exact hgf.of_comp_left hfg.of_comp
  · intro n x
    let f₀ : PointedMap A B x (f x) := ⟨f, rfl⟩
    let g₀ : PointedMap B A (f x) (g (f x)) := ⟨g, rfl⟩
    let f₁ : PointedMap A B (g (f x)) (f (g (f x))) := ⟨f, rfl⟩
    have hgf : Function.Bijective (higherInduced n (g₀.comp f₀)) := h₁.2 n x
    have hfg : Function.Injective (higherInduced n (f₁.comp g₀)) :=
      (h₂.2 n (f x)).injective
    rw [higherInduced_comp, MonoidHom.coe_comp] at hgf hfg
    exact hgf.of_comp_left hfg.of_comp

private theorem realizationSkeletonRanges_monotone (F : SSet.{u} ⥤ TopCat.{u}) (X : SSet.{u}) :
    Monotone (fun n ↦ Set.range (F.map (X.skeleton n).ι)) := by
  intro m n h z
  rintro ⟨x, rfl⟩
  let j := SSet.Subcomplex.homOfLE (X.skeleton.monotone h)
  have hj : j ≫ (X.skeleton n).ι = (X.skeleton m).ι := SSet.Subcomplex.homOfLE_ι _
  have hmap := congrArg (fun k : (X.skeleton m : SSet.{u}) ⟶ X ↦ F.map k) hj
  rw [Functor.map_comp] at hmap
  exact ⟨F.map j x, congrArg (fun k : F.obj (X.skeleton m) ⟶ F.obj X ↦ k x) hmap⟩

private theorem compactRealization_in_skeleton {X : SSet.{u}}
    {K : Set (realization.obj X)} (hK : IsCompact K) :
    ∃ n, K ⊆ Set.range (realization.map (X.skeleton n).ι) := by
  classical
  let : CWStructure (realization.obj X) := realizationCWStructure X
  obtain ⟨A, hA, hKA⟩ := P202.Topology.compactContainedInFiniteSubcomplex K hK
  let s := hA.toFinset
  refine ⟨s.sup Sigma.fst + 1, ?_⟩
  rw [realizationSkeletonRange]
  intro p hp
  obtain ⟨m, c, hc⟩ := Set.mem_iUnion₂.mp (hKA hp)
  have hms : (⟨m, c.val⟩ : Σ k, Cell (realization.obj X) k) ∈ s :=
    hA.mem_toFinset.mpr c.prop
  have hm := Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hms)
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨c.val, hc⟩⟩⟩

/-- The comparison from the face-only to the ordinary realization is a weak
homotopy equivalence. Both filtrations use the skeleton of the simplicial set. -/
theorem fatToRealization_weakEquivalence (X : SSet.{u}) : IsWeakEquivalence (fatToRealization X) := by
  let U (n : ℕ) := Set.range (fatRealizationMap (X.skeleton n).ι)
  let V (n : ℕ) := Set.range (realization.map (X.skeleton n).ι)
  have hU : Monotone U := realizationSkeletonRanges_monotone fatRealizationFunctor X
  have hV : Monotone V := realizationSkeletonRanges_monotone realization X
  have hm (n : ℕ) : Set.MapsTo (fatToRealization X) (U n) (V n) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fatToRealization (X.skeleton n) x, (fatToRealization_naturality (X.skeleton n).ι x).symm⟩
  apply isWeakEquivalence_of_stages U V (fatToRealization X) hU hV
    (fun _ ↦ compactFatRealization_in_skeleton) (fun _ ↦ compactRealization_in_skeleton) hm
  intro n
  let f : C(U n, V n) :=
    ⟨fun p ↦ ⟨fatToRealization X p, hm n p.property⟩,
      ((fatToRealization X).continuous.comp continuous_subtype_val).subtype_mk _⟩
  change IsWeakEquivalence f
  let e : FatRealization (X.skeleton n) ≃ₜ U n :=
    (fatRealizationMap_subcomplex (X.skeleton n).ι).1.isEmbedding.toHomeomorph
  let e' : realization.obj (X.skeleton n) ≃ₜ V n :=
    (realizationSubcomplexClosedEmbedding (X.skeleton n)).isEmbedding.toHomeomorph
  have he : f = (e' : C(realization.obj (X.skeleton n), V n)).comp
      ((fatToRealization (X.skeleton n)).comp (e.symm : C(U n, FatRealization (X.skeleton n)))) := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change fatToRealization X p.val = (e' (fatToRealization _ (e.symm p))).val
    calc
      fatToRealization X p.val = fatToRealization X (e (e.symm p)).val :=
        congrArg (fun z : U n ↦ fatToRealization X z.val) (e.apply_symm_apply p).symm
      _ = _ := fatToRealization_naturality (X.skeleton n).ι (e.symm p)
  rw [he]
  let : SSet.HasDimensionLT (X.skeleton n : SSet.{u}) n := hasDimensionLT_skeleton X n
  exact isWeakEquivalence_of_hasHomotopyInverse (homotopyInverse_comp _ _
    (homotopyInverse_comp _ _ (homeomorph_hasHomotopyInverse e.symm)
      (fatToRealization_hasHomotopyInverse_of_hasDimensionLT n (X.skeleton n)))
    (homeomorph_hasHomotopyInverse e'))

end RealizationComparison

section PointedHomotopy

open P202Specs.Topology P202Specs.Topology.HomotopyExtension
open P202.Topology.CellularApproximation.Cylinder

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
  [CWStructure A] {a : A} {b : B}

/-- If the track of a homotopy at a CW vertex contracts relative to its
ends, the homotopy can be chosen to fix that vertex. -/
private theorem homotopicRel_of_contractibleTrack
    (A₀ : Subcomplex A) (hA₀ : A₀.carrier = {a})
    {f g : C(A, B)} (H : f.Homotopy g) (hf : f a = b) (hg : g a = b)
    (T : C(I × I, B)) (h₀ : ∀ t, T (0, t) = H (t, a))
    (h₁ : ∀ t, T (1, t) = b)
    (hends : ∀ s, T (s, 0) = b ∧ T (s, 1) = b) :
    f.HomotopicRel g {a} := by
  classical
  let : CWStructure (I × A) := cylinderCWStructure A
  obtain ⟨U, hU⟩ := cylinderCW_relativeSubcomplex A A₀
  have hmem (z : I × A) : z ∈ U.carrier ↔ z.1 = 0 ∨ z.1 = 1 ∨ z.2 = a := by
    rw [hU, cylinderRelativeSet, hA₀]
    simp
  let track : Set (I × U) := {q | q.2.val.2 = a}
  let ends : Set (I × U) := {q | q.2.val.1 = 0 ∨ q.2.val.1 = 1}
  have htrack : IsClosed track :=
    isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hEnds : IsClosed ends :=
    (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const (y := (0 : I)))).union
    (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const (y := (1 : I))))
  have hcover : track ∪ ends = Set.univ := by
    ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true, track, ends, Set.mem_ofPred_eq]
    rcases (hmem q.2.val).mp q.2.prop with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  let L (q : I × U) : B :=
    if q.2.val.2 = a then T (q.1, q.2.val.1) else H q.2.val
  have hL_track (q : I × U) (hq : q ∈ track) : L q = T (q.1, q.2.val.1) := ite_eq_left hq
  have hL_ends (q : I × U) (hq : q ∈ ends) : L q = H q.2.val := by
    by_cases ht : q.2.val.2 = a
    · unfold L
      rw [ite_eq_left ht]
      rcases q with ⟨s, ⟨⟨t, x⟩, hx⟩⟩
      change x = a at ht
      change t = 0 ∨ t = 1 at hq
      subst x
      rcases hq with rfl | rfl
      · exact (hends s).1.trans ((H.apply_zero a).trans hf).symm
      · exact (hends s).2.trans ((H.apply_one a).trans hg).symm
    · exact ite_eq_right ht
  have hL : Continuous L := by
    rw [← continuousOn_univ, ← hcover]
    apply ContinuousOn.union_of_isClosed _ _ htrack hEnds
    · exact (T.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn.congr
        hL_track
    · exact (H.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.congr
        hL_ends
  let l₁ : C(U, B) := ⟨fun z ↦ L (1, z), hL.comp
    ((continuous_const : Continuous (fun _ : U ↦ (1 : I))).prodMk continuous_id)⟩
  let H₀ : (H.toContinuousMap.comp (subcomplexInclusion U)).Homotopy l₁ :=
    { toFun := L
      continuous_toFun := hL
      map_zero_left := by
        intro z
        by_cases hz : z.val.2 = a
        · change L (0, z) = H z.val
          rw [hL_track _ hz, h₀]
          exact congrArg H (Prod.ext rfl hz.symm)
        · exact ite_eq_right hz
      map_one_left := fun _ ↦ rfl }
  obtain ⟨k, K, hK⟩ := P202.Topology.cwHomotopyExtension (I × A) B U H.toContinuousMap l₁ H₀
  have he (q : I × A) (hq : q ∈ U.carrier) : k q = L (1, ⟨q, hq⟩) :=
    (K.apply_one q).symm.trans (hK 1 ⟨q, hq⟩)
  refine ⟨{
    toHomotopy :=
      { toContinuousMap := k
        map_zero_left := by
          intro z
          exact (he (0, z) ((hmem _).mpr (Or.inl rfl))).trans
            ((hL_ends _ (Or.inl rfl)).trans (H.apply_zero z))
        map_one_left := by
          intro z
          exact (he (1, z) ((hmem _).mpr (Or.inr (Or.inl rfl)))).trans
            ((hL_ends _ (Or.inr rfl)).trans (H.apply_one z)) }
    prop' := by
      intro t z hz
      have hz' : z = a := Set.mem_singleton_iff.mp hz
      subst z
      exact (he (t, a) ((hmem _).mpr (Or.inr (Or.inr rfl)))).trans
        ((hL_track _ rfl).trans ((h₁ t).trans hf.symm))
  }⟩

private theorem exists_pointedLeftInverse [CWStructure B]
    (A₀ : Subcomplex A) (hA₀ : A₀.carrier = {a})
    (B₀ : Subcomplex B) (hB₀ : B₀.carrier = {b})
    (f : BasedMap a b) (g : C(B, A)) (H : (g.comp f.map).Homotopy (ContinuousMap.id A)) :
    ∃ g' : BasedMap b a, Nonempty ((g'.comp f).BasedHomotopy (.id a)) ∧ g'.map.Homotopic g := by
  let p : Path (g b) a :=
    { toFun := fun t ↦ H (t, a)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (H.apply_zero a).trans (congrArg g f.point)
      target' := H.apply_one a }
  have hpoint (z : B₀) : z.val = b := Set.mem_singleton_iff.mp (hB₀ ▸ z.prop)
  let G₀ : (g.comp (subcomplexInclusion B₀)).Homotopy (ContinuousMap.const B₀ a) :=
    { toFun := fun q ↦ p q.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun z ↦ p.source.trans (congrArg g (hpoint z).symm)
      map_one_left := fun _ ↦ p.target }
  obtain ⟨v, G, hG⟩ := P202.Topology.cwHomotopyExtension B A B₀ g _ G₀
  have hb : b ∈ B₀.carrier := hB₀.symm ▸ Set.mem_singleton b
  have hG' (s : I) : G (s, b) = p s := hG s ⟨b, hb⟩
  let g' : BasedMap b a :=
    ⟨v, (G.apply_one b).symm.trans ((hG' 1).trans p.target)⟩
  let H' := (G.compContinuousMap f.map).symm.trans H
  have htrace (t : I) : H' (t, a) = (p.symm.trans p) t := by
    dsimp only [H']
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · change G (unitInterval.symm _, f.map a) = p (unitInterval.symm _)
      rw [f.point]
      exact hG' _
    · rfl
  let T := (Path.Homotopy.reflSymmTrans p).symm
  have hrel := homotopicRel_of_contractibleTrack A₀ hA₀ H'
    (PointedMap.comp g' f).point rfl T.toHomotopy.toContinuousMap
    (fun t ↦ (T.toHomotopy.apply_zero t).trans (htrace t).symm)
    (fun t ↦ T.toHomotopy.apply_one t)
    (fun t ↦ ⟨T.source t, T.target t⟩)
  exact ⟨g', hrel, ⟨G.symm⟩⟩

private def precomposePointedHomotopy
    {X : Type*} {Y : Type*} {Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z}
    {f g : BasedMap y z} (H : f.BasedHomotopy g) (j : BasedMap x y) :
    (f.comp j).BasedHomotopy (g.comp j) where
  toHomotopy := H.toHomotopy.compContinuousMap j.map
  prop' t p hp := H.prop' t (j.map p) (by
    rw [Set.mem_singleton_iff.mp hp, j.point]
    exact Set.mem_singleton _)

/-- A pointed map between CW complexes with vertices as basepoints has a
pointed homotopy inverse whenever it has an unbased homotopy inverse. -/
theorem basedHomotopyEquiv_of_hasHomotopyInverse [CWStructure B]
    (A₀ : Subcomplex A) (hA₀ : A₀.carrier = {a})
    (B₀ : Subcomplex B) (hB₀ : B₀.carrier = {b})
    (f : BasedMap a b) (hf : HasHomotopyInverse f.map) :
    Nonempty (BasedHomotopyEquiv a b) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  obtain ⟨v, ⟨L⟩, ⟨G⟩⟩ := exists_pointedLeftInverse A₀ hA₀ B₀ hB₀ f g H
  let h := ((ContinuousMap.Homotopy.refl f.map).comp G).trans K
  obtain ⟨w, ⟨R⟩, _⟩ := exists_pointedLeftInverse B₀ hB₀ A₀ hA₀ v f.map h
  let R' := precomposePointedHomotopy R (f.comp v)
  let L' := (precomposePointedHomotopy L v).compContinuousMap w.map
  have hright : (f.comp v).BasedHomotopy (.id b) := by
    refine (R'.symm.cast ?_ rfl).trans ((L'.cast ?_ ?_).trans R)
    · ext
      rfl
    · ext
      rfl
    · ext
      rfl
  exact ⟨⟨f, v, L, hright⟩⟩

end PointedHomotopy

/-- Once the ordinary realization comparison induces isomorphisms on
homotopy groups and path components, the marked CW structures give the
pointed homotopy equivalence required by the Spec. -/
theorem pointedSimplicialModel_of_fatComparison
    (h : ∀ X : SSet.{u}, IsWeakEquivalence (fatToRealization X)) :
    TopologyPointedSimplicialModelSpec.pointedSimplicialModel.{u} := by
  apply pointedSimplicialModel_of_fatToRealization
  intro X a
  obtain ⟨C, b, hb⟩ := fatVertex_zeroCell a
  let : CWStructure (FatRealization X) := C
  let : CWStructure (realization.obj X) := realizationCWStructure X
  have hsk : fatVertex a ∈ skeleton (FatRealization X) 0 :=
    Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by simp, Set.mem_iUnion.mpr ⟨b, hb⟩⟩⟩
  obtain ⟨A₀, hA₀⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex (fatVertex a) hsk
  obtain ⟨B₀, hB₀⟩ := realizationVertexSubcomplex a
  let f : BasedMap (fatVertex a) (vertex a) := ⟨fatToRealization X, fatToRealization_vertex a⟩
  exact basedHomotopyEquiv_of_hasHomotopyInverse A₀ hA₀ B₀ hB₀ f
    (P202.Topology.whitehead f.map ((whiteheadCompatibility f.map).mp (h X)))

/-- A vertex of a simplicial set determines a vertex in an abstract simplicial
complex with a based homotopy equivalent realization. -/
theorem pointedSimplicialModel : TopologyPointedSimplicialModelSpec.pointedSimplicialModel.{u} :=
  pointedSimplicialModel_of_fatComparison fatToRealization_weakEquivalence

end KTheoryFoundations.Topology
