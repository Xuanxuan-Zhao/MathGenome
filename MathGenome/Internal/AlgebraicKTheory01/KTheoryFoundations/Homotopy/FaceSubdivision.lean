import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.NondegenerateFaces
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FaceSubdivision
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FatProjection
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PosetApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FatProjection
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PosetApproximation
open CategoryTheory Opposite Convexity
open scoped Simplicial Topology unitInterval

universe u v

noncomputable section

namespace KTheoryFoundations.Topology.FaceSubdivision

open TopologyModelSpec FaceSubdivisionSpec
open FatProjectionSpec (singularChartMapEvaluation)

private def shapeFunctor (X : SSet.{u}) : NondegenerateFace X ⥤ SimplexCategory where
  obj a := a.shape
  map f := f.inclusion
  map_id _ := rfl
  map_comp _ _ := rfl

private def verticesAt {X : SSet.{u}} {n : SimplexCategory}
    (x : ComposableArrows (NondegenerateFace X) n.len) (j : Fin (n.len + 1))
    (k : Fin (n.len + 1)) (h : k ≤ j) :
    Fin ((x.obj j).shape.len + 1) :=
  (x.map (homOfLE h)).inclusion.toOrderHom (Fin.last (x.obj k).shape.len)

private theorem verticesAt_comp {X : SSet.{u}} {n : SimplexCategory}
    (x : ComposableArrows (NondegenerateFace X) n.len) {i j k : Fin (n.len + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    (x.map (homOfLE hjk)).inclusion.toOrderHom (verticesAt x j i hij) =
      verticesAt x k i (hij.trans hjk) := by
  let F := x ⋙ shapeFunctor X
  have h : F.map (homOfLE (hij.trans hjk)) =
      F.map (homOfLE hij) ≫ F.map (homOfLE hjk) := F.map_comp _ _
  exact congrArg (fun a : (x.obj i).shape ⟶ (x.obj k).shape =>
    a.toOrderHom (Fin.last (x.obj i).shape.len)) h.symm

private def lastVertexOperator {X : SSet.{u}} {n : SimplexCategory}
    (x : ComposableArrows (NondegenerateFace X) n.len) :
    n ⟶ (x.obj (Fin.last n.len)).shape :=
  SimplexCategory.Hom.mk
    { toFun := fun i => verticesAt x (Fin.last n.len) i (Fin.le_last i)
      monotone' := by
        intro i j hij
        change verticesAt x (Fin.last n.len) i _ ≤ verticesAt x (Fin.last n.len) j _
        rw [← verticesAt_comp x hij (Fin.le_last j)]
        exact (x.map (homOfLE (Fin.le_last j))).inclusion.toOrderHom.monotone (Fin.le_last _) }

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial last-vertex map for the nerve of the face incidence
category. Each flag is sent to the corresponding sequence of last vertices
inside the largest member of the flag. -/
def lastVertex (X : SSet.{u}) : nerve (NondegenerateFace X) ⟶ X where
  app n := ↾fun x => X.map (lastVertexOperator (n := n.unop) x).op
    (x.obj (Fin.last n.unop.len)).label
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    change ComposableArrows (NondegenerateFace X) m.unop.len at x
    let F := SimplexCategory.toCat.map f.unop
    let y := x.whiskerLeft F.toFunctor
    let j := f.unop.toOrderHom (Fin.last n.unop.len)
    let k := Fin.last m.unop.len
    let i : (x.obj j).shape ⟶ (x.obj k).shape :=
      (x.map (homOfLE (Fin.le_last j))).inclusion
    have hi : X.map i.op (x.obj k).label = (x.obj j).label :=
      (x.map (homOfLE (Fin.le_last j))).label_eq
    have h : lastVertexOperator y ≫ i = f.unop ≫ lastVertexOperator x := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext t
      change (x.map (homOfLE (Fin.le_last j))).inclusion.toOrderHom
        (verticesAt x j (f.unop.toOrderHom t) _) = verticesAt x k (f.unop.toOrderHom t) _
      exact verticesAt_comp x _ _
    change X.map (lastVertexOperator y).op (x.obj j).label =
      X.map f (X.map (lastVertexOperator x).op (x.obj k).label)
    have hop : i.op ≫ (lastVertexOperator y).op =
        (lastVertexOperator x).op ≫ f := congrArg Quiver.Hom.op h
    rw [← hi]
    calc
      _ = X.map (i.op ≫ (lastVertexOperator y).op) (x.obj k).label :=
        (Functor.map_comp_apply X i.op (lastVertexOperator y).op (x.obj k).label).symm
      _ = X.map ((lastVertexOperator x).op ≫ f) (x.obj k).label :=
        congrArg (fun g => X.map g (x.obj k).label) hop
      _ = _ := Functor.map_comp_apply X (lastVertexOperator x).op f (x.obj k).label

open private Barycentric realizationChart realizationChart_map realizationChart_naturality
  realizationChart_continuous_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

open private iConvexComb_weights continuous_iConvexComb_finite
  from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation

private def flagPoint {X : SSet.{u}} (q : ∀ n : SimplexCategory, Barycentric n)
    {n : SimplexCategory} (x : ComposableArrows (NondegenerateFace X) n.len)
    (t : Barycentric n) : Barycentric (x.obj (Fin.last n.len)).shape :=
  t.iConvexComb (fun j => (q (x.obj j).shape).map
    (x.map (homOfLE (Fin.le_last j))).inclusion)

private theorem faceChart_natural {X : SSet.{u}} {a b : NondegenerateFace X} (f : a ⟶ b)
    (t : Barycentric a.shape) :
    realizationChart a.label t = realizationChart b.label (t.map f.inclusion) := by
  rw [← realizationChart_map, f.label_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem flagChart_natural {X : SSet.{u}} (q : ∀ n : SimplexCategory, Barycentric n)
    {m n : SimplexCategory} (f : m ⟶ n) (x : ComposableArrows (NondegenerateFace X) n.len)
    (t : Barycentric m) :
    let y := x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
    realizationChart (x.obj (Fin.last n.len)).label (flagPoint q x (t.map f)) =
    realizationChart (y.obj (Fin.last m.len)).label (flagPoint q y t) := by
  let y := x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
  let j := f.toOrderHom (Fin.last m.len)
  let k := Fin.last n.len
  let i : x.obj j ⟶ x.obj k := x.map (homOfLE (Fin.le_last j))
  change _ = realizationChart (x.obj j).label (flagPoint q y t)
  rw [faceChart_natural i]
  congr 1
  unfold flagPoint
  rw [iConvexComb_map, map_iConvexComb]
  congr 1
  funext r
  let a : NondegenerateFace X := x.obj (f.toOrderHom r)
  let d : a ⟶ x.obj j := x.map (homOfLE (f.toOrderHom.monotone (Fin.le_last r)))
  let u : a ⟶ x.obj k := x.map (homOfLE (Fin.le_last (f.toOrderHom r)))
  change (q a.shape).map u.inclusion = ((q a.shape).map d.inclusion).map i.inclusion
  rw [← StdSimplex.map_comp]
  let F := x ⋙ shapeFunctor X
  have h := F.map_comp (homOfLE (f.toOrderHom.monotone (Fin.le_last r)))
    (homOfLE (Fin.le_last j))
  exact congrArg (fun h : a.shape ⟶ (x.obj k).shape => (q a.shape).map h) h

private theorem continuous_flagPoint {X : SSet.{u}} {T : Type v} [TopologicalSpace T]
    (q : ∀ n : SimplexCategory, T → Barycentric n) (hq : ∀ n, Continuous (q n))
    {n : SimplexCategory} (x : ComposableArrows (NondegenerateFace X) n.len) :
    Continuous (fun p : Barycentric n × T => flagPoint (fun k => q k p.2) x p.1) := by
  let K := (x.obj (Fin.last n.len)).shape
  let a (j : Fin (n.len + 1)) (s : T) : Barycentric K :=
    (q (x.obj j).shape s).map (x.map (homOfLE (Fin.le_last j))).inclusion
  have ha (j : Fin (n.len + 1)) : Continuous (a j) :=
    (StdSimplex.continuous_map ℝ _).comp (hq _)
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro r
  have he (p : Barycentric n × T) :
      (flagPoint (fun k => q k p.2) x p.1).weights r =
        ∑ j : Fin (n.len + 1), p.1.weights j * (a j p.2).weights r := by
    change (p.1.iConvexComb (fun j => a j p.2)).weights r = _
    rw [iConvexComb_weights, Finsupp.sum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)
  simp only [Function.comp_def, he]
  exact continuous_finsetSum _ (fun j _ => ((StdSimplex.continuous_weights_apply ℝ j).comp
    continuous_fst).mul (((StdSimplex.continuous_weights_apply ℝ r).comp (ha j)).comp continuous_snd))

private def affineFlagChart {X : SSet.{u}} (q : ∀ n : SimplexCategory, Barycentric n)
    {n : SimplexCategory} (x : ComposableArrows (NondegenerateFace X) n.len) (t : Barycentric n) :
    realization.obj X :=
  realizationChart (x.obj (Fin.last n.len)).label (flagPoint q x t)

set_option backward.isDefEq.respectTransparency false in
private theorem affineFlagChart_natural {X : SSet.{u}}
    (q : ∀ n : SimplexCategory, Barycentric n) {m n : SimplexCategory} (f : m ⟶ n)
    (x : (nerve (NondegenerateFace X)).obj (op n)) (t : Barycentric m) :
    affineFlagChart q ((nerve (NondegenerateFace X)).map f.op x) t = affineFlagChart q x (t.map f) :=
  (flagChart_natural q f x t).symm

private def flagFamilyChart {X : SSet.{u}} {n : SimplexCategory}
    (q : ∀ n : SimplexCategory, I → Barycentric n) (hq : ∀ n, Continuous (q n))
    (x : (nerve (NondegenerateFace X)).obj (op n)) :
    C(Barycentric n, C(I, realization.obj X)) :=
  ContinuousMap.curry ((realizationChart (x.obj (Fin.last n.len)).label).comp
    ⟨_, continuous_flagPoint q hq (n := n) x⟩)

private theorem flagFamilyChart_natural {X : SSet.{u}}
    (q : ∀ n : SimplexCategory, I → Barycentric n) (hq : ∀ n, Continuous (q n))
    {m n : SimplexCategory} (f : m ⟶ n) (x : (nerve (NondegenerateFace X)).obj (op n)) (t : Barycentric m) :
    flagFamilyChart q hq (n := m) ((nerve (NondegenerateFace X)).map f.op x) t =
      flagFamilyChart q hq (n := n) x (t.map f) := by
  ext s
  exact affineFlagChart_natural (fun k => q k s) (m := m) (n := n) f x t

private def flagFamily (X : SSet.{u})
    (q : ∀ n : SimplexCategory, I → Barycentric n) (hq : ∀ n, Continuous (q n)) :
    C(realization.obj (nerve (NondegenerateFace X)), C(I, realization.obj X)) :=
  (singularEvaluationModel (Y := TopCat.of C(I, realization.obj X))
    (FatRealization.singularChartMapModel (fun {n} x => flagFamilyChart q hq (n := n) x)
      (fun {m n} f x t => flagFamilyChart_natural q hq (m := m) (n := n) f x t))).hom

private theorem flagFamily_chart {X : SSet.{u}}
    (hEval : singularChartMapEvaluation.{u})
    (q : ∀ n : SimplexCategory, I → Barycentric n) (hq : ∀ n, Continuous (q n))
    {n : SimplexCategory} (x : (nerve (NondegenerateFace X)).obj (op n)) (t : Barycentric n) :
    flagFamily X q hq (realizationChart x t) = flagFamilyChart q hq x t :=
  hEval (Z := TopCat.of C(I, realization.obj X))
    (fun {n} x => flagFamilyChart q hq (n := n) x)
    (fun {m n} f x t => flagFamilyChart_natural q hq (m := m) (n := n) f x t) x t

/-- Map the realization of flags to the original realization by choosing a point
in each standard simplex and extending affinely in each flag chart. -/
def flagMap (X : SSet.{u}) (q : ∀ n : SimplexCategory, Barycentric n) :
    C(realization.obj (nerve (NondegenerateFace X)), realization.obj X) :=
  (⟨fun F : C(I, realization.obj X) => F 0, continuous_eval_const _⟩ :
    C(C(I, realization.obj X), realization.obj X)).comp
    (flagFamily X (fun n _ => q n) (fun _ => continuous_const))

theorem flagMap_chart {X : SSet.{u}}
    (hEval : singularChartMapEvaluation.{u}) (q : ∀ n : SimplexCategory, Barycentric n)
    {n : SimplexCategory} (x : (nerve (NondegenerateFace X)).obj (op n)) (t : Barycentric n) :
    flagMap X q (realizationChart x t) = affineFlagChart q (n := n) x t := by
  have h := flagFamily_chart hEval (fun n _ => q n) (fun _ => continuous_const) x t
  exact congrArg (fun (F : C(I, realization.obj X)) => F 0) h

/-- The affine comparison from the barycentric flags of the face category
to the realization of the original simplicial set. -/
def barycentricMap (X : SSet.{u}) :
    C(realization.obj (nerve (NondegenerateFace X)), realization.obj X) :=
  flagMap X (fun _ => StdSimplex.barycenter)

private theorem continuous_flagMap_parameter (X : SSet.{u})
    (hEval : singularChartMapEvaluation.{u})
    (q : ∀ n : SimplexCategory, I → Barycentric n) (hq : ∀ n, Continuous (q n)) :
    Continuous (fun p : I × realization.obj (nerve (NondegenerateFace X)) =>
      flagMap X (fun n => q n p.1) p.2) := by
  let F := flagFamily X q hq
  have hF : Continuous (fun p : I × realization.obj (nerve (NondegenerateFace X)) => F p.2 p.1) :=
    (ContinuousMap.continuous_uncurry_of_continuous F).comp continuous_swap
  have h : (fun p : I × realization.obj (nerve (NondegenerateFace X)) =>
      flagMap X (fun n => q n p.1) p.2) = fun p => F p.2 p.1 := by
    funext p
    obtain ⟨n, x, ⟨t⟩, hp⟩ := exists_simplexMap_eq (nerve (NondegenerateFace X)) p.2
    have hp' : realizationChart (X := nerve (NondegenerateFace X)) x t = p.2 := hp
    change flagMap X (fun k => q k p.1) p.2 = F p.2 p.1
    rw [← hp', flagMap_chart hEval (fun k => q k p.1) x t]
    change _ = flagFamily X q hq (realizationChart (X := nerve (NondegenerateFace X)) x t) p.1
    rw [flagFamily_chart hEval q hq x t]
    rfl
  exact h.symm ▸ hF

/-- Changing the chosen points in the flag chart gives a homotopy by
linear interpolation within the final simplex of each flag. -/
theorem flagMap_homotopic (X : SSet.{u})
    (hEval : singularChartMapEvaluation.{u})
    (q r : ∀ n : SimplexCategory, Barycentric n) :
    (flagMap X q).Homotopic (flagMap X r) := by
  let Q (n : SimplexCategory) (t : I) : Barycentric n :=
    convexCombPair (R := ℝ) (unitInterval.symm t) t
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (q n) (r n)
  have hc (n : SimplexCategory) : Continuous (Q n) := StdSimplex.continuous_convexCombPair _ _
  refine ⟨⟨⟨_, continuous_flagMap_parameter X hEval Q hc⟩, ?_, ?_⟩⟩
  · intro x
    change flagMap X (fun n => Q n 0) x = flagMap X q x
    rw [show (fun n => Q n 0) = q from funext fun n => by simp [Q]]
  · intro x
    change flagMap X (fun n => Q n 1) x = flagMap X r x
    rw [show (fun n => Q n 1) = r from funext fun n => by simp [Q]]

private theorem flagPoint_lastVertex {X : SSet.{u}} {n : SimplexCategory}
    (x : ComposableArrows (NondegenerateFace X) n.len) (t : Barycentric n) :
    flagPoint (fun j => StdSimplex.single (Fin.last j.len)) x t =
      t.map (lastVertexOperator x) := by
  unfold flagPoint
  simp only [StdSimplex.map_single]
  rw [← Convexity.iConvexComb_map, StdSimplex.iConvexComb_single]
  rfl

/-- The barycentric map is homotopic to the realization of the last-vertex map. -/
theorem barycentricMap_homotopic (X : SSet.{u}) (hEval : singularChartMapEvaluation.{u}) :
    (barycentricMap X).Homotopic (realization.map (lastVertex X)).hom := by
  let q (n : SimplexCategory) : Barycentric n := StdSimplex.single (Fin.last n.len)
  have h := flagMap_homotopic X hEval (fun _ => StdSimplex.barycenter) q
  have he : flagMap X q = (realization.map (lastVertex X)).hom := by
    ext p
    obtain ⟨n, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (nerve (NondegenerateFace X)) p
    change flagMap X q (realizationChart x t) =
      realization.map (lastVertex X) (realizationChart x t)
    rw [flagMap_chart hEval q (n := n) x t]
    change realizationChart (x.obj (Fin.last n.len)).label (flagPoint q x t) =
      realization.map (lastVertex X) (realizationChart x t)
    rw [realizationChart_naturality,
      show flagPoint q x t = t.map (lastVertexOperator (n := n) x) from
        flagPoint_lastVertex (n := n) x t, ← realizationChart_map]
    rfl
  rw [← he]
  exact h

/-- The nonempty vertex subsets of a standard simplex. -/
private abbrev VertexFace (n : SimplexCategory) :=
  {S : Finset (Fin (n.len + 1)) // S.Nonempty}

private abbrev vertexFaceShape {n : SimplexCategory} (S : VertexFace n) : SimplexCategory :=
  ⦋S.val.card - 1⦌

private def vertexFaceOrderIso {n : SimplexCategory} (S : VertexFace n) :
    Fin ((vertexFaceShape S).len + 1) ≃o S.val :=
  S.val.orderIsoOfFin (by have := S.property.card_pos; dsimp; omega)

private def vertexFaceParam {n : SimplexCategory} (S : VertexFace n) :
    vertexFaceShape S ⟶ n :=
  SimplexCategory.Hom.mk
    ⟨fun i => (vertexFaceOrderIso S i).val, (vertexFaceOrderIso S).monotone⟩

private theorem vertexFaceParam_range {n : SimplexCategory} (S : VertexFace n) :
    Set.range (vertexFaceParam S).toOrderHom = (S.val : Set (Fin (n.len + 1))) := by
  change Set.range (fun i => (vertexFaceOrderIso S i).val) = _
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    exact (vertexFaceOrderIso S i).property
  · intro hj
    exact ⟨(vertexFaceOrderIso S).symm ⟨j, hj⟩,
      congrArg Subtype.val ((vertexFaceOrderIso S).apply_symm_apply ⟨j, hj⟩)⟩

private theorem vertexFaceParam_mono {n : SimplexCategory} (S : VertexFace n) :
    Mono (vertexFaceParam S) := by
  rw [SimplexCategory.mono_iff_injective]
  intro _i _j h
  exact (vertexFaceOrderIso S).injective (Subtype.ext h)

private def vertexFaceInclusion {n : SimplexCategory} {S T : VertexFace n}
    (h : S ≤ T) : vertexFaceShape S ⟶ vertexFaceShape T :=
  SimplexCategory.Hom.mk
    ⟨fun i => (vertexFaceOrderIso T).symm
      ⟨(vertexFaceOrderIso S i).val, h (vertexFaceOrderIso S i).property⟩,
      fun _ _ hij => (vertexFaceOrderIso T).symm.monotone ((vertexFaceOrderIso S).monotone hij)⟩

private theorem vertexFaceInclusion_mono {n : SimplexCategory} {S T : VertexFace n}
    (h : S ≤ T) : Mono (vertexFaceInclusion h) := by
  rw [SimplexCategory.mono_iff_injective]
  intro _i _j he
  apply (vertexFaceOrderIso S).injective
  apply Subtype.ext
  exact congrArg (fun a : T.val => a.val) ((vertexFaceOrderIso T).symm.injective he)

private theorem vertexFaceInclusion_param {n : SimplexCategory} {S T : VertexFace n}
    (h : S ≤ T) : vertexFaceInclusion h ≫ vertexFaceParam T = vertexFaceParam S := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change ((vertexFaceOrderIso T)
    ((vertexFaceOrderIso T).symm ⟨(vertexFaceOrderIso S j).val, _⟩)).val =
      (vertexFaceOrderIso S j).val
  rw [OrderIso.apply_symm_apply]

/-- For a fixed simplex, its ordered nonempty vertex subsets give a functor
to the incidence category of nondegenerate simplices. -/
private def vertexFaceFunctor {X : SSet.{u}} (hX : HasNondegenerateFaces X) (a : NondegenerateFace X) : VertexFace a.shape ⥤ NondegenerateFace X where
  obj S :=
    letI := vertexFaceParam_mono S
    ⟨vertexFaceShape S, X.map (vertexFaceParam S).op a.label,
      hX (vertexFaceParam S) a.label a.nondegenerate⟩
  map f :=
    ⟨vertexFaceInclusion (leOfHom f), vertexFaceInclusion_mono _,
      by
        rw [← Functor.map_comp_apply, ← op_comp, vertexFaceInclusion_param]⟩
  map_id S := by
    have : Mono (vertexFaceParam S) := vertexFaceParam_mono S
    have hi : vertexFaceInclusion (leOfHom (𝟙 S)) = 𝟙 _ := by
      apply (cancel_mono (vertexFaceParam S)).mp
      rw [vertexFaceInclusion_param, Category.id_comp]
    exact NondegenerateFace.Hom.ext hi
  map_comp {S T U} f g := by
    let : Mono (vertexFaceParam U) := vertexFaceParam_mono U
    apply NondegenerateFace.Hom.ext
    change vertexFaceInclusion (leOfHom (f ≫ g)) =
      vertexFaceInclusion (leOfHom f) ≫ vertexFaceInclusion (leOfHom g)
    apply (cancel_mono (vertexFaceParam U)).mp
    rw [Category.assoc, vertexFaceInclusion_param, vertexFaceInclusion_param,
      vertexFaceInclusion_param]

private theorem map_barycenter_of_injective {A B : Type*}
    [Fintype A] [Nonempty A] [DecidableEq B] {f : A → B} (hf : Function.Injective f) :
    (StdSimplex.barycenter (K := ℝ) (M := A)).map f =
      StdSimplex.subBarycenter (Finset.univ.image f) (Finset.univ_nonempty.image f) := by
  apply StdSimplex.ext
  rw [StdSimplex.weights_map, StdSimplex.weights_subBarycenter,
    StdSimplex.weights_subBarycenter, Finsupp.mapDomain_finsetSum,
    Finset.card_image_of_injective _ hf, Finset.sum_image (fun _ _ _ _ h => hf h)]
  simp only [Finsupp.mapDomain_single]

/-- The affine chart of a face sends its barycenter to the barycenter of
the corresponding vertex subset of the ambient simplex. -/
theorem vertexFaceParam_barycenter {n : SimplexCategory} (S : VertexFace n) :
    (StdSimplex.barycenter (K := ℝ) (M := Fin ((vertexFaceShape S).len + 1))).map
      (vertexFaceParam S) = StdSimplex.subBarycenter S.val S.property := by
  have h := map_barycenter_of_injective
    ((SimplexCategory.mono_iff_injective (f := vertexFaceParam S)).mp (vertexFaceParam_mono S))
  have hr : Finset.univ.image (vertexFaceParam S).toOrderHom = S.val := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, vertexFaceParam_range]
  change (StdSimplex.barycenter (K := ℝ)).map (vertexFaceParam S).toOrderHom = _
  simpa only [hr] using h

private def liftedVertexFaceFunctor {X : SSet.{u}} (hX : HasNondegenerateFaces X) (a : NondegenerateFace X) :
    ULift.{u} (VertexFace a.shape) ⥤ NondegenerateFace X :=
  ((show Monotone (ULift.down : ULift.{u} (VertexFace a.shape) → VertexFace a.shape)
    from fun _ _ h => h).functor) ⋙ vertexFaceFunctor hX a

/-- Regard the nerve of the vertex-face poset of a simplex as flags of
simplex labels, in the same universe as the original simplicial set. -/
private def nerveVertexFaces {X : SSet.{u}} (hX : HasNondegenerateFaces X) (a : NondegenerateFace X) :
    nerve (ULift.{u} (VertexFace a.shape)) ⟶ nerve (NondegenerateFace X) where
  app _ := ↾fun x => x ⋙ liftedVertexFaceFunctor hX a
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Within a single original simplex the subdivision map is the affine
combination of the barycenters of the successive subsets in the flag. -/
private theorem barycentricMap_vertexFace_chart {X : SSet.{u}}
    (hEval : singularChartMapEvaluation.{u}) (hX : HasNondegenerateFaces X) (a : NondegenerateFace X)
    {n : SimplexCategory} (x : (nerve (ULift.{u} (VertexFace a.shape))).obj (op n)) (t : Barycentric n) :
    barycentricMap X
      (realization.map (nerveVertexFaces hX a)
        (realizationChart (X := nerve (ULift.{u} (VertexFace a.shape))) x t)) =
      realizationChart a.label
        (t.iConvexComb (fun j => StdSimplex.subBarycenter (x.obj j).down.val (x.obj j).down.property)) := by
  let y : (nerve (NondegenerateFace X)).obj (op n) := x ⋙ liftedVertexFaceFunctor hX a
  let S : VertexFace a.shape := (x.obj (Fin.last n.len)).down
  let f : y.obj (Fin.last n.len) ⟶ a := ⟨vertexFaceParam S, vertexFaceParam_mono S, rfl⟩
  have h : (nerveVertexFaces hX a).app (op n) x = y := rfl
  rw [realizationChart_naturality, h]
  change flagMap X (fun _ => StdSimplex.barycenter)
    (realizationChart (X := nerve (NondegenerateFace X)) y t) = _
  rw [flagMap_chart hEval (fun _ => StdSimplex.barycenter) y t]
  change realizationChart (y.obj (Fin.last n.len)).label
    (flagPoint (fun _ => StdSimplex.barycenter) y t) = _
  rw [faceChart_natural f]
  congr 1
  unfold flagPoint
  rw [map_iConvexComb]
  congr 1
  funext i
  let hS : (x.obj i).down ≤ S :=
    (show x.obj i ≤ x.obj (Fin.last n.len) from leOfHom (x.map (homOfLE (Fin.le_last i))))
  change ((StdSimplex.barycenter (K := ℝ)).map (vertexFaceInclusion hS)).map (vertexFaceParam S) =
    StdSimplex.subBarycenter (x.obj i).down.val (x.obj i).down.property
  rw [← StdSimplex.map_comp]
  change (StdSimplex.barycenter (K := ℝ)).map (vertexFaceInclusion hS ≫ vertexFaceParam S) = _
  rw [vertexFaceInclusion_param, vertexFaceParam_barycenter]

private def fullSimplex (n : SimplexCategory) :
    P202.Cellular.AbstractSimplicialComplex (Fin (n.len + 1)) where
  simplices := {s | s.Nonempty}
  nonempty _ h := h
  face _ _ h := h

/-- Barycentric evaluation of all increasing flags of faces covers the
standard simplex. The flags can be recovered from nested weight supports. -/
private theorem exists_barycentricFlag (n : SimplexCategory) (t : Barycentric n) :
    ∃ (d : ℕ) (x : (nerve (ULift.{u} (VertexFace n))) _⦋d⦌) (s : Barycentric ⦋d⦌),
      s.iConvexComb (fun j => StdSimplex.subBarycenter (x.obj j).down.val (x.obj j).down.property) = t := by
  classical
  let K := fullSimplex n
  let top : K.Simplex := ⟨Finset.univ, Finset.univ_nonempty⟩
  obtain ⟨w, hw₀, hchain, hwt, _⟩ :=
    P202.Topology.barycentricEvalWeights_surjective K t.weights t.nonneg top
      (Finset.subset_univ _)
  have htotal : w.sum (fun _ r => r) = 1 := by
    rw [← P202.Topology.barycentricEvalWeights_total K, hwt]
    exact t.total
  have hn : w.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hz
    simp [hz] at htotal
  let p : StdSimplex ℝ K.Simplex :=
    ⟨w, hw₀, htotal⟩
  let d := w.support.card - 1
  let sz (j : w.support) : ℕ := j.val.val.card
  have hsz : Function.Injective sz := by
    intro j k h
    apply Subtype.ext
    apply Subtype.ext
    rcases hchain j.val j.property k.val k.property with h₁ | h₂
    · exact Finset.eq_of_subset_of_card_le h₁ h.ge
    · exact (Finset.eq_of_subset_of_card_le h₂ h.le).symm
  let supportOrder : LinearOrder w.support := LinearOrder.lift' sz hsz
  have hcard : Fintype.card w.support = d + 1 := by
    rw [Fintype.card_coe]
    have := hn.card_pos
    dsimp [d]
    omega
  let e : @OrderIso (Fin (d + 1)) w.support inferInstance supportOrder.toLE :=
    @Fintype.orderIsoFinOfCardEq w.support supportOrder inferInstance (d + 1) hcard
  let g (i : Fin (d + 1)) : K.Simplex := (e.toEquiv i).val
  have hg : Monotone g := by
    intro i j hij
    have hsz' : sz (e i) ≤ sz (e j) :=
      @OrderIso.monotone _ _ _ supportOrder.toPreorder e i j hij
    rcases hchain (e i).val (e i).property (e j).val (e j).property with h₁ | h₂
    · exact h₁
    · exact (Finset.eq_of_subset_of_card_le h₂ hsz').symm.subset
  let x : (nerve (ULift.{u} (VertexFace n))) _⦋d⦌ :=
    ((show Monotone (fun i : Fin (d + 1) => ULift.up.{u} (g i))
      from fun _ _ hij => hg hij).functor)
  have hcov : p ∈ Set.range (StdSimplex.map g) := (StdSimplex.mem_range_map_iff g p).mpr
    (fun k hk => by
      apply Finsupp.notMem_support_iff.mp
      intro h
      obtain ⟨i, hi⟩ := e.toEquiv.surjective ⟨k, h⟩
      exact hk ⟨i, congrArg Subtype.val hi⟩)
  obtain ⟨s, hs⟩ := hcov
  refine ⟨d, x, s, ?_⟩
  change s.iConvexComb (fun j => K.simplexBarycenter (g j)) = t
  calc
    _ = (s.map g).iConvexComb K.simplexBarycenter :=
      (iConvexComb_map s g K.simplexBarycenter).symm
    _ = p.iConvexComb K.simplexBarycenter := congrArg (fun b => b.iConvexComb K.simplexBarycenter) hs

    _ = t := by
      apply StdSimplex.ext
      exact (iConvexComb_weights p K.simplexBarycenter).trans hwt

open private Positive InteriorRepresentative InteriorRepresentative.mk interiorRealizationEquiv
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- A positively weighted flag maps to the interior of its largest simplex,
since the barycenter of that simplex occurs with positive weight. -/
theorem flagPoint_barycenter_positive {X : SSet.{u}} {n : SimplexCategory}
    (x : ComposableArrows (NondegenerateFace X) n.len) (t : Barycentric n) (ht : Positive t) :
    Positive (flagPoint (fun _ => StdSimplex.barycenter) x t) := by
  let a (j : Fin (n.len + 1)) : Barycentric (x.obj (Fin.last n.len)).shape :=
    (StdSimplex.barycenter (K := ℝ)).map (x.map (homOfLE (Fin.le_last j))).inclusion
  intro k
  change 0 < (t.iConvexComb a).weights k
  have he := congrArg (fun v : Fin ((x.obj (Fin.last n.len)).shape.len + 1) →₀ ℝ => v k)
    (iConvexComb_weights t a)
  rw [Finsupp.sum_apply] at he
  simp only [Finsupp.smul_apply, smul_eq_mul] at he
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at he
  rw [he]
  have hlast : a (Fin.last n.len) = StdSimplex.barycenter := by
    let F := x ⋙ shapeFunctor X
    have hi : (x.map (homOfLE (Fin.le_last (Fin.last n.len)))).inclusion = 𝟙 _ :=
      F.map_id (Fin.last n.len)
    change (StdSimplex.barycenter (K := ℝ)).map
      (x.map (homOfLE (Fin.le_last (Fin.last n.len)))).inclusion = _
    rw [hi]
    exact StdSimplex.map_id _
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun j : Fin (n.len + 1) => t.weights j * (a j).weights k)
    (fun j _ => mul_nonneg (t.nonneg j) ((a j).nonneg k)) (Finset.mem_univ (Fin.last n.len)))
  rw [hlast, StdSimplex.weights_barycenter_apply]
  exact mul_pos (ht _) (inv_pos.mpr (by positivity))

open PosetApproximationSpec (coordinates coordinates_chart coordinates_injective
  coordinates_support_chain exists_orderComplexHomeomorph orderComplex)

private abbrev LocalFlags (n : SimplexCategory) := nerve (ULift.{u} (VertexFace n))

private def localEvaluation (n : SimplexCategory) (z : realization.obj (LocalFlags.{u} n)) :
    Barycentric n :=
  (coordinates _ z).iConvexComb (fun s => StdSimplex.subBarycenter s.down.val s.down.property)

private theorem localEvaluation_chart (hChart : coordinates_chart.{u})
    {n k : SimplexCategory} (x : (LocalFlags.{u} n).obj (op k)) (t : Barycentric k) :
    localEvaluation n (realizationChart x t) =
      t.iConvexComb (fun j => StdSimplex.subBarycenter (x.obj j).down.val (x.obj j).down.property) := by
  change (coordinates _ (PosetApproximationSpec.chart x t)).iConvexComb _ = _
  rw [hChart x t, iConvexComb_map]

private theorem localEvaluation_bijective (hChart : coordinates_chart.{u})
    (hInj : coordinates_injective.{u}) (hChain : coordinates_support_chain.{u})
    (n : SimplexCategory) :
    Function.Bijective (localEvaluation.{u} n) := by
  constructor
  · intro z z' he
    let K := fullSimplex n
    let w (z : realization.obj (LocalFlags.{u} n)) : StdSimplex ℝ K.Simplex :=
      (coordinates _ z).map ULift.down
    have hw (z : realization.obj (LocalFlags.{u} n)) :
        ∀ s ∈ (w z).weights.support, ∀ t ∈ (w z).weights.support,
          s.val ⊆ t.val ∨ t.val ⊆ s.val := by
      have h (s : K.Simplex) (hs : s ∈ (w z).weights.support) :
          ULift.up.{u} s ∈ (coordinates _ z).weights.support := by
        have hmem := hs
        rw [show (w z).weights.support =
            (coordinates _ z).weights.support.image ULift.down from
          Finsupp.support_mapDomain_of_nonneg (coordinates _ z).nonneg ULift.down] at hmem
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hmem
        exact hv
      intro s hs t ht
      exact hChain z _ (h s hs) _ (h t ht)
    have hweight (z : realization.obj (LocalFlags.{u} n)) :
        P202.Topology.barycentricEvalWeights K (w z).weights =
          (localEvaluation n z).weights := by
      change P202.Topology.barycentricEvalWeights K (w z).weights =
        ((coordinates _ z).iConvexComb (K.simplexBarycenter ∘ ULift.down)).weights
      exact (iConvexComb_weights (w z) K.simplexBarycenter).symm.trans
        (congrArg StdSimplex.weights (iConvexComb_map (coordinates _ z) ULift.down
          K.simplexBarycenter))
    have hwEq : w z = w z' := by
      apply StdSimplex.ext
      apply P202.Topology.barycentricEvalWeights_injective_chains K _ _
        (w z).nonneg (w z').nonneg (hw z) (hw z')
      rw [hweight, hweight, he]
    apply hInj (ULift.{u} (VertexFace n))
    have hrecover (z : realization.obj (LocalFlags.{u} n)) :
        (w z).map ULift.up = coordinates _ z := by
      change ((coordinates _ z).map ULift.down).map ULift.up = coordinates _ z
      rw [← StdSimplex.map_comp]
      exact StdSimplex.map_id _
    rw [← hrecover z, ← hrecover z', hwEq]
  · intro t
    obtain ⟨d, x, s, h⟩ := exists_barycentricFlag.{u} n t
    exact ⟨realizationChart x s, (localEvaluation_chart hChart x s).trans h⟩

private def localHomeomorph (hChart : coordinates_chart.{u})
    (hInj : coordinates_injective.{u}) (hChain : coordinates_support_chain.{u})
    (hOrder : exists_orderComplexHomeomorph.{u}) (n : SimplexCategory) :
    realization.obj (LocalFlags.{u} n) ≃ₜ Barycentric n := by
  let P := ULift.{u} (VertexFace n)
  have hFinite : (orderComplex P).IsFinite := Set.toFinite _
  letI : CompactSpace (orderComplex P).Realization :=
    ⟨P202.Topology.finiteRealization_compact _ hFinite⟩
  let e := (hOrder P).choose
  letI : CompactSpace (realization.obj (LocalFlags.{u} n)) := e.symm.compactSpace
  let f := Equiv.ofBijective (localEvaluation n) (localEvaluation_bijective hChart hInj hChain n)
  have hcont : Continuous f := by
    change Continuous (localEvaluation n)
    apply (realizationChart_continuous_iff _ _).mpr
    intro k x
    simpa only [Function.comp_def, localEvaluation_chart hChart] using
      (continuous_iConvexComb_finite
        (fun j => StdSimplex.subBarycenter (x.obj j).down.val (x.obj j).down.property))
  letI : T2Space (Barycentric n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact hcont.homeoOfEquivCompactToT2

private theorem vertexFace_comparison (hEval : singularChartMapEvaluation.{u})
    (hChart : coordinates_chart.{u}) {X : SSet.{u}} (hX : HasNondegenerateFaces X)
    (a : NondegenerateFace X) (z : realization.obj (LocalFlags.{u} a.shape)) :
    barycentricMap X (realization.map (nerveVertexFaces hX a) z) =
      realizationChart a.label (localEvaluation a.shape z) := by
  obtain ⟨k, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq _ z
  change barycentricMap X (realization.map (nerveVertexFaces hX a) (realizationChart x t)) =
    realizationChart a.label (localEvaluation a.shape (realizationChart x t))
  rw [localEvaluation_chart hChart, barycentricMap_vertexFace_chart hEval hX]

private def imageFace {m n : SimplexCategory} (f : m ⟶ n) : VertexFace n :=
  ⟨Finset.univ.image f.toOrderHom, Finset.univ_nonempty.image _⟩

private theorem imageFace_range {m n : SimplexCategory} (f : m ⟶ n) :
    ((imageFace f).val : Set (Fin (n.len + 1))) = Set.range f.toOrderHom := by
  rw [show (imageFace f).val = Finset.univ.image f.toOrderHom from rfl,
    Finset.coe_image, Finset.coe_univ, Set.image_univ]

private theorem imageFace_subset {k m n : SimplexCategory} (f : k ⟶ m) (g : m ⟶ n) :
    imageFace (f ≫ g) ≤ imageFace g := by
  intro v hv
  change v ∈ ((imageFace (f ≫ g)).val : Set _) at hv
  change v ∈ ((imageFace g).val : Set _)
  rw [imageFace_range] at hv ⊢
  obtain ⟨i, rfl⟩ := hv
  exact ⟨f.toOrderHom i, rfl⟩

/-- An incidence into a fixed simplex is determined by its image, up to the
unique transport of the source face along equality of its shape and label. -/
private theorem incidence_eq_of_range {X : SSet.{u}} {a b c : NondegenerateFace X}
    (f : a ⟶ c) (g : b ⟶ c)
    (hr : Set.range f.inclusion.toOrderHom = Set.range g.inclusion.toOrderHom) :
    ∃ e : a = b, f = eqToHom e ≫ g := by
  obtain ⟨m, x, hx⟩ := a
  obtain ⟨n, y, hy⟩ := b
  have hf : Function.Injective f.inclusion.toOrderHom :=
    SimplexCategory.mono_iff_injective.mp f.mono_inclusion
  have hg : Function.Injective g.inclusion.toOrderHom :=
    SimplexCategory.mono_iff_injective.mp g.mono_inclusion
  have e : m = n := by
    let e₁ := Equiv.ofInjective f.inclusion.toOrderHom hf
    let e₂ := Equiv.ofInjective g.inclusion.toOrderHom hg
    have h := Fintype.card_congr
      (e₁.trans ((Equiv.cast (congrArg (fun s : Set _ => ↥s) hr)).trans e₂.symm))
    exact SimplexCategory.ext (by simpa using h)
  subst n
  have hfg : f.inclusion = g.inclusion := by
    apply SimplexCategory.Hom.ext
    exact DFunLike.ext'
      ((f.inclusion.toOrderHom.monotone.strictMono_of_injective hf).range_inj_of_wellFoundedLT
        (g.inclusion.toOrderHom.monotone.strictMono_of_injective hg) |>.mp hr)
  have hxy : x = y := f.label_eq.symm.trans (by rw [hfg]; exact g.label_eq)
  subst y
  exact ⟨rfl, by simpa using NondegenerateFace.Hom.ext hfg⟩

private def vertexFaceIncidence {X : SSet.{u}} (hX : HasNondegenerateFaces X)
    (a : NondegenerateFace X) (S : VertexFace a.shape) :
    (vertexFaceFunctor hX a).obj S ⟶ a :=
  ⟨vertexFaceParam S, vertexFaceParam_mono S, rfl⟩

private theorem vertexFaceIncidence_natural {X : SSet.{u}} (hX : HasNondegenerateFaces X)
    (a : NondegenerateFace X) {S T : VertexFace a.shape} (f : S ⟶ T) :
    (vertexFaceFunctor hX a).map f ≫ vertexFaceIncidence hX a T =
      vertexFaceIncidence hX a S :=
  NondegenerateFace.Hom.ext (vertexFaceInclusion_param (leOfHom f))

private theorem incidence_mono {X : SSet.{u}} {a b : NondegenerateFace X} (f : a ⟶ b) :
    Mono f := by
  constructor
  intro c g k h
  let : Mono f.inclusion := f.mono_inclusion
  apply NondegenerateFace.Hom.ext
  exact (cancel_mono f.inclusion).mp (congrArg NondegenerateFace.Hom.inclusion h)

set_option backward.isDefEq.respectTransparency false in
/-- A flag in the incidence category comes from the vertex subsets of its
final member, using the images of all the incoming operators. -/
private theorem flag_factors {X : SSet.{u}} (hX : HasNondegenerateFaces X)
    {n : SimplexCategory} (x : (nerve (NondegenerateFace X)).obj (op n)) :
    ∃ y : (LocalFlags.{u} (x.obj (Fin.last n.len)).shape).obj (op n),
      (nerveVertexFaces hX (x.obj (Fin.last n.len))).app (op n) y = x := by
  let a := x.obj (Fin.last n.len)
  let f (i : Fin (n.len + 1)) : x.obj i ⟶ a := x.map (homOfLE (Fin.le_last i))
  let S (i : Fin (n.len + 1)) : VertexFace a.shape := imageFace (f i).inclusion
  have hf {i j : Fin (n.len + 1)} (g : i ⟶ j) : x.map g ≫ f j = f i := by
    rw [← x.map_comp]
    rfl
  have hS : Monotone S := by
    intro i j hij
    change imageFace (f i).inclusion ≤ imageFace (f j).inclusion
    rw [← hf (homOfLE hij)]
    exact imageFace_subset _ _
  let y : (LocalFlags.{u} a.shape).obj (op n) :=
    (show Monotone (fun i => ULift.up.{u} (S i)) from hS).functor
  let v := y ⋙ liftedVertexFaceFunctor hX a
  let g (i : Fin (n.len + 1)) : v.obj i ⟶ a := vertexFaceIncidence hX a (S i)
  have hvg {i j : Fin (n.len + 1)} (k : i ⟶ j) : v.map k ≫ g j = g i :=
    vertexFaceIncidence_natural hX a (homOfLE (hS (leOfHom k)))
  have he (i : Fin (n.len + 1)) : ∃ e : x.obj i = v.obj i, f i = eqToHom e ≫ g i := by
    apply incidence_eq_of_range
    change Set.range (f i).inclusion.toOrderHom = Set.range (vertexFaceParam (S i)).toOrderHom
    rw [vertexFaceParam_range, imageFace_range]
  choose e he using he
  refine ⟨y, ?_⟩
  change v = x
  symm
  refine CategoryTheory.Functor.ext e ?_
  intro i j k
  let : Mono (f j) := incidence_mono _
  apply (cancel_mono (f j)).mp
  have hj : eqToHom (e j).symm ≫ f j = g j := by
    rw [he j]
    simp
  calc
    x.map k ≫ f j = f i := hf k
    _ = eqToHom (e i) ≫ g i := he i
    _ = (eqToHom (e i) ≫ (v.map k ≫ eqToHom (e j).symm)) ≫ f j := by
      simp only [Category.assoc]
      rw [hj, hvg k]

open private chart_fiber_interior from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem barycentricMap_chart (hEval : singularChartMapEvaluation.{u})
    {X : SSet.{u}} {n : SimplexCategory} (x : (nerve (NondegenerateFace X)).obj (op n))
    (t : Barycentric n) :
    barycentricMap X (realizationChart x t) =
      realizationChart (x.obj (Fin.last n.len)).label
        (flagPoint (fun _ => StdSimplex.barycenter) (n := n) x t) :=
  flagMap_chart hEval (fun _ => StdSimplex.barycenter) x t

private theorem barycentricMap_bijective (hEval : singularChartMapEvaluation.{u})
    (hChart : coordinates_chart.{u}) (hInj : coordinates_injective.{u})
    (hChain : coordinates_support_chain.{u}) (hOrder : exists_orderComplexHomeomorph.{u})
    (X : SSet.{u}) (hX : HasNondegenerateFaces X) :
    Function.Bijective (barycentricMap X) := by
  let L := localHomeomorph hChart hInj hChain hOrder
  let inverse (p : InteriorRepresentative X) : realization.obj (nerve (NondegenerateFace X)) := by
    obtain ⟨d, x, t, _⟩ := p
    let a : NondegenerateFace X := ⟨⦋d⦌, x.val, x.property⟩
    exact realization.map (nerveVertexFaces hX a) ((L a.shape).symm t)
  have hinv (p : InteriorRepresentative X) :
      barycentricMap X (inverse p) = interiorRealizationEquiv X p := by
    obtain ⟨d, x, t, ht⟩ := p
    let a : NondegenerateFace X := ⟨⦋d⦌, x.val, x.property⟩
    change barycentricMap X (realization.map (nerveVertexFaces hX a) ((L a.shape).symm t)) =
      realizationChart a.label t
    rw [vertexFace_comparison hEval hChart]
    exact congrArg (realizationChart a.label) ((L a.shape).apply_symm_apply t)
  refine ⟨?_, fun p => ⟨inverse ((interiorRealizationEquiv X).symm p),
    (hinv _).trans ((interiorRealizationEquiv X).apply_symm_apply p)⟩⟩
  apply Function.LeftInverse.injective (g := inverse ∘ (interiorRealizationEquiv X).symm)
  intro p
  obtain ⟨⟨n, x, t, ht⟩, rfl⟩ := (interiorRealizationEquiv (nerve (NondegenerateFace X))).surjective p
  let a := x.val.obj (Fin.last n)
  let w := flagPoint (fun _ => StdSimplex.barycenter) (n := ⦋n⦌) x.val t
  have hw : Positive w := flagPoint_barycenter_positive x.val t ht
  let q : InteriorRepresentative X :=
    InteriorRepresentative.mk a.shape.len ⟨a.label, a.nondegenerate⟩ w hw
  change inverse ((interiorRealizationEquiv X).symm (barycentricMap X (realizationChart x.val t))) =
    realizationChart x.val t
  rw [show barycentricMap X (realizationChart x.val t) = interiorRealizationEquiv X q from
    barycentricMap_chart hEval x.val t, Equiv.symm_apply_apply]
  obtain ⟨y, hy⟩ := flag_factors hX x.val
  let z : realization.obj (LocalFlags.{u} a.shape) := realizationChart y t
  have hz : realization.map (nerveVertexFaces hX a) z = realizationChart x.val t := by
    rw [show z = realizationChart y t from rfl, realizationChart_naturality, hy]
  have hloc : localEvaluation a.shape z = w := by
    apply chart_fiber_interior ⟨a.label, a.nondegenerate⟩ hw
    rw [← vertexFace_comparison hEval hChart hX a z, hz, barycentricMap_chart hEval]
  change realization.map (nerveVertexFaces hX a) ((L a.shape).symm w) = _
  rw [← hloc]
  exact (congrArg (realization.map (nerveVertexFaces hX a))
    ((L a.shape).symm_apply_apply z)).trans hz

/-- Barycentric evaluation gives a homeomorphism, using the continuous inverse
in each nondegenerate simplex and reduction of degenerate charts to those charts. -/
private def barycentricHomeomorph (hEval : singularChartMapEvaluation.{u})
    (hChart : coordinates_chart.{u}) (hInj : coordinates_injective.{u})
    (hChain : coordinates_support_chain.{u}) (hOrder : exists_orderComplexHomeomorph.{u})
    (X : SSet.{u}) (hX : HasNondegenerateFaces X) :
    realization.obj (nerve (NondegenerateFace X)) ≃ₜ realization.obj X := by
  let e := Equiv.ofBijective (barycentricMap X)
    (barycentricMap_bijective hEval hChart hInj hChain hOrder X hX)
  refine ⟨e, (barycentricMap X).continuous, ?_⟩
  apply (realizationChart_continuous_iff X _).mpr
  rintro ⟨n⟩ x
  obtain ⟨m, f, _, a, rfl⟩ := X.exists_nonDegenerate x
  let A : NondegenerateFace X := ⟨⦋m⦌, a.val, a.property⟩
  let L := localHomeomorph hChart hInj hChain hOrder A.shape
  have he : e.symm ∘ realizationChart (X.map f.op a.val) =
      (realization.map (nerveVertexFaces hX A)) ∘ L.symm ∘ StdSimplex.map f := by
    funext t
    apply e.injective
    change e (e.symm (realizationChart (X.map f.op a.val) t)) =
      barycentricMap X (realization.map (nerveVertexFaces hX A) (L.symm (t.map f)))
    rw [Equiv.apply_symm_apply, realizationChart_map, vertexFace_comparison hEval hChart]
    exact congrArg (realizationChart A.label) (L.apply_symm_apply (t.map f)).symm
  change Continuous (e.symm ∘ realizationChart (X.map f.op a.val))
  rw [he]
  exact (realization.map (nerveVertexFaces hX A)).hom.continuous.comp
    (L.symm.continuous.comp (StdSimplex.continuous_map ℝ f))

/-- The subdivision comparison conditional on the frozen upstream interfaces. -/
theorem exists_lastVertex_homeomorph_conditional
    (_existsOfSimplex : FatProjectionSpec.existsOfSimplexOfNondegenerate.{u})
    (_ofSimplex : FatProjectionSpec.ofSimplexNondegenerate.{u})
    (_restrict : FatProjectionSpec.restrictNondegenerate.{u})
    (hEval : FatProjectionSpec.singularChartMapEvaluation.{u})
    (_lift : FatProjectionSpec.sphereHomotopyLift.{u})
    (_counit : FatProjectionSpec.singularCounitSimplexMap.{u})
    (hChart : PosetApproximationSpec.coordinates_chart.{u})
    (hInj : PosetApproximationSpec.coordinates_injective.{u})
    (hChain : PosetApproximationSpec.coordinates_support_chain.{u})
    (hOrder : PosetApproximationSpec.exists_orderComplexHomeomorph.{u})
    (_approx : PosetApproximationSpec.sphere_simplicial_approximation.{u})
    (_boundary : PosetApproximationSpec.exists_realizedBoundaryHomeomorph.{u}) :
    FaceSubdivisionSpec.subdivision.{u} := by
  intro X hX
  exact ⟨lastVertex X, barycentricHomeomorph hEval hChart hInj hChain hOrder X hX,
    barycentricMap_homotopic X hEval⟩
end KTheoryFoundations.Topology.FaceSubdivision

universe v8_closure_2dfdd5f6a97ce944_u0
theorem _root_.«KTheoryFoundations».«Topology».«FaceSubdivision».«exists_lastVertex_homeomorph» : _root_.«KTheoryFoundations».«FaceSubdivisionSpec».«subdivision».{v8_closure_2dfdd5f6a97ce944_u0} :=
  @_root_.«KTheoryFoundations».«Topology».«FaceSubdivision».«exists_lastVertex_homeomorph_conditional».{v8_closure_2dfdd5f6a97ce944_u0} (@_root_.«KTheoryFoundations».«Topology».«FatRealization».«exists_ofSimplex_of_nondegenerate».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«FatRealization».«ofSimplex_nondegenerate».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«FatRealization».«restrict_nondegenerate».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«FatRealization».«singularChartMap_evaluation».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«FatRealization».«sphere_homotopy_lift».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«singularCounit_simplexMap».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«PosetRealization».«coordinates_chart».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«PosetRealization».«coordinates_injective».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«PosetRealization».«coordinates_support_chain».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«PosetRealization».«exists_orderComplexHomeomorph».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«PosetRealization».«sphere_simplicial_approximation».{v8_closure_2dfdd5f6a97ce944_u0}) (@_root_.«KTheoryFoundations».«Topology».«exists_realizedBoundaryHomeomorph».{v8_closure_2dfdd5f6a97ce944_u0})
