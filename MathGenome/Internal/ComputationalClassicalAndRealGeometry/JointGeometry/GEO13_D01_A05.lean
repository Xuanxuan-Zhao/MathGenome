import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ProjectorModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_LabeledUnion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Triangular
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A07
namespace JointGeometry.Bordism

set_option linter.style.haveILetI false

open JointGeometry.Triangular.Specs (AllowedPartition GeneratorFamily HasTopNumbers partitionProduct)
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece sumValue emptyValue)

private theorem partition_basis
    (dimension : Specs.Expected.dimensionSeries)
    (P : GeneratorFamily) (hP : HasTopNumbers P) (d : ℕ)
    [Fintype (AllowedPartition d)] :
    ∃ (A : AllowedPartition d → Representative d) (b : Module.Basis (AllowedPartition d) (ZMod 2) (N d)),
      (∀ mu, Nonempty ((onePiece (partitionProduct P mu).atlas).Diffeomorph (A mu).manifold)) ∧
      ∀ mu, b mu = classOf (A mu) := by
  obtain ⟨A, hA, hi⟩ := JointGeometry.Triangular.independentInBordism P hP d
  letI := bordismAddCommGroup d
  letI := bordismModule d
  letI : FiniteDimensional (ZMod 2) (N d) := dimension.1 d
  have hc : Fintype.card (AllowedPartition d) = Module.finrank (ZMod 2) (N d) :=
    Nat.card_eq_fintype_card.symm.trans (dimension.2.2.1 d).symm
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun mu => classOf (A mu))
    hi hc
  exact ⟨A, b, hA, fun mu => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) mu⟩

open _root_.Specs.JointGeometry.RealAffine
open _root_.Specs.JointGeometry.LabeledUnion (euclidean)
open _root_.Specs.JointGeometry.ChartSmooth (IsGraphSmooth)
open JointGeometry.Nash (IsEmbeddedAnalyticManifoldOfDim)
open JointGeometry.Smooth (Manifold IsClosedManifold)
open SmoothManifolds (intrinsicBoundary_euclidean)
open scoped ContDiff

open private graphManifold graphManifold_hasGraph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth
open private finiteDiffeomorph_trans finiteDiffeomorph_symm from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private def HasAlgebraicRepresentative {d : ℕ} (c : N d) : Prop :=
  ∃ (n : ℕ) (X : Set (Point n)),
    IsCompact X ∧ isAlgebraic X ∧ isNonsingular X ∧
    IsEmbeddedAnalyticManifoldOfDim (euclidean X) d ∧
    ∃ (S : Manifold d .euclidean (euclidean X)) (hS : IsClosedManifold S),
      IsGraphSmooth S ∧ closedClass S hS = c

private theorem empty_algebraicRepresentative (d : ℕ) :
    HasAlgebraicRepresentative (0 : N d) := by
  let X : Set (Point 0) := ∅
  letI : IsEmpty (euclidean X) := ⟨fun x => x.property⟩
  have hM : IsEmbeddedAnalyticManifoldOfDim (euclidean X) d := fun x => isEmptyElim x
  let S := graphManifold hM
  have hS : IsClosedManifold S := ⟨inferInstance, intrinsicBoundary_euclidean _⟩
  refine ⟨0, X, isCompact_empty, ?_, fun x => False.elim x.property,
    hM, S, hS, graphManifold_hasGraph hM, ?_⟩
  · refine ⟨{1}, ?_⟩
    ext x
    simp [X, zeroLocus]
  · letI := emptyManifold d
    letI : IsEmpty (onePiece S).Carrier := ⟨fun x => isEmptyElim (show euclidean X from x.2)⟩
    let e : (onePiece S).Diffeomorph (emptyValue d).manifold :=
      ⟨Equiv.equivOfIsEmpty _ _, fun _ x => isEmptyElim (show euclidean X from x), fun i _ => i.elim0⟩
    exact (closedClass_eq_classOf hS e).trans (classOf_empty d)

open JointGeometry.Smooth (Diffeomorph)
open JointGeometry.Triangular.Specs (ClosedManifold)

private def onePieceCongr {d : ℕ} {M T : Type} [TopologicalSpace M] [TopologicalSpace T]
    {S : Manifold d .euclidean M} {R : Manifold d .euclidean T} (e : Diffeomorph S R) :
    (onePiece S).Diffeomorph (onePiece R) := by
  refine ⟨Equiv.sigmaCongrRight (fun _ : Fin 1 => e.toEquiv), ?_, ?_⟩
  · intro i x
    exact ⟨i, e.toEquiv, e.contDiff_toFun x, Filter.EventuallyEq.rfl⟩
  · intro i x
    exact ⟨i, e.toEquiv.symm, e.contDiff_invFun x, Filter.EventuallyEq.rfl⟩

private theorem class_of_model {d : ℕ} {A : Representative d}
    (P : ClosedManifold d)
    (hA : Nonempty ((onePiece P.atlas).Diffeomorph A.manifold))
    {n : ℕ} (X : Set (Point n)) (hX : IsCompact X) (hAlg : isAlgebraic X)
    (hReg : isNonsingular X) (hM : IsEmbeddedAnalyticManifoldOfDim (euclidean X) d)
    (S : Manifold d .euclidean (euclidean X)) (hS : IsGraphSmooth S)
    (e : Diffeomorph P.atlas S) :
    HasAlgebraicRepresentative (classOf A) := by
  haveI : CompactSpace (euclidean X) := isCompact_iff_compactSpace.mp
    ((JointGeometry.Nash.coordinates n).toHomeomorph.isCompact_preimage.mpr hX)
  have hc : IsClosedManifold S := ⟨inferInstance, intrinsicBoundary_euclidean _⟩
  obtain ⟨f⟩ := hA
  exact ⟨n, X, hX, hAlg, hReg, hM, S, hc, hS, closedClass_eq_classOf hc
    (finiteDiffeomorph_trans (finiteDiffeomorph_symm (onePieceCongr e)) f)⟩

private theorem algebraicRepresentative_of_basis {d : ℕ} {ι : Type} [Fintype ι]
    (b : Module.Basis ι (ZMod 2) (N d))
    (hmodel : ∀ i, HasAlgebraicRepresentative (b i))
    (hadd : ∀ (x y : N d), HasAlgebraicRepresentative x → HasAlgebraicRepresentative y →
      HasAlgebraicRepresentative (x + y))
    (c : N d) : HasAlgebraicRepresentative c := by
  classical
  have hterm (i : ι) : HasAlgebraicRepresentative ((b.repr c) i • b i) := by
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz ((b.repr c) i) with h | h
    · simpa [h] using empty_algebraicRepresentative d
    · simpa [h] using hmodel i
  rw [← b.sum_repr c]
  exact Finset.induction_on (s := Finset.univ)
    (motive := fun s => HasAlgebraicRepresentative (∑ i ∈ s, (b.repr c) i • b i))
    (by simpa using empty_algebraicRepresentative d)
    (fun i s hi ih => by rw [Finset.sum_insert hi]; exact hadd _ _ (hterm i) ih)

private def HasAlgebraicModel {d : ℕ} (P : ClosedManifold d) : Prop :=
  ∃ (n : ℕ) (X : Set (Point n)),
    IsCompact X ∧ isAlgebraic X ∧ isNonsingular X ∧
    IsEmbeddedAnalyticManifoldOfDim (euclidean X) d ∧
    ∃ S : Manifold d .euclidean (euclidean X),
      IsGraphSmooth S ∧ Nonempty (Diffeomorph P.atlas S)

open _root_.Specs.JointGeometry.ProjectorModels
open SmoothManifolds.Projective (projectiveManifold)
open SmoothManifolds.ProjectiveData (RealProjectiveSpace)
open SmoothManifolds.AtlasData (maximalExtension)
open SmoothManifolds (manifoldContDiffAt_comp)
open private model_embedded from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ProjectorModels

private theorem projective_hasAlgebraicModel (d : ℕ)
    (h : IsClosedManifold (projectiveManifold d)) :
    HasAlgebraicModel ⟨RealProjectiveSpace d, inferInstance, projectiveManifold d, h⟩ := by
  obtain ⟨P, S, hP, hS, e, _⟩ := JointGeometry.ProjectorModels.projective_smooth_model d
  obtain ⟨hc, ha, hr, hd⟩ := JointGeometry.ProjectorModels.algebraicModels.1 d
  have hh : P.smoothStructure.val = (projectiveManifold d).smoothStructure.val := hP
  refine ⟨_, projectorSet d, hc, ha, hr, model_embedded ha (fun x => ⟨hd x, hr x⟩),
    S, hS, ⟨?_⟩⟩
  exact ⟨e.toEquiv, hh ▸ e.contDiff_toFun, hh ▸ e.contDiff_invFun⟩

open JointGeometry.Triangular.Specs (binaryProduct binaryProduct_atlas productCoordinates)
open _root_.Specs.JointGeometry.LabeledUnion (product)
open private cartesian_graphs from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth
open private product_projections_smooth pair_smooth from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

private theorem product_hasAlgebraicModel {d e : ℕ} (P : ClosedManifold d) (Q : ClosedManifold e)
    (hP : HasAlgebraicModel P) (hQ : HasAlgebraicModel Q) :
    HasAlgebraicModel (binaryProduct P Q) := by
  obtain ⟨n, X, _, hX, hXr, hXM, S, hS, ⟨f⟩⟩ := hP
  obtain ⟨m, Y, _, hY, hYr, hYM, T, hT, ⟨g⟩⟩ := hQ
  let C := productCoordinates d e
  let B := (binaryProduct P Q).atlas
  obtain ⟨U, hU, _, R, hR, a, _⟩ := JointGeometry.ChartSmooth.productSmooth S T C hS hT hXM hYM
  obtain ⟨h₁, h₂⟩ := product_projections_smooth P.atlas Q.atlas C B (binaryProduct_atlas P Q)
  obtain ⟨h₃, h₄⟩ := product_projections_smooth S T C U hU
  let u : Diffeomorph B U :=
    ⟨Equiv.prodCongr f.toEquiv g.toEquiv,
      pair_smooth S T B C U hU _ _
        (fun x => manifoldContDiffAt_comp P.atlas.smoothStructure.property.1.1 (h₁ x) (f.contDiff_toFun x.1))
        (fun x => manifoldContDiffAt_comp Q.atlas.smoothStructure.property.1.1 (h₂ x) (g.contDiff_toFun x.2)),
      pair_smooth P.atlas Q.atlas U C B (binaryProduct_atlas P Q) _ _
        (fun x => manifoldContDiffAt_comp S.smoothStructure.property.1.1 (h₃ x) (f.contDiff_invFun x.1))
        (fun x => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (h₄ x) (g.contDiff_invFun x.2))⟩
  let v : Diffeomorph B R :=
    ⟨u.toEquiv.trans a.toEquiv,
      fun x => manifoldContDiffAt_comp U.smoothStructure.property.1.1
        (u.contDiff_toFun x) (a.contDiff_toFun (u.toEquiv x)),
      fun x => manifoldContDiffAt_comp U.smoothStructure.property.1.1
        (a.contDiff_invFun x) (u.contDiff_invFun (a.toEquiv.symm x))⟩
  obtain ⟨ha, hr, _, _⟩ := JointGeometry.LabeledUnion.cartesianProduct X Y hX hY hXr hYr
  haveI := (binaryProduct P Q).closed.1
  have hc : IsCompact (product X Y) :=
    (JointGeometry.Nash.coordinates (n + m)).toHomeomorph.isCompact_preimage.mp
      (isCompact_iff_compactSpace.mpr v.toHomeomorph.compactSpace)
  exact ⟨_, product X Y, hc, ha, hr, cartesian_graphs hXM hYM,
    R, hR, ⟨v⟩⟩

open JointGeometry.Triangular.Specs (point listProduct)
open _root_.Specs.JointGeometry.GEO13 (bordismParts)
open SmoothManifolds.ProjectiveData (projectiveProjection)
open SmoothManifolds.SphereTorus (sphereBase)

private theorem smooth_of_subsingleton {d e : ℕ} {M T : Type}
    [TopologicalSpace M] [TopologicalSpace T] [Subsingleton T]
    (S : Manifold d .euclidean M) (R : Manifold e .euclidean T) (f : M → T) :
    JointGeometry.Smooth.IsSmoothMap S R f := by
  intro x
  have hf : f = fun _ => f x := funext (fun _ => Subsingleton.elim _ _)
  rw [hf]
  refine ⟨continuousAt_const, ?_⟩
  intro u hu v hv hx hy
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => (v (f x)).val,
    contDiff_const.contDiffOn, Filter.EventuallyEq.rfl⟩

private theorem point_hasAlgebraicModel : HasAlgebraicModel point := by
  obtain ⟨_, S, _, hS, f, _⟩ := JointGeometry.ProjectorModels.projective_smooth_model 0
  obtain ⟨hc, ha, hr, hd⟩ := JointGeometry.ProjectorModels.algebraicModels.1 0
  letI : Subsingleton point.Carrier := ⟨fun x y => by
    exact funext (fun i : Fin 0 => i.elim0)
    ⟩
  letI : Nonempty point.Carrier := ⟨(0 : SmoothManifolds.ModelData.Euclidean 0)⟩
  letI : Nonempty (euclidean (projectorSet 0)) := ⟨f.toEquiv (projectiveProjection (sphereBase 0))⟩
  letI : Subsingleton (euclidean (projectorSet 0)) := ⟨fun x y => by
    have hone (z : euclidean (projectorSet 0)) :
        JointGeometry.Nash.coordinates (size 0) z.val 0 = 1 := by
      have hz := z.property.2.2
      change (∑ i : Fin 1, JointGeometry.Nash.coordinates 1 z.val
        (finProdFinEquiv (i, i))) = 1 at hz
      rw [Fin.sum_univ_one] at hz
      exact hz
    apply Subtype.ext
    apply (JointGeometry.Nash.coordinates (size 0)).injective
    funext i
    have hi : i = 0 := Fin.eq_zero i
    simpa only [hi] using (hone x).trans (hone y).symm⟩
  let g : point.Carrier ≃ euclidean (projectorSet 0) :=
    Equiv.ofBijective (fun _ => Classical.choice inferInstance) ⟨
      fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨(0 : SmoothManifolds.ModelData.Euclidean 0), Subsingleton.elim _ _⟩⟩
  exact ⟨_, projectorSet 0, hc, ha, hr, model_embedded ha (fun x => ⟨hd x, hr x⟩),
    S, hS, ⟨⟨g, smooth_of_subsingleton point.atlas S g,
      smooth_of_subsingleton S point.atlas g.symm⟩⟩⟩

private theorem listProduct_hasAlgebraicModel (P : GeneratorFamily)
    (hP : ∀ e he, HasAlgebraicModel (P e he)) :
    ∀ (l : List ℕ) (h : ∀ e ∈ l, e ∈ bordismParts),
      HasAlgebraicModel (listProduct P l h)
  | [], _ => point_hasAlgebraicModel
  | [a], h => by
    simpa only [listProduct, List.sum_cons, List.sum_nil, Nat.add_zero, id_eq] using hP a (h a (by simp))
  | a :: b :: l, h => by
    change HasAlgebraicModel (binaryProduct (P a (h a (by simp)))
      (listProduct P (b :: l) (fun e he => h e (List.mem_cons_of_mem _ he))))
    exact product_hasAlgebraicModel _ _ (hP a _) (listProduct_hasAlgebraicModel P hP _ _)

private theorem cast_hasAlgebraicModel {d e : ℕ} (h : d = e) (P : ClosedManifold d)
    (hP : HasAlgebraicModel P) : HasAlgebraicModel (h ▸ P) := by
  subst e
  exact hP

private theorem partitionProduct_hasAlgebraicModel (P : GeneratorFamily)
    (hP : ∀ e he, HasAlgebraicModel (P e he)) {d : ℕ} (mu : AllowedPartition d) :
    HasAlgebraicModel (partitionProduct P mu) := by
  unfold partitionProduct
  exact cast_hasAlgebraicModel _ _ (listProduct_hasAlgebraicModel P hP _ _)

open JointGeometry.Nash (Euclidean AnalyticGraphChart)
open Set

private noncomputable abbrev blockSplit (n m : ℕ) :
    Euclidean (n + m) ≃L[ℝ] (Euclidean n × Euclidean m) :=
  EuclideanSpace.finAddEquivProd

/-- Extend a graph chart after adjoining a constant block, in an open region
where the selected sheet is the entire locus. -/
private noncomputable def constantBlockChart {n m d k : ℕ} {M : Set (Euclidean n)}
    {Y : Set (Euclidean (n + m))} (c : AnalyticGraphChart M d k)
    (b : Euclidean m) {W : Set (Euclidean m)} (hW : IsOpen W) (hb : b ∈ W)
    (hY : ∀ z, (blockSplit n m z).2 ∈ W →
      (z ∈ Y ↔ (blockSplit n m z).1 ∈ M ∧ (blockSplit n m z).2 = b)) :
    AnalyticGraphChart Y d (k + m) where
  split := (blockSplit n m).trans
    ((c.split.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
        ((ContinuousLinearEquiv.refl ℝ _).prodCongr (blockSplit k m).symm)))
  ambient := (blockSplit n m) ⁻¹' (c.ambient ×ˢ W)
  isOpen_ambient := (c.isOpen_ambient.prod hW).preimage (blockSplit n m).continuous
  base := c.base
  isOpen_base := c.isOpen_base
  height := fun a => (blockSplit k m).symm (c.height a, b)
  analytic_height := fun a ha =>
    ((blockSplit k m).symm.toContinuousLinearMap.analyticAt _).comp
      ((c.analytic_height a ha).prod analyticAt_const)
  eq_graph := by
    have he (a : Euclidean d) :
        ((blockSplit n m).trans
          ((c.split.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
            ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
              ((ContinuousLinearEquiv.refl ℝ _).prodCongr (blockSplit k m).symm)))).symm
          (a, (blockSplit k m).symm (c.height a, b)) =
        (blockSplit n m).symm (c.split.symm (a, c.height a), b) := by
      simp
    simp only [he]
    ext z
    constructor
    · rintro ⟨hz, hzU, hzW⟩
      obtain ⟨hzM, hzB⟩ := (hY z hzW).mp hz
      have hh : (blockSplit n m z).1 ∈ M ∩ c.ambient := ⟨hzM, hzU⟩
      rw [c.eq_graph] at hh
      obtain ⟨a, ha, hzA⟩ := hh
      refine ⟨a, ha, (blockSplit n m).injective ?_⟩
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext hzA hzB.symm
    · rintro ⟨a, ha, rfl⟩
      have hz : c.split.symm (a, c.height a) ∈ M ∩ c.ambient := by
        rw [c.eq_graph]
        exact ⟨a, ha, rfl⟩
      refine ⟨(hY _ (by simpa using hb)).mpr (by simpa using hz.1), ?_⟩
      change blockSplit n m ((blockSplit n m).symm _) ∈ c.ambient ×ˢ W
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hz.2, hb⟩

open JointGeometry.Nash (coordinates IsEmbeddedAnalyticManifold)
open _root_.Specs.JointGeometry.LabeledUnion (graph padding slice labeledUnion)
open private coordinates_split_left coordinates_split_right from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private theorem constantGraph_mem {n m : ℕ} (X : Set (Point n)) (b : Point m)
    (z : Euclidean (n + m)) :
    z ∈ euclidean (graph X (fun i => MvPolynomial.C (b i)) (fun _ => 1)) ↔
      (blockSplit n m z).1 ∈ euclidean X ∧ (blockSplit n m z).2 = (coordinates m).symm b := by
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · intro ⟨hx, he⟩
    refine ⟨hx, (coordinates m).injective ?_⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    simpa only [coordinates_split_right, _root_.Specs.JointGeometry.LabeledUnion.right, Function.comp_apply, MvPolynomial.eval_C, map_one, div_one] using he i
  · intro ⟨hx, he⟩
    refine ⟨hx, fun i => ?_⟩
    have hh := congrArg (fun y => coordinates m y i) he
    simpa only [coordinates_split_right, ContinuousLinearEquiv.apply_symm_apply,
      _root_.Specs.JointGeometry.LabeledUnion.right, Function.comp_apply, MvPolynomial.eval_C, map_one, div_one] using hh

private theorem padding_embedded {n d : ℕ} (X : Set (Point n)) (k : ℕ)
    (hM : IsEmbeddedAnalyticManifoldOfDim (euclidean X) d) :
    IsEmbeddedAnalyticManifoldOfDim (euclidean (padding X k)) d := by
  have hh z :
      z ∈ euclidean (padding X k) ↔
      (blockSplit n k z).1 ∈ euclidean X ∧ (blockSplit n k z).2 = 0 := by
    simpa only [padding, Pi.zero_apply, map_zero] using constantGraph_mem X (0 : Point k) z
  intro z
  obtain ⟨l, c, hc⟩ := hM ⟨(blockSplit n k z.val).1, ((hh _).mp z.property).1⟩
  exact ⟨l+k, constantBlockChart c 0 isOpen_univ (mem_univ _) (fun w _ => hh w),
    ⟨hc, mem_univ _⟩⟩

open SmoothManifolds (manifoldContDiffAt_iff_oneChart)
open Filter

private noncomputable def blockInclusion {n m : ℕ} {M : Set (Euclidean n)} {Y : Set (Euclidean (n+m))}
    (b : Euclidean m) (h : ∀ x ∈ M, (blockSplit n m).symm (x,b) ∈ Y) (x : M) : Y :=
  ⟨(blockSplit n m).symm (x.val,b), h _ x.property⟩

private theorem blockInclusion_smooth {n m d : ℕ}
    {M : Set (Euclidean n)} {Y : Set (Euclidean (n+m))}
    (S : Manifold d .euclidean M) (R : Manifold d .euclidean Y)
    (hS : IsGraphSmooth S) (hR : IsGraphSmooth R)
    (hM : IsEmbeddedAnalyticManifoldOfDim M d)
    (b : Euclidean m) {W : Set (Euclidean m)} (hW : IsOpen W) (hb : b ∈ W)
    (hY : ∀ z, (blockSplit n m z).2 ∈ W →
      (z ∈ Y ↔ (blockSplit n m z).1 ∈ M ∧ (blockSplit n m z).2 = b))
    (h : ∀ x ∈ M, (blockSplit n m).symm (x,b) ∈ Y) :
    JointGeometry.Smooth.IsSmoothMap S R (blockInclusion b h) := by
  intro x
  obtain ⟨k, c, hc⟩ := hM x
  let t := constantBlockChart c b hW hb hY
  have hbase : c.base.Nonempty := by
    have hh : x.val ∈ M ∩ c.ambient := ⟨x.property, hc⟩
    rw [c.eq_graph] at hh
    obtain ⟨a, ha, _⟩ := hh
    exact ⟨a, ha⟩
  obtain ⟨e, he, hec⟩ := hS c hbase
  obtain ⟨f, hf, hft⟩ := hR t hbase
  let E := blockInclusion b h
  have hE : Continuous E :=
    ((blockSplit n m).symm.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  have hE_ambient (y : M) (hy : y.val ∈ c.ambient) : (E y).val ∈ t.ambient := by
    change blockSplit n m ((blockSplit n m).symm (y.val,b)) ∈ c.ambient ×ˢ W
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hy, hb⟩
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
    R.smoothStructure.property.1 E x).mpr
  refine ⟨hE.continuousAt, e, he, f, hf, hec.1.symm ▸ hc, hft.1.symm ▸ hE_ambient x hc, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
  filter_upwards [(c.isOpen_ambient.preimage continuous_subtype_val).mem_nhds hc] with y hy
  rw [id_eq, hec.2.2.1 y (hec.1.symm ▸ hy), hft.2.2.1 (E y) (hft.1.symm ▸ hE_ambient y hy)]
  congr 1
  change _ = (c.split (blockSplit n m ((blockSplit n m).symm (y.val,b))).1).1
  rw [ContinuousLinearEquiv.apply_symm_apply]

private theorem blockProjection_local_smooth {n m d : ℕ}
    {M : Set (Euclidean n)} {Y : Set (Euclidean (n+m))}
    (S : Manifold d .euclidean M) (R : Manifold d .euclidean Y)
    (hS : IsGraphSmooth S) (hR : IsGraphSmooth R)
    (hM : IsEmbeddedAnalyticManifoldOfDim M d)
    (b : Euclidean m) {W : Set (Euclidean m)} (hW : IsOpen W) (hb : b ∈ W)
    (hY : ∀ z, (blockSplit n m z).2 ∈ W →
      (z ∈ Y ↔ (blockSplit n m z).1 ∈ M ∧ (blockSplit n m z).2 = b))
    (x : Y) (hx : (blockSplit n m x.val).2 ∈ W) (g : Y → M)
    (hg : ∀ y : Y, (blockSplit n m y.val).2 ∈ W → (g y).val = (blockSplit n m y.val).1) :
    SmoothManifolds.MapData.ManifoldContDiffAt ⊤ R.smoothStructure.val S.smoothStructure.val g x := by
  obtain ⟨k, c, hc⟩ := hM (g x)
  let t := constantBlockChart c b hW hb hY
  have hbase : c.base.Nonempty := by
    have hh : (g x).val ∈ M ∩ c.ambient := ⟨(g x).property, hc⟩
    rw [c.eq_graph] at hh
    obtain ⟨a, ha, _⟩ := hh
    exact ⟨a, ha⟩
  obtain ⟨e, he, hec⟩ := hS c hbase
  obtain ⟨f, hf, hft⟩ := hR t hbase
  have hx' : x.val ∈ t.ambient := ⟨hg x hx ▸ hc, hx⟩
  have ht : ∀ᶠ y : Y in nhds x, y.val ∈ t.ambient :=
    (t.isOpen_ambient.preimage continuous_subtype_val).mem_nhds hx'
  have hc' : ContinuousAt g x := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    have hp : ContinuousAt (fun y : Y => (blockSplit n m y.val).1) x :=
      (continuous_fst.comp ((blockSplit n m).continuous.comp continuous_subtype_val)).continuousAt
    exact hp.congr (ht.mono fun y hy => (hg y hy.2).symm)
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ R.smoothStructure.property.1
    S.smoothStructure.property.1 g x).mpr
  refine ⟨hc', f, hf, e, he, hft.1.symm ▸ hx', hec.1.symm ▸ hc, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
  filter_upwards [ht] with y hy
  have hy' : (g y).val ∈ c.ambient := (hg y hy.2).symm ▸ hy.1
  rw [id_eq, hft.2.2.1 y (hft.1.symm ▸ hy), hec.2.2.1 (g y) (hec.1.symm ▸ hy')]
  congr 1
  change (c.split (blockSplit n m y.val).1).1 = (c.split (g y).val).1
  rw [hg y hy.2]

open JointGeometry.Smooth (FiniteManifold)

private def labeledManifold {n d k : ℕ} (X : Fin k → Set (Point n))
    (S : ∀ i, Manifold d .euclidean (euclidean (X i))) : FiniteManifold where
  count := k
  Piece i := euclidean (X i)
  topology _ := inferInstance
  dim _ := d
  kind _ := .euclidean
  atlas := S

private theorem labeled_graph_model {n d k : ℕ} (X : Fin k → Set (Point n))
    (a : Fin k → ℝ) (ha : Function.Injective a)
    (S : ∀ i, Manifold d .euclidean (euclidean (X i))) (hS : ∀ i, IsGraphSmooth (S i))
    (hX : ∀ i, IsEmbeddedAnalyticManifoldOfDim (euclidean (X i)) d) :
    let Y := euclidean (labeledUnion X a)
    IsEmbeddedAnalyticManifoldOfDim Y d ∧
      ∃ R : Manifold d .euclidean Y, IsGraphSmooth R ∧
        Nonempty ((labeledManifold X S).Diffeomorph (onePiece R)) := by
  classical
  dsimp only
  let Y := euclidean (labeledUnion X a)
  let b (j : Fin k) : Euclidean 1 := (coordinates 1).symm (fun _ => a j)
  have hb : Function.Injective b := by
    intro j l h
    apply ha
    simpa only [b, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (fun t => coordinates 1 t 0) h
  have hj (j : Fin k) (w : Euclidean (n + 1)) :
      w ∈ euclidean (slice (X j) (a j)) ↔
      (blockSplit n 1 w).1 ∈ euclidean (X j) ∧ (blockSplit n 1 w).2 = b j :=
    constantGraph_mem (X j) (fun _ => a j) w
  let W (i : Fin k) : Set (Euclidean 1) := ⋂ j : {j // j ≠ i}, {b j.val}ᶜ
  have hW i : IsOpen (W i) := isOpen_iInter_of_finite fun _ => isClosed_singleton.isOpen_compl
  have hbi i : b i ∈ W i := mem_iInter.mpr fun j he => j.property (hb he).symm
  have hY i (w : Euclidean (n + 1)) (hw : (blockSplit n 1 w).2 ∈ W i) :
      w ∈ Y ↔ (blockSplit n 1 w).1 ∈ euclidean (X i) ∧ (blockSplit n 1 w).2 = b i := by
    change coordinates (n + 1) w ∈ ⋃ j, slice (X j) (a j) ↔ _
    rw [mem_iUnion]
    refine ⟨?_, fun h => ⟨i, (hj i w).mpr h⟩⟩
    rintro ⟨j, hj'⟩
    have hij : j = i := by
      by_contra hne
      exact mem_iInter.mp hw ⟨j, hne⟩ ((hj j w).mp hj').2
    subst j
    exact (hj i w).mp hj'
  have hMY : IsEmbeddedAnalyticManifoldOfDim Y d := by
    intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    obtain ⟨l, c, hc⟩ := hX i ⟨(blockSplit n 1 z.val).1, ((hj i _).mp hi).1⟩
    exact ⟨l+1, constantBlockChart c (b i) (hW i) (hbi i) (hY i),
      ⟨hc, ((hj i _).mp hi).2 ▸ hbi i⟩⟩
  let R := graphManifold hMY
  have hR : IsGraphSmooth R := graphManifold_hasGraph hMY
  have hE (i : Fin k) (x : Euclidean n) (hx : x ∈ euclidean (X i)) :
      (blockSplit n 1).symm (x, b i) ∈ Y := by
    apply (hY i _ (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hbi i)).mpr
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hx, rfl⟩
  let E (i : Fin k) := blockInclusion (b i) (hE i)
  have hEs (i : Fin k) : JointGeometry.Smooth.IsSmoothMap (S i) R (E i) :=
    blockInclusion_smooth (S i) R (hS i) hR (hX i) (b i) (hW i) (hbi i) (hY i) (hE i)
  let F := labeledManifold X S
  let e : F.Carrier ≃ Y := Equiv.ofBijective (fun z => E z.1 z.2) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      have h' := congrArg (fun z : Y => blockSplit n 1 z.val) h
      change blockSplit n 1 ((blockSplit n 1).symm (x.val,b i)) =
        blockSplit n 1 ((blockSplit n 1).symm (y.val,b j)) at h'
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h'
      have hij := hb (congrArg Prod.snd h')
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.fst h'))
    · intro z
      obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
      obtain ⟨hx, hbz⟩ := (hj i z.val).mp hi
      refine ⟨⟨i, (⟨(blockSplit n 1 z.val).1, hx⟩ : euclidean (X i))⟩, Subtype.ext ?_⟩
      apply (blockSplit n 1).injective
      change blockSplit n 1 ((blockSplit n 1).symm _) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext rfl hbz.symm)
  let e' : Y ≃ (onePiece R).Carrier :=
    ⟨fun y => ⟨(0 : Fin 1), y⟩, fun z => z.2, fun _ => rfl, by
      rintro ⟨i,y⟩
      change (⟨(0 : Fin 1), y⟩ : Σ _ : Fin 1, Y) = ⟨i,y⟩
      rw [Fin.eq_zero i]⟩
  refine ⟨hMY, R, hR, ⟨⟨e.trans e', ?_, ?_⟩⟩⟩
  · intro i x
    exact ⟨(0 : Fin 1), E i, hEs i x, EventuallyEq.rfl⟩
  · intro j z
    change Y at z
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    obtain ⟨hx, hbz⟩ := (hj i z.val).mp hi
    let x : euclidean (X i) := ⟨(blockSplit n 1 z.val).1, hx⟩
    let g (y : Y) : euclidean (X i) :=
      if h : (blockSplit n 1 y.val).2 ∈ W i then
        ⟨(blockSplit n 1 y.val).1, ((hY i y.val h).mp y.property).1⟩ else x
    have hg (y : Y) (h : (blockSplit n 1 y.val).2 ∈ W i) :
        (g y).val = (blockSplit n 1 y.val).1 := by simp only [g, dite_eq_left h]
    have hzW : (blockSplit n 1 z.val).2 ∈ W i := hbz ▸ hbi i
    refine ⟨i, g, blockProjection_local_smooth (S i) R (hS i) hR (hX i)
      (b i) (hW i) (hbi i) (hY i) z hzW g hg, ?_⟩
    have ht : Continuous (fun y : Y => (blockSplit n 1 y.val).2) :=
      continuous_snd.comp ((blockSplit n 1).continuous.comp continuous_subtype_val)
    filter_upwards [((hW i).preimage ht).mem_nhds hzW] with y hy
    change Y at y
    change e.symm y = ⟨i, g y⟩
    apply e.injective
    refine (e.apply_symm_apply y).trans ?_
    apply Subtype.ext
    apply (blockSplit n 1).injective
    change _ = blockSplit n 1 ((blockSplit n 1).symm ((g y).val, b i))
    rw [ContinuousLinearEquiv.apply_symm_apply, hg y hy]
    exact Prod.ext rfl ((hY i y.val hy).mp y.property).2

open _root_.Specs.JointGeometry.LabeledUnion (paddedPiece)

private theorem pad_graph_model {n N k d : ℕ} (h : n + k = N) (X : Set (Point n))
    (hAlg : isAlgebraic X) (hReg : isNonsingular X)
    (hM : IsEmbeddedAnalyticManifoldOfDim (euclidean X) d)
    (S : Manifold d .euclidean (euclidean X)) (hS : IsGraphSmooth S) :
    let P := paddedPiece X h
    isAlgebraic P ∧ isNonsingular P ∧ IsEmbeddedAnalyticManifoldOfDim (euclidean P) d ∧
      ∃ R : Manifold d .euclidean (euclidean P), IsGraphSmooth R ∧ Nonempty (Diffeomorph S R) := by
  cases h
  obtain ⟨ha, hr, hf⟩ := JointGeometry.LabeledUnion.zeroPadding X k hAlg hReg
  have hMP := padding_embedded X k hM
  let R := graphManifold hMP
  have hR : IsGraphSmooth R := graphManifold_hasGraph hMP
  obtain ⟨f, _⟩ := JointGeometry.ChartSmooth.nashDiffeomorph S R hS hR hM hMP _ hf
  exact ⟨ha, hr, hMP, R, hR, ⟨f⟩⟩

open _root_.Specs.JointGeometry.GEO13_Bordism (disjointUnion)
open private disjointUnionDiffeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private theorem labeled_pair_add {n d : ℕ} (X : Fin 2 → Set (Point n))
    (S : ∀ i, Manifold d .euclidean (euclidean (X i)))
    (hS : ∀ i, IsClosedManifold (S i)) (hGraph : ∀ i, IsGraphSmooth (S i))
    (hX : ∀ i, IsEmbeddedAnalyticManifoldOfDim (euclidean (X i)) d)
    (hA : ∀ i, isAlgebraic (X i)) (hN : ∀ i, isNonsingular (X i)) :
    HasAlgebraicRepresentative (closedClass (S 0) (hS 0) + closedClass (S 1) (hS 1)) := by
  let a (i : Fin 2) : ℝ := i.val
  have ha : Function.Injective a := fun i j hij => Fin.ext (Nat.cast_injective hij)
  obtain ⟨hM, R, hR, ⟨e⟩⟩ := labeled_graph_model X a ha S hGraph hX
  obtain ⟨hAlg, hReg, _⟩ := JointGeometry.LabeledUnion.labeledSlices X a ha hA hN
  let F := labeledManifold X S
  letI (i : Fin F.count) : CompactSpace (F.Piece i) := (hS i).1
  haveI : CompactSpace F.Carrier := inferInstance
  letI : CompactSpace (onePiece R).Carrier := e.toHomeomorph.compactSpace
  let pr : (onePiece R).Carrier → euclidean (labeledUnion X a) := fun z => z.2
  have hp : Continuous pr := continuous_sigma_iff.mpr fun _ => continuous_id
  letI : CompactSpace (euclidean (labeledUnion X a)) :=
    Function.Surjective.compactSpace hp (fun y => ⟨⟨(0 : Fin 1), y⟩, rfl⟩)
  have hC : IsCompact (labeledUnion X a) :=
    (coordinates (n+1)).toHomeomorph.isCompact_preimage.mp
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (euclidean (labeledUnion X a))))
  have hRC : IsClosedManifold R := ⟨inferInstance, intrinsicBoundary_euclidean _⟩
  refine ⟨n+1, labeledUnion X a, hC, hAlg, hReg, hM, R, hRC, hR, ?_⟩
  obtain ⟨A, ⟨f⟩⟩ := represents (S 0) (hS 0)
  obtain ⟨B, ⟨g⟩⟩ := represents (S 1) (hS 1)
  have hc (u : (onePiece R).Diffeomorph (disjointUnion A.manifold B.manifold)) :
      closedClass R hRC = closedClass (S 0) (hS 0) + closedClass (S 1) (hS 1) :=
    (closedClass_eq_classOf hRC (show (onePiece R).Diffeomorph (sumValue A B).manifold from by
      rw [sumManifold A B]; exact u)).trans ((classOf_sum A B).trans
        (congrArg₂ (fun x y : N d => x + y) (closedClass_eq_classOf (hS 0) f).symm
          (closedClass_eq_classOf (hS 1) g).symm))
  apply hc
  let D := disjointUnion (onePiece (S 0)) (onePiece (S 1))
  let u : F.Carrier ≃ D.Carrier :=
    Equiv.sigmaCongrRight (Fin.cases (motive := fun i : Fin 2 => F.Piece i ≃ D.Piece i)
      (Equiv.refl _) (Fin.cases (Equiv.refl _) (fun i => i.elim0)))
  let v : F.Diffeomorph D := ⟨u, by
    intro i x
    fin_cases i
    · exact ⟨(0 : Fin 2), id, SmoothManifolds.manifoldContDiff_id ⊤ _
        (S 0).smoothStructure.property.1 x, EventuallyEq.rfl⟩
    · exact ⟨(1 : Fin 2), id, SmoothManifolds.manifoldContDiff_id ⊤ _
        (S 1).smoothStructure.property.1 x, EventuallyEq.rfl⟩, by
    intro i x
    fin_cases i
    · exact ⟨(0 : Fin 2), id, SmoothManifolds.manifoldContDiff_id ⊤ _
        (S 0).smoothStructure.property.1 x, EventuallyEq.rfl⟩
    · exact ⟨(1 : Fin 2), id, SmoothManifolds.manifoldContDiff_id ⊤ _
        (S 1).smoothStructure.property.1 x, EventuallyEq.rfl⟩⟩
  exact finiteDiffeomorph_trans (finiteDiffeomorph_symm e)
    (finiteDiffeomorph_trans v (disjointUnionDiffeomorph f g))

private theorem closedClass_congr {n m d : ℕ} {X : Set (Point n)} {Y : Set (Point m)}
    {S : Manifold d .euclidean (euclidean X)} {T : Manifold d .euclidean (euclidean Y)}
    (hS : IsClosedManifold S) (hT : IsClosedManifold T) (e : Diffeomorph S T) :
    closedClass S hS = closedClass T hT := by
  obtain ⟨A, ⟨f⟩⟩ := represents T hT
  exact (closedClass_eq_classOf hS (finiteDiffeomorph_trans (onePieceCongr e) f)).trans
    (closedClass_eq_classOf hT f).symm

private theorem add_hasAlgebraicRepresentative {d : ℕ} (x y : N d)
    (hx : HasAlgebraicRepresentative x) (hy : HasAlgebraicRepresentative y) :
    HasAlgebraicRepresentative (x + y) := by
  obtain ⟨n, X, _, hXa, hXr, hXM, S, hSc, hS, rfl⟩ := hx
  obtain ⟨m, Y, _, hYa, hYr, hYM, T, hTc, hT, rfl⟩ := hy
  let N := max n m
  have hn : n + (N - n) = N := Nat.add_sub_of_le (Nat.le_max_left _ _)
  have hm : m + (N - m) = N := Nat.add_sub_of_le (Nat.le_max_right _ _)
  obtain ⟨hPa, hPr, hPM, U, hU, ⟨e⟩⟩ := pad_graph_model hn X hXa hXr hXM S hS
  obtain ⟨hQa, hQr, hQM, V, hV, ⟨f⟩⟩ := pad_graph_model hm Y hYa hYr hYM T hT
  letI := hSc.1
  letI := hTc.1
  have hUc : IsClosedManifold U := ⟨e.toHomeomorph.compactSpace, intrinsicBoundary_euclidean _⟩
  have hVc : IsClosedManifold V := ⟨f.toHomeomorph.compactSpace, intrinsicBoundary_euclidean _⟩
  let Z : Fin 2 → Set (Point N) := Fin.cases (paddedPiece X hn) (fun _ => paddedPiece Y hm)
  let W (i : Fin 2) : Manifold d .euclidean (euclidean (Z i)) :=
    Fin.cases (motive := fun i => Manifold d .euclidean (euclidean (Z i))) U (fun _ => V) i
  have hWc (i : Fin 2) : IsClosedManifold (W i) := by fin_cases i; exacts [hUc, hVc]
  have hW (i : Fin 2) : IsGraphSmooth (W i) := by fin_cases i; exacts [hU, hV]
  have hZM (i : Fin 2) : IsEmbeddedAnalyticManifoldOfDim (euclidean (Z i)) d := by
    fin_cases i; exacts [hPM, hQM]
  have hZa (i : Fin 2) : isAlgebraic (Z i) := by fin_cases i; exacts [hPa, hQa]
  have hZr (i : Fin 2) : isNonsingular (Z i) := by fin_cases i; exacts [hPr, hQr]
  have h := labeled_pair_add Z W hWc hW hZM hZa hZr
  have hUeq := closedClass_congr hSc hUc e
  have hVeq := closedClass_congr hTc hVc f
  exact (congrArg₂ (fun x y : JointGeometry.Bordism.N d => x + y) hUeq hVeq).symm ▸ h

private theorem representative_of_generators
    (dimension : Specs.Expected.dimensionSeries) (P : GeneratorFamily) (hP : HasTopNumbers P)
    (models : ∀ e he, HasAlgebraicModel (P e he))
    (add : ∀ {d} (x y : N d), HasAlgebraicRepresentative x → HasAlgebraicRepresentative y →
      HasAlgebraicRepresentative (x + y)) :
    Specs.Expected.algebraicRepresentative := by
  classical
  intro d c
  letI : Fintype (AllowedPartition d) := Fintype.ofFinite _
  obtain ⟨A, b, hA, hb⟩ := partition_basis dimension P hP d
  refine algebraicRepresentative_of_basis b (fun i => ?_) add c
  rw [hb i]
  obtain ⟨n, X, hc, ha, hr, hM, S, hS, ⟨f⟩⟩ :=
    partitionProduct_hasAlgebraicModel P models i
  exact class_of_model (partitionProduct P i) (hA i) X hc ha hr hM S hS f

open JointGeometry.ProjectiveTangent.Specs (orthogonalPairs pad)
open private vector spanGenerator line_mem_smul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ProjectiveTangent
open SmoothManifolds.Projective (projection_isOpenQuotientMap)
open scoped InnerProductSpace

private theorem projector_scalar_eq_inner {a b : ℕ} (h : a ≤ b)
    (v : SmoothManifolds.SphereTorusData.Sphere a)
    (w : SmoothManifolds.SphereTorusData.Sphere b) :
    scalar h v.val w.val = ⟪pad h (vector v), vector w⟫_ℝ := by
  let f := Fin.castLEEmb (Nat.succ_le_succ h)
  have hf : padIndex h = f := rfl
  rw [scalar, hf, PiLp.inner_apply]
  have hsum := Finset.sum_subset (f := fun j => ⟪pad h (vector v) j, vector w j⟫_ℝ)
    (Finset.subset_univ (Finset.univ.map f)) (fun j _ hj => by
      have hx : j ∉ Set.range f := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [show pad h (vector v) j = 0 from LinearIsometry.piLpExtendByZero_apply_eq_zero hx _,
        Real.inner_apply, zero_mul])
  rw [← hsum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hi : pad h (vector v) (f i) = v.val i :=
    f.injective.extend_apply _ _ _
  rw [hi, Real.inner_apply]

private theorem orthogonalPairs_eq_orthogonalLines {a b : ℕ} (h : a ≤ b) :
    orthogonalPairs h = orthogonalLines h := by
  ext p
  obtain ⟨v, hv⟩ := (projection_isOpenQuotientMap a).surjective p.1
  obtain ⟨w, hw⟩ := (projection_isOpenQuotientMap b).surjective p.2
  have hforward (hz : p ∈ orthogonalPairs h) :
      ⟪pad h (vector v), vector w⟫_ℝ = 0 := by
    rcases p with ⟨p, q⟩
    dsimp at hv hw
    subst p
    subst q
    exact hz (spanGenerator v) (spanGenerator w)
  refine ⟨fun hz => ⟨v, w, hv, hw, (projector_scalar_eq_inner h _ _).trans (hforward hz)⟩, ?_⟩
  rintro ⟨v', w', hv', hw', hz⟩
  rcases p with ⟨p, q⟩
  dsimp at hv' hw'
  subst p
  subst q
  intro u t
  obtain ⟨c, hc⟩ := line_mem_smul v' u
  obtain ⟨e, he⟩ := line_mem_smul w' t
  rw [← hc, ← he, map_smul, real_inner_smul_left, inner_smul_right,
    ← projector_scalar_eq_inner, hz, mul_zero, mul_zero]

private theorem productAtlas_smooth_id {a b : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : Manifold a .euclidean X) (T : Manifold b .euclidean Y)
    {C D : SmoothManifolds.ProductData.ProductCoordinates a .euclidean b .euclidean .euclidean}
    (P Q : Manifold (a+b) .euclidean (X × Y))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (SmoothManifolds.ProductData.productAtlas C S.smoothStructure.val T.smoothStructure.val))
    (hQ : Q.smoothStructure.val = maximalExtension ⊤
      (SmoothManifolds.ProductData.productAtlas D S.smoothStructure.val T.smoothStructure.val)) :
    JointGeometry.Smooth.IsSmoothMap P Q id := by
  obtain ⟨h₁, h₂⟩ := product_projections_smooth S T C P hP
  exact pair_smooth S T P D Q hQ Prod.fst Prod.snd h₁ h₂
private theorem diffeomorph_of_induced {d n : ℕ} {M : Type} [TopologicalSpace M]
    {A B : Set M} (h : A = B)
    (P Q : Manifold n .euclidean M) (S : Manifold d .euclidean A)
    (T : Manifold d .euclidean B)
    (hP : JointGeometry.Smooth.IsSmoothMap P Q id)
    (hQ : JointGeometry.Smooth.IsSmoothMap Q P id)
    (hS : JointGeometry.Smooth.IsSmoothEmbedding S P Subtype.val)
    (hT : JointGeometry.Smooth.IsSmoothEmbedding T Q Subtype.val) :
    Nonempty (Diffeomorph S T) := by
  subst B
  refine ⟨⟨Equiv.refl A, ?_, ?_⟩⟩
  · apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion S T Q Subtype.val
      hT.1 hT.2.2.1 id continuous_id
    intro x
    exact manifoldContDiffAt_comp P.smoothStructure.property.1.1 (hS.1 x) (hP x.val)
  · apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion T S P Subtype.val
      hS.1 hS.2.2.1 id continuous_id
    intro x
    exact manifoldContDiffAt_comp Q.smoothStructure.property.1.1 (hT.1 x) (hQ x.val)

open JointGeometry.ProjectiveTangent.Specs (pulledClass)
open JointGeometry.ZeroLocus.Specs (zeros inclusion)
open Geo0702.ThomData.Spec (ofSmoothBundle)
open JointGeometry.Homology.Specs (kronecker)
open JointGeometry.CohomologyRing.Specs (naturalRing)
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.CupProduct (hPullback)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂ closedClassValue)
open private projectiveHypersurfaceCupEvaluation_of_pushforward
  projectiveProduct_powerSum_zero hypersurface_powerSum from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generators

private theorem incidence_model_of_embedding (a b : ℕ) (ha : 2 ≤ a) (h : a ≤ b)
    {C : SmoothManifolds.ProductData.ProductCoordinates a .euclidean b .euclidean .euclidean}
    (P : Manifold (a + b) .euclidean (RealProjectiveSpace a × RealProjectiveSpace b))
    (hchart : P.smoothStructure.val = maximalExtension ⊤
      (SmoothManifolds.ProductData.productAtlas C (projectiveManifold a).smoothStructure.val
        (projectiveManifold b).smoothStructure.val))
    {Z : Set (RealProjectiveSpace a × RealProjectiveSpace b)}
    (T : Manifold (a + b - 1) .euclidean Z) (hT : IsClosedManifold T)
    (hi : JointGeometry.Smooth.IsSmoothEmbedding T P Subtype.val)
    (hz : Z = orthogonalPairs h) :
    HasAlgebraicModel ⟨Z, inferInstance, T, hT⟩ := by
  obtain ⟨Pa, Pb, C', Q, H, R, hPa, hPb, hQ, hH, hR, f, _⟩ :=
    JointGeometry.ProjectorModels.smoothModels.2 a b ha h
  obtain ⟨hc, hAlg, hReg, hd⟩ := JointGeometry.ProjectorModels.algebraicModels.2 a b ha h
  have hQ' : Q.smoothStructure.val = maximalExtension ⊤
      (SmoothManifolds.ProductData.productAtlas C' (projectiveManifold a).smoothStructure.val
        (projectiveManifold b).smoothStructure.val) := by
    rw [hQ, hPa, hPb]
    rfl
  obtain ⟨e⟩ := diffeomorph_of_induced (hz.trans (orthogonalPairs_eq_orthogonalLines h))
    P Q T H (productAtlas_smooth_id _ _ P Q hchart hQ')
    (productAtlas_smooth_id _ _ Q P hQ' hchart) hi hH
  exact ⟨_, incidenceSet h, hc, hAlg, hReg, model_embedded hAlg (fun x => ⟨hd x, hReg x⟩),
    R, hR, ⟨⟨e.toEquiv.trans f.toEquiv,
      fun x => manifoldContDiffAt_comp H.smoothStructure.property.1.1
        (e.contDiff_toFun x) (f.contDiff_toFun (e.toEquiv x)),
      fun y => manifoldContDiffAt_comp H.smoothStructure.property.1.1
        (f.contDiff_invFun y) (e.contDiff_invFun (f.toEquiv.symm y))⟩⟩⟩

set_option maxHeartbeats 1200000 in
private theorem odd_model_with_number (a b : ℕ) (ha : 2 ≤ a) (h : a ≤ b)
    (hodd : Odd ((a + b).choose a)) :
    ∃ P : ClosedManifold (a + b - 1),
      P.number (Nat.Partition.indiscrete _) = 1 ∧ HasAlgebraicModel P := by
  obtain ⟨a₀, ha₀⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b', b = b' + 1 + 1 := ⟨b - 2, by omega⟩
  subst a
  subst b
  let a := a₀ + 1
  let b := b₀ + 1 + 1
  let d := a + b - 1
  obtain ⟨A⟩ := JointGeometry.ProjectiveTangent.tautological a
  obtain ⟨B⟩ := JointGeometry.ProjectiveTangent.tautological b
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  obtain ⟨C, P, hP, L, M, N, s, hchart, _, hzero, hs, htrans,
    T, hT, hi, hnormal, D, hD, hpush⟩ :=
    JointGeometry.ProjectiveTangent.orthogonalHypersurface a b ha h A B
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  obtain ⟨t, ht, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique (ofSmoothBundle N.space.bundle)
  have heuler := JointGeometry.ProjectiveTangent.tensorEuler_comparison ha h A B P L M N t ht
  have hda : a < d := by dsimp [d, a, b]; omega
  have hdb : b < d := by dsimp [d, a, b]; omega
  have htangent := hypersurface_powerSum P N.space.bundle s T hs htrans hi hnormal (pulledClass A B)
    ⟨t, ht, heuler⟩ (projectiveProduct_powerSum_zero C P hchart hda hdb)
  have heval := projectiveHypersurfaceCupEvaluation_of_pushforward A B P hP s T hT D hD
    (by omega) hpush
  refine ⟨⟨zeros s, inferInstance, T, hT⟩, ?_, ?_⟩
  · let evaluate := (kronecker F₂ (TopCat.of (zeros s)) (d : ℤ)).flip (closedClassValue T hT)
    let c := cupPower (naturalRing.ring _) (hPullback F₂ (inclusion s) 1 (pulledClass A B)) d
    have hc : (homogeneous d c : Cohomology (TopCat.of (zeros s))) d = c :=
      DirectSum.of_eq_same _ _
    exact (congrArg (fun u : Cohomology (TopCat.of (zeros s)) => evaluate (u d)) htangent).trans
      ((congrArg evaluate hc).trans (heval.trans hodd.natCast_zmod_two))
  · exact incidence_model_of_embedding a b ha h P hchart T hT hi hzero

private theorem generator_with_model (e : ℕ) (he : e ∈ bordismParts) :
    ∃ P : ClosedManifold e, P.number (Nat.Partition.indiscrete e) = 1 ∧ HasAlgebraicModel P := by
  rcases Nat.even_or_odd e with hev | hod
  · obtain ⟨h, hn⟩ := JointGeometry.Generators.projectiveNumber e he.1 hev
    exact ⟨⟨RealProjectiveSpace e, inferInstance, projectiveManifold e, h⟩, hn,
      projective_hasAlgebraicModel e h⟩
  · obtain ⟨a, b, j, hab, _, _, _, ha, h, _, _, hc⟩ :=
      JointGeometry.Generators.oddDimensions e he hod
    have hd : a + b - 1 = e := by omega
    subst e
    exact odd_model_with_number a b ha h hc

/-- Algebraic representatives, using the dimension series as the premise. -/
theorem algebraicRepresentative_conditional (dimension : Specs.Expected.dimensionSeries) :
    Specs.Expected.algebraicRepresentative := by
  classical
  choose P hP using generator_with_model
  exact representative_of_generators dimension P (fun e he => (hP e he).1)
    (fun e he => (hP e he).2) add_hasAlgebraicRepresentative

end JointGeometry.Bordism

theorem _root_.«JointGeometry».«Bordism».«algebraicRepresentative» : _root_.«JointGeometry».«Bordism».«Specs».«Expected».«algebraicRepresentative» :=
  @_root_.«JointGeometry».«Bordism».«algebraicRepresentative_conditional» (@_root_.«JointGeometry».«Bordism».«dimensionSeries»)
