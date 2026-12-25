import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Bordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BordismGroup
import Mathlib.Topology.UnitInterval
import Batteries.Tactic.OpenPrivate

/-! Geometric classes of closed smooth manifolds under unoriented bordism. -/

namespace JointGeometry.Bordism

open Smooth Set
open Specs.JointGeometry.GEO13_BordismGroup
open SmoothManifolds ProductData
open scoped Topology ContDiff

open private ManifoldPiece ManifoldPiece.Carrier ManifoldPiece.dim ManifoldPiece.kind
  ManifoldPiece.topology ManifoldPiece.atlas getPiece from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Bordism

universe u v w

abbrev N : NType := NValue

abbrev classOf : classOfType := classOfValue

theorem classOfSurjective : classOfSurjectiveType := by
  intro d x
  induction x using Quot.ind with
  | mk A => exact ⟨A, rfl⟩

theorem closedHasClass : closedHasClassType.{u} := by
  intro d k M t S hS
  obtain ⟨A, hA⟩ := represents S hS
  exact ⟨classOf A, A, hA, rfl⟩

theorem classOf_eq_of_bordant {d : ℕ} {A B : Representative d} (h : Bordant A B) :
    classOf A = classOf B :=
  Quot.sound h

private theorem classOf_eq_iff_of_equivalence {d : ℕ} (h : Equivalence (@Bordant d))
    (A B : Representative d) : classOf A = classOf B ↔ Bordant A B := by
  exact Quot.eq.trans h.eqvGen_iff

private theorem finiteSmooth_comp {A : FiniteManifold.{u}} {B : FiniteManifold.{v}}
    {C : FiniteManifold.{w}} {f : A.Carrier → B.Carrier} {g : B.Carrier → C.Carrier}
    (hf : A.IsSmoothMap B f) (hg : B.IsSmoothMap C g) :
    A.IsSmoothMap C (g ∘ f) := by
  intro i x
  obtain ⟨j, f', hxf, hfeq⟩ := hf i x
  obtain ⟨k, g', hyg, hgeq⟩ := hg j (f' x)
  refine ⟨k, g' ∘ f', ?_, ?_⟩
  · exact manifoldContDiffAt_comp (B.atlas j).smoothStructure.property.1.1 hxf hyg
  · filter_upwards [hfeq, hxf.1.eventually hgeq] with y hy hy'
    exact (congrArg g hy).trans hy'

private def finiteDiffeomorph_trans {A : FiniteManifold.{u}} {B : FiniteManifold.{v}}
    {C : FiniteManifold.{w}} (f : A.Diffeomorph B) (g : B.Diffeomorph C) :
    A.Diffeomorph C :=
  ⟨f.toEquiv.trans g.toEquiv, finiteSmooth_comp (A := A) (B := B) (C := C) f.smooth_toFun g.smooth_toFun,
    finiteSmooth_comp (A := C) (B := B) (C := A) g.smooth_invFun f.smooth_invFun⟩

private def finiteDiffeomorph_symm {A : FiniteManifold.{u}} {B : FiniteManifold.{v}}
    (f : A.Diffeomorph B) : B.Diffeomorph A :=
  ⟨f.toEquiv.symm, f.smooth_invFun, f.smooth_toFun⟩

private def pieceEquiv {P Q : ManifoldPiece.{u}} (h : P = Q) : (ManifoldPiece.Carrier P) ≃ (ManifoldPiece.Carrier Q) :=
  Equiv.cast (congrArg (fun p : ManifoldPiece.{u} => (ManifoldPiece.Carrier p)) h)

private theorem pieceEquiv_smooth {P Q : ManifoldPiece.{u}} (h : P = Q) :
    @Smooth.IsSmoothMap (ManifoldPiece.dim P) (ManifoldPiece.dim Q) (ManifoldPiece.kind P) (ManifoldPiece.kind Q) (ManifoldPiece.Carrier P) (ManifoldPiece.Carrier Q)
      (ManifoldPiece.topology P) (ManifoldPiece.topology Q) (ManifoldPiece.atlas P) (ManifoldPiece.atlas Q) (pieceEquiv h) := by
  subst Q
  let := ManifoldPiece.topology P
  exact manifoldContDiff_id ⊤ (ManifoldPiece.atlas P).smoothStructure.val (ManifoldPiece.atlas P).smoothStructure.property.1

private def relabelEquiv {A B : FiniteManifold.{u}} (e : Fin A.count ≃ Fin B.count)
    (h : ∀ i, getPiece A i = getPiece B (e i)) : A.Carrier ≃ B.Carrier :=
  Equiv.sigmaCongr e (fun i => pieceEquiv (h i))

private theorem relabelEquiv_smooth {A B : FiniteManifold.{u}} (e : Fin A.count ≃ Fin B.count)
    (h : ∀ i, getPiece A i = getPiece B (e i)) :
    A.IsSmoothMap B (relabelEquiv e h) := by
  intro i x
  exact ⟨e i, pieceEquiv (h i), pieceEquiv_smooth (h i) x, Filter.EventuallyEq.rfl⟩

private def relabelDiffeomorph {A B : FiniteManifold.{u}} (e : Fin A.count ≃ Fin B.count)
    (h : ∀ i, getPiece A i = getPiece B (e i)) : A.Diffeomorph B := by
  let h' (j : Fin B.count) : getPiece B j = getPiece A (e.symm j) :=
    (congrArg (getPiece B) (e.apply_symm_apply j)).symm.trans (h (e.symm j)).symm
  have he : (relabelEquiv e h).symm = relabelEquiv e.symm h' := by
    apply Equiv.ext
    rintro ⟨j, x⟩
    apply (relabelEquiv e h).injective
    rw [Equiv.apply_symm_apply]
    symm
    change (⟨e (e.symm j), pieceEquiv (h (e.symm j)) (pieceEquiv (h' j) x)⟩ : B.Carrier) =
      ⟨j, x⟩
    apply Sigma.ext (e.apply_symm_apply j)
    exact (cast_heq _ _).trans (cast_heq _ _)
  exact ⟨relabelEquiv e h, relabelEquiv_smooth e h, he ▸ relabelEquiv_smooth e.symm h'⟩

private def unionPiece (A B : FiniteManifold.{u}) (i : Fin (A.count + B.count)) :
    ManifoldPiece.{u} :=
  Fin.addCases (getPiece A) (getPiece B) i

private def disjointUnionComm (A B : FiniteManifold.{u}) :
    (disjointUnion A B).Diffeomorph (disjointUnion B A) := by
  let e : Fin (A.count + B.count) ≃ Fin (B.count + A.count) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine relabelDiffeomorph e ?_
  intro i
  change unionPiece A B i = unionPiece B A (e i)
  refine Fin.addCases (motive := fun i => unionPiece A B i = unionPiece B A (e i)) ?_ ?_ i
  · intro j
    simp [e, unionPiece]
  · intro j
    simp [e, unionPiece]

private theorem unionPiece_left (A B : FiniteManifold.{u}) (i : Fin A.count) :
    getPiece (disjointUnion A B) (i.castAdd B.count) = getPiece A i := by
  change unionPiece A B (i.castAdd B.count) = _
  simp [unionPiece]

private theorem unionPiece_right (A B : FiniteManifold.{u}) (i : Fin B.count) :
    getPiece (disjointUnion A B) (i.natAdd A.count) = getPiece B i := by
  change unionPiece A B (i.natAdd A.count) = _
  simp [unionPiece]

private def disjointUnionAssoc (A B C : FiniteManifold.{u}) :
    (disjointUnion (disjointUnion A B) C).Diffeomorph
      (disjointUnion A (disjointUnion B C)) := by
  let e := finCongr (Nat.add_assoc A.count B.count C.count)
  refine relabelDiffeomorph e ?_
  intro i
  change Fin (A.count + B.count + C.count) at i
  induction i using Fin.addCases with
  | left j =>
    change Fin (A.count + B.count) at j
    induction j using Fin.addCases with
    | left k =>
      have h : e ((k.castAdd B.count).castAdd C.count) = k.castAdd (B.count + C.count) :=
        Fin.ext rfl
      exact (unionPiece_left (disjointUnion A B) C _).trans
        ((unionPiece_left A B k).trans ((unionPiece_left A (disjointUnion B C) k).symm.trans
          (congrArg (getPiece (disjointUnion A (disjointUnion B C))) h.symm)))
    | right k =>
      have h : e ((k.natAdd A.count).castAdd C.count) = (k.castAdd C.count).natAdd A.count :=
        Fin.ext rfl
      exact (unionPiece_left (disjointUnion A B) C _).trans
        ((unionPiece_right A B k).trans ((unionPiece_left B C k).symm.trans
          ((unionPiece_right A (disjointUnion B C) _).symm.trans
            (congrArg (getPiece (disjointUnion A (disjointUnion B C))) h.symm))))
  | right k =>
    have h : e (k.natAdd (A.count + B.count)) = (k.natAdd B.count).natAdd A.count :=
      Fin.ext (Nat.add_assoc A.count B.count k.val)
    exact (unionPiece_right (disjointUnion A B) C k).trans ((unionPiece_right B C k).symm.trans
      ((unionPiece_right A (disjointUnion B C) _).symm.trans
        (congrArg (getPiece (disjointUnion A (disjointUnion B C))) h.symm)))

private def disjointUnionEquiv (A B : FiniteManifold.{u}) :
    A.Carrier ⊕ B.Carrier ≃ (disjointUnion A B).Carrier := by
  let P : Fin A.count ⊕ Fin B.count → Type u := Sum.elim A.Piece B.Piece
  refine (Equiv.sumSigmaDistrib P).symm.trans (Equiv.sigmaCongr finSumFinEquiv ?_)
  rintro (i | i)
  · exact pieceEquiv (unionPiece_left A B i).symm
  · exact pieceEquiv (unionPiece_right A B i).symm

private theorem disjointUnionEquiv_left (A B : FiniteManifold.{u})
    (i : Fin A.count) (x : A.Piece i) :
    disjointUnionEquiv A B (.inl ⟨i, x⟩) =
      ⟨i.castAdd B.count, pieceEquiv (unionPiece_left A B i).symm x⟩ := rfl

private theorem disjointUnionEquiv_right (A B : FiniteManifold.{u})
    (i : Fin B.count) (x : B.Piece i) :
    disjointUnionEquiv A B (.inr ⟨i, x⟩) =
      ⟨i.natAdd A.count, pieceEquiv (unionPiece_right A B i).symm x⟩ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sumMap_smooth {A B : FiniteManifold.{u}} {C D : FiniteManifold.{v}}
    {f : A.Carrier → C.Carrier} {g : B.Carrier → D.Carrier}
    (hf : A.IsSmoothMap C f) (hg : B.IsSmoothMap D g) :
    (disjointUnion A B).IsSmoothMap (disjointUnion C D)
      (disjointUnionEquiv C D ∘ Sum.map f g ∘ (disjointUnionEquiv A B).symm) := by
  intro i
  change Fin (A.count + B.count) at i
  induction i using Fin.addCases with
  | left j => ?_
  | right j => ?_
  · intro x
    let := (disjointUnion A B).topology (j.castAdd B.count)
    let e := pieceEquiv (unionPiece_left A B j)
    obtain ⟨k, a, ha, hae⟩ := hf j (e x)
    let e' := pieceEquiv (unionPiece_left C D k).symm
    have he := pieceEquiv_smooth (unionPiece_left A B j) x
    have he' := pieceEquiv_smooth (unionPiece_left C D k).symm (a (e x))
    refine ⟨k.castAdd D.count, e' ∘ a ∘ e, ?_, ?_⟩
    · exact manifoldContDiffAt_comp (C.atlas k).smoothStructure.property.1.1
        (manifoldContDiffAt_comp (A.atlas j).smoothStructure.property.1.1 he ha) he'
    · filter_upwards [he.1.eventually hae] with y hy
      have h : (disjointUnionEquiv A B).symm ⟨j.castAdd B.count, y⟩ = .inl ⟨j, e y⟩ := by
        apply (disjointUnionEquiv A B).injective
        exact ((disjointUnionEquiv A B).apply_symm_apply _).trans
          ((disjointUnionEquiv_left A B j (e y)).trans
            (congrArg (Sigma.mk (j.castAdd B.count)) (e.symm_apply_apply y))).symm
      change disjointUnionEquiv C D (Sum.map f g ((disjointUnionEquiv A B).symm
          ⟨j.castAdd B.count, y⟩)) = _
      rw [h]
      change disjointUnionEquiv C D (.inl (f ⟨j, e y⟩)) = _
      exact (congrArg (fun z => disjointUnionEquiv C D (.inl z)) hy).trans
        (disjointUnionEquiv_left C D k _)
  · intro x
    let := (disjointUnion A B).topology (j.natAdd A.count)
    let e := pieceEquiv (unionPiece_right A B j)
    obtain ⟨k, a, ha, hae⟩ := hg j (e x)
    let e' := pieceEquiv (unionPiece_right C D k).symm
    have he := pieceEquiv_smooth (unionPiece_right A B j) x
    have he' := pieceEquiv_smooth (unionPiece_right C D k).symm (a (e x))
    refine ⟨k.natAdd C.count, e' ∘ a ∘ e, ?_, ?_⟩
    · exact manifoldContDiffAt_comp (D.atlas k).smoothStructure.property.1.1
        (manifoldContDiffAt_comp (B.atlas j).smoothStructure.property.1.1 he ha) he'
    · filter_upwards [he.1.eventually hae] with y hy
      have h : (disjointUnionEquiv A B).symm ⟨j.natAdd A.count, y⟩ = .inr ⟨j, e y⟩ := by
        apply (disjointUnionEquiv A B).injective
        exact ((disjointUnionEquiv A B).apply_symm_apply _).trans
          ((disjointUnionEquiv_right A B j (e y)).trans
            (congrArg (Sigma.mk (j.natAdd A.count)) (e.symm_apply_apply y))).symm
      change disjointUnionEquiv C D (Sum.map f g ((disjointUnionEquiv A B).symm
          ⟨j.natAdd A.count, y⟩)) = _
      rw [h]
      change disjointUnionEquiv C D (.inr (g ⟨j, e y⟩)) = _
      exact (congrArg (fun z => disjointUnionEquiv C D (.inr z)) hy).trans
        (disjointUnionEquiv_right C D k _)

private def disjointUnionDiffeomorph {A B : FiniteManifold.{u}} {C D : FiniteManifold.{v}}
    (f : A.Diffeomorph C) (g : B.Diffeomorph D) :
    (disjointUnion A B).Diffeomorph (disjointUnion C D) :=
  ⟨(disjointUnionEquiv A B).symm.trans
      ((Equiv.sumCongr f.toEquiv g.toEquiv).trans (disjointUnionEquiv C D)),
    sumMap_smooth f.smooth_toFun g.smooth_toFun, sumMap_smooth f.smooth_invFun g.smooth_invFun⟩

theorem bordantSymm : bordantSymmType := by
  intro d A B h
  change HasBordism d A.manifold B.manifold at h
  change HasBordism d B.manifold A.manifold
  obtain ⟨W, t, k, S, hW, T, hs, hi, ⟨f⟩⟩ := h
  exact ⟨W, t, k, S, hW, T, hs, hi, ⟨finiteDiffeomorph_trans f (disjointUnionComm _ _)⟩⟩

private def intervalLeftChart : ModelChart 1 .halfSpace unitInterval where
  toFun t := ⟨fun _ => t.val, t.property.1⟩
  invFun z := ⟨min (z.val (Fin.last 0)) 1,
    le_min z.property zero_le_one, min_le_right _ _⟩
  source := {t | t.val < 1}
  target := {z | z.val (Fin.last 0) < 1}
  map_source' := fun _ ht => ht
  map_target' z hz := by
    change z.val (Fin.last 0) < 1 at hz
    exact (min_le_left _ (1 : ℝ)).trans_lt hz
  left_inv' t _ := Subtype.ext (min_eq_left t.property.2)
  right_inv' z hz := Subtype.ext (funext fun i => by
    have hi : i = Fin.last 0 := Subsingleton.elim _ _
    subst i
    exact min_eq_left hz.le)
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt ((continuous_apply _).comp continuous_subtype_val) continuous_const
  continuousOn_toFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _
    |>.continuousOn
  continuousOn_invFun :=
    (((continuous_apply _).comp continuous_subtype_val).min continuous_const).subtype_mk _
      |>.continuousOn

private noncomputable def intervalChart : Bool → ModelChart 1 .halfSpace unitInterval
  | false => intervalLeftChart
  | true => unitInterval.symmHomeomorph.toOpenPartialHomeomorph.trans intervalLeftChart

private theorem intervalChart_coords (s : Bool) (t : unitInterval) :
    (intervalChart s t).val = if s then 1 - (fun _ : Fin 1 => t.val) else (fun _ : Fin 1 => t.val) := by
  cases s <;> rfl

private theorem intervalChart_compatible (s t : Bool) :
    AtlasData.ContDiffCompatible ⊤ (intervalChart s) (intervalChart t) := by
  have germ (b c : Bool) (x : unitInterval) :
      MapData.ChartContDiffAt ⊤ (intervalChart b) (intervalChart c) id x := by
    let F : Euclidean 1 → Euclidean 1 := if b = c then id else fun z => 1 - z
    have hF : ContDiff ℝ ∞ F := by
      by_cases h : b = c
      · simpa only [F, ite_eq_left h] using (contDiff_id : ContDiff ℝ ∞ (id : Euclidean 1 → _))
      · simpa only [F, ite_eq_right h] using
          (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ (fun z : Euclidean 1 => 1 - z))
    refine ⟨univ, isOpen_univ, mem_univ _, F, hF.contDiffOn, Filter.Eventually.of_forall ?_⟩
    intro y
    cases b <;> cases c <;> simp [intervalChart_coords, F]
  exact contDiffCompatible_of_germs (fun x _ _ => germ s t x) (fun x _ _ => germ t s x)

private theorem intervalCharts_smooth :
    AtlasData.IsContDiffAtlas ⊤ (range intervalChart) := by
  constructor
  · intro t
    by_cases ht : t.val < 1
    · exact ⟨intervalChart false, mem_range_self false, ht⟩
    · have ht' : t.val = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
      refine ⟨intervalChart true, mem_range_self true, ?_⟩
      change t ∈ Set.univ ∩ {x | (unitInterval.symm x).val < 1}
      refine ⟨mem_univ _, ?_⟩
      change 1 - t.val < 1
      rw [ht', sub_self]
      exact zero_lt_one
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact intervalChart_compatible s t

private noncomputable def intervalManifold : Manifold 1 .halfSpace unitInterval :=
  ⟨⟨inferInstance, inferInstance, range intervalChart, intervalCharts_smooth.1⟩,
    ⟨maximalExtension ⊤ (range intervalChart), maximalExtension_isMaximal intervalCharts_smooth⟩⟩

private theorem intervalChart_mem (s : Bool) :
    intervalChart s ∈ intervalManifold.smoothStructure.val :=
  subset_maximalExtension intervalCharts_smooth (mem_range_self s)

private def endpoint : Bool → unitInterval
  | false => 0
  | true => 1

private theorem endpoint_chart_source (b : Bool) : endpoint b ∈ (intervalChart b).source := by
  cases b
  · change (0 : ℝ) < 1
    exact zero_lt_one
  · exact ⟨mem_univ _, by change 1 - (1 : ℝ) < 1; rw [sub_self]; exact zero_lt_one⟩

private theorem intervalChart_last_eq_zero (b : Bool) (t : unitInterval) :
    (intervalChart b t).val (Fin.last 0) = 0 ↔ t = endpoint b := by
  cases b
  · change t.val = 0 ↔ t = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · change 1 - t.val = 0 ↔ t = 1
    rw [sub_eq_zero, eq_comm]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private noncomputable def cylinderCoordinates (d : ℕ) :
    ProductCoordinates d .euclidean 1 .halfSpace .halfSpace where
  linearEquiv := appendCoordinates d 1
  mem_model z := by
    have h := appendCoordinates_natAdd d 1 z (Fin.last 0)
    change 0 ≤ appendCoordinates d 1 z (Fin.last d) ↔ True ∧ 0 ≤ z.2 (Fin.last 0)
    rw [show (Fin.last 0).natAdd d = Fin.last d from rfl] at h
    simp only [h, true_and]

private noncomputable def cylinderChart {d : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ModelChart d .euclidean M) (b : Bool) :
    ModelChart (d + 1) .halfSpace (M × unitInterval) :=
  productChart (cylinderCoordinates d) c (intervalChart b)

private theorem cylinderChart_source {d : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ModelChart d .euclidean M) (b : Bool) :
    (cylinderChart c b).source = c.source ×ˢ (intervalChart b).source :=
  productChart_source _ _ _

private theorem cylinderChart_horizontal {d : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ModelChart d .euclidean M) (b : Bool) (p : M × unitInterval) (i : Fin d) :
    (cylinderChart c b p).val i.castSucc = (c p.1).val i :=
  appendCoordinates_castAdd d 1 _ i

private theorem cylinderChart_face {d : ℕ} {M : Type u} [TopologicalSpace M]
    (c : ModelChart d .euclidean M) (b : Bool) (p : M × unitInterval) :
    (cylinderChart c b p).val ∈ BoundaryData.modelFace (d + 1) .halfSpace ↔ p.2 = endpoint b := by
  have h := appendCoordinates_natAdd d 1 ((c p.1).val, (intervalChart b p.2).val) (Fin.last 0)
  rw [show (Fin.last 0).natAdd d = Fin.last d from rfl] at h
  change appendCoordinates d 1 ((c p.1).val, (intervalChart b p.2).val) (Fin.last d) = 0 ↔ _
  rw [h, intervalChart_last_eq_zero]

private noncomputable def cylinderManifold {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) : Manifold (d + 1) .halfSpace (M × unitInterval) :=
  letI : T2Space M := S.topologicalManifold.hausdorff
  letI : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let A := productAtlas (cylinderCoordinates d) S.smoothStructure.val
    intervalManifold.smoothStructure.val
  let hA := productAtlas_isContDiffAtlas (cylinderCoordinates d) ⊤ _ _
    S.smoothStructure.property.1 intervalManifold.smoothStructure.property.1
  ⟨⟨inferInstance, inferInstance, A, hA.1⟩,
    ⟨maximalExtension ⊤ A, maximalExtension_isMaximal hA⟩⟩

private theorem cylinderChart_mem {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) {c : ModelChart d .euclidean M}
    (hc : c ∈ S.smoothStructure.val) (b : Bool) :
    cylinderChart c b ∈ (cylinderManifold S).smoothStructure.val :=
  subset_maximalExtension (productAtlas_isContDiffAtlas (cylinderCoordinates d) ⊤ _ _
      S.smoothStructure.property.1 intervalManifold.smoothStructure.property.1)
    ⟨c, hc, intervalChart b, intervalChart_mem b, rfl⟩

private theorem cylinderBoundary_iff {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) (p : M × unitInterval) :
    p ∈ boundary (cylinderManifold S) ↔ ∃ b, p.2 = endpoint b := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.1
  constructor
  · intro h
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := intervalCharts_smooth.1 p.2
    have hsrc : p ∈ (cylinderChart c b).source := (cylinderChart_source c b).symm ▸ ⟨hp, hb⟩
    have hf := (intrinsicBoundary_iff_chart (cylinderManifold S) (cylinderChart c b)
      (cylinderChart_mem S hc b) p hsrc).mp h
    exact ⟨b, (cylinderChart_face c b p).mp hf⟩
  · rintro ⟨b, hb⟩
    refine ⟨cylinderChart c b, cylinderChart_mem S hc b, ?_, (cylinderChart_face c b p).mpr hb⟩
    rw [cylinderChart_source]
    exact ⟨hp, hb.symm ▸ endpoint_chart_source b⟩

private theorem endpoint_injective : Function.Injective endpoint := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have h' : (0 : ℝ) = 1 := congrArg Subtype.val h
    exact (zero_ne_one h').elim
  · have h' : (1 : ℝ) = 0 := congrArg Subtype.val h
    exact (one_ne_zero h').elim
  · rfl

private theorem endpoint_mem_chart (a b : Bool) :
    endpoint a ∈ (intervalChart b).source ↔ a = b := by
  cases a <;> cases b
  · exact iff_of_true (endpoint_chart_source _) rfl
  · change ((0 : unitInterval) ∈ univ ∩ {x | (unitInterval.symm x).val < 1}) ↔ _
    simp
  · change ((1 : ℝ) < 1) ↔ _
    simp
  · exact iff_of_true (endpoint_chart_source _) rfl

private def cylinderEnd {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) (b : Bool) (x : M) : boundary (cylinderManifold S) :=
  ⟨(x, endpoint b), (cylinderBoundary_iff S _).mpr ⟨b, rfl⟩⟩

private def twoCopies {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) : FiniteManifold.{u} :=
  ⟨2, fun _ => M, fun _ => inferInstance, fun _ => d, fun _ => .euclidean, fun _ => S⟩

private theorem cylinderEndChart {d : ℕ} {M : Type u} [TopologicalSpace M]
    {S : Manifold d .euclidean M}
    {T : Manifold d .euclidean (boundary (cylinderManifold S))}
    (hT : HasInducedBoundaryCharts (d + 1) (cylinderManifold S) T)
    {c : ModelChart d .euclidean M} (hc : c ∈ S.smoothStructure.val)
    {x : M} (hx : x ∈ c.source) (b : Bool) :
    ∃ e ∈ T.smoothStructure.val, cylinderEnd S b x ∈ e.source ∧
      ∀ p ∈ e.source, (e p).val = (c p.val.1).val := by
  let q := cylinderEnd S b x
  have hq : q.val ∈ (cylinderChart c b).source := by
    rw [cylinderChart_source]
    exact ⟨hx, endpoint_chart_source b⟩
  obtain ⟨e, he, hsrc, _, hcoord⟩ := hT _ (cylinderChart_mem S hc b) ⟨⟨q, hq⟩⟩
  exact ⟨e, he, hsrc.symm ▸ hq, fun p hp => funext fun i =>
    (hcoord p hp i).trans (cylinderChart_horizontal c b p.val i)⟩

private noncomputable def cylinderEndsEquiv {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) :
    (twoCopies S).Carrier ≃ boundary (cylinderManifold S) := by
  classical
  refine Equiv.ofBijective (fun p => cylinderEnd S (finTwoEquiv p.1) p.2) ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hp := congrArg Subtype.val h
    have hij := finTwoEquiv.injective (endpoint_injective (congrArg Prod.snd hp))
    change i = j at hij
    subst j
    exact congrArg (Sigma.mk i) (congrArg Prod.fst hp)
  · intro p
    obtain ⟨b, h⟩ := (cylinderBoundary_iff S p.val).mp p.property
    refine ⟨⟨finTwoEquiv.symm b, p.val.1⟩, Subtype.ext ?_⟩
    exact Prod.ext rfl ((congrArg endpoint (finTwoEquiv.apply_symm_apply b)).trans h.symm)

private theorem cylinderEnd_near {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) (b : Bool) (x : M) :
    ∀ᶠ p in 𝓝 (cylinderEnd S b x), p.val.2 = endpoint b := by
  have hc : Continuous (fun p : boundary (cylinderManifold S) => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hb := hc.continuousAt (x := cylinderEnd S b x) |>.eventually
    ((intervalChart b).open_source.mem_nhds (endpoint_chart_source b))
  filter_upwards [hb] with p hp
  obtain ⟨a, ha⟩ := (cylinderBoundary_iff S p.val).mp p.property
  have h := (endpoint_mem_chart a b).mp (ha ▸ hp)
  exact ha.trans (congrArg endpoint h)

private noncomputable def cylinderEndsDiffeomorph {d : ℕ} {M : Type u} [TopologicalSpace M]
    {S : Manifold d .euclidean M}
    {T : Manifold d .euclidean (boundary (cylinderManifold S))}
    (hT : HasInducedBoundaryCharts (d + 1) (cylinderManifold S) T) :
    (twoCopies S).Diffeomorph (onePiece T) := by
  let e := cylinderEndsEquiv S
  let f : (twoCopies S).Carrier ≃ (onePiece T).Carrier :=
    e.trans
      ⟨fun p => ⟨(0 : Fin 1), p⟩, fun p => p.2, fun _ => rfl, by
        rintro ⟨i, p⟩
        have hi : (0 : Fin 1) = i := Subsingleton.elim _ _
        subst i
        rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro i x
    let b := finTwoEquiv i
    refine ⟨(0 : Fin 1), cylinderEnd S b, ?_, Filter.EventuallyEq.rfl⟩
    have ht : Continuous (cylinderEnd S b) :=
      (continuous_id.prodMk continuous_const).subtype_mk _
    obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨a, ha, hxa, hcoord⟩ := cylinderEndChart hT hc hx b
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 _ _).mpr
    refine ⟨ht.continuousAt, c, hc, a, ha, hx, hxa, ?_⟩
    refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
    filter_upwards [ht.continuousAt.eventually (a.open_source.mem_nhds hxa)] with y hy
    exact (hcoord _ hy).symm
  · intro i p
    obtain ⟨b, hb⟩ := (cylinderBoundary_iff S p.val).mp p.property
    let j := finTwoEquiv.symm b
    let g (z : boundary (cylinderManifold S)) : M := z.val.1
    have hcp : Continuous g := continuous_fst.comp continuous_subtype_val
    have hpe : cylinderEnd S b (g p) = p := Subtype.ext (Prod.ext rfl hb.symm)
    obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 (g p)
    obtain ⟨a, ha, hxa, hcoord⟩ := cylinderEndChart hT hc hx b
    rw [hpe] at hxa
    refine ⟨j, g, ?_, ?_⟩
    · apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ T.smoothStructure.property.1
        S.smoothStructure.property.1 _ _).mpr
      refine ⟨hcp.continuousAt, a, ha, c, hc, hxa, hx, ?_⟩
      refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
      filter_upwards [a.open_source.mem_nhds hxa] with z hz
      exact hcoord z hz
    · have hn := cylinderEnd_near S b (g p)
      rw [hpe] at hn
      filter_upwards [hn] with z hz
      change ↥(boundary (cylinderManifold S)) at z
      change e.symm z = ⟨j, g z⟩
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact Prod.ext rfl (hz.trans (congrArg endpoint (finTwoEquiv.apply_symm_apply b)).symm)

private def twoCopiesDiffeomorph {d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold d .euclidean M) :
    (twoCopies S).Diffeomorph (disjointUnion (onePiece S) (onePiece S)) := by
  refine relabelDiffeomorph (Equiv.refl (Fin 2)) ?_
  intro i
  change (getPiece (twoCopies S) i) = unionPiece (onePiece S) (onePiece S) i
  refine Fin.addCases (motive := fun i : Fin (1 + 1) =>
    getPiece (twoCopies S) i = unionPiece (onePiece S) (onePiece S) i) ?_ ?_ i
  · intro j
    exact (unionPiece_left (onePiece S) (onePiece S) j).symm
  · intro j
    exact (unionPiece_right (onePiece S) (onePiece S) j).symm

/-- A cylinder gives a bordism between diffeomorphic representatives. -/
theorem bordant_of_diffeomorph {d : ℕ} {A B : Representative d}
    (f : A.manifold.Diffeomorph B.manifold) : Bordant A B := by
  obtain ⟨S, hS, ⟨h⟩⟩ := realize A
  let := hS.1
  let P := cylinderManifold S
  obtain ⟨T, hs, ht⟩ := boundaryAtlasExists P
  let e := finiteDiffeomorph_trans (finiteDiffeomorph_symm (cylinderEndsDiffeomorph ht))
    (twoCopiesDiffeomorph S)
  let hA := finiteDiffeomorph_symm h
  let hB := finiteDiffeomorph_trans hA f
  exact ⟨_, inferInstance, .halfSpace, P, inferInstance, T, hs, ht,
    ⟨finiteDiffeomorph_trans e (disjointUnionDiffeomorph hA hB)⟩⟩

private def finiteDiffeomorph_refl (A : FiniteManifold.{u}) : A.Diffeomorph A :=
  relabelDiffeomorph (Equiv.refl _) (fun _ => rfl)

theorem bordantRefl : bordantReflType := by
  intro d A
  exact bordant_of_diffeomorph (finiteDiffeomorph_refl A.manifold)

private def disjointUnionEmptyRight (A : FiniteManifold.{0}) (d : ℕ) :
    (disjointUnion A (empty d).manifold).Diffeomorph A := by
  refine relabelDiffeomorph (Equiv.refl (Fin A.count)) ?_
  intro i
  change unionPiece A (empty d).manifold i = getPiece A i
  exact Fin.addCases (motive := fun i : Fin (A.count + 0) =>
      unionPiece A (empty d).manifold i = getPiece A i)
    (fun j => unionPiece_left A (empty d).manifold j)
    (fun j => j.elim0) i

theorem doubleBounds : doubleBoundsType := by
  intro d A
  have h : HasBordism d A.manifold A.manifold := bordantRefl A
  obtain ⟨W, t, k, S, hW, T, hs, hi, ⟨f⟩⟩ := h
  have e : ((sum A A).manifold).Diffeomorph (disjointUnion A.manifold A.manifold) := by
    exact (sumManifold A A).symm ▸ finiteDiffeomorph_refl (disjointUnion A.manifold A.manifold)
  let g := finiteDiffeomorph_trans (disjointUnionEmptyRight (sum A A).manifold d) e
  exact ⟨W, t, k, S, hW, T, hs, hi, ⟨finiteDiffeomorph_trans f (finiteDiffeomorph_symm g)⟩⟩

private theorem classOf_eq_iff_of_trans (htrans : bordantTransType) {d : ℕ}
    (A B : Representative d) :
    classOf A = classOf B ↔ HasBordism d A.manifold B.manifold :=
  classOf_eq_iff_of_equivalence ⟨bordantRefl, bordantSymm, htrans⟩ A B

private theorem classOf_sum_assoc {d : ℕ} (A B C : Representative d) :
    classOf (sum (sum A B) C) = classOf (sum A (sum B C)) := by
  apply classOf_eq_of_bordant
  apply bordant_of_diffeomorph
  have h₁ := (sumManifold (sum A B) C).trans
    (congrArg (fun P => disjointUnion P C.manifold) (sumManifold A B))
  have h₂ := (sumManifold A (sum B C)).trans
    (congrArg (disjointUnion A.manifold) (sumManifold B C))
  exact cast (congrArg₂ FiniteManifold.Diffeomorph h₁.symm h₂.symm)
    (disjointUnionAssoc A.manifold B.manifold C.manifold)

private theorem classOf_sum_comm {d : ℕ} (A B : Representative d) :
    classOf (sum A B) = classOf (sum B A) := by
  apply classOf_eq_of_bordant
  apply bordant_of_diffeomorph
  exact cast (congrArg₂ FiniteManifold.Diffeomorph (sumManifold A B).symm (sumManifold B A).symm)
    (disjointUnionComm A.manifold B.manifold)

private theorem classOf_sum_empty {d : ℕ} (A : Representative d) :
    classOf (sum A (empty d)) = classOf A := by
  apply classOf_eq_of_bordant
  apply bordant_of_diffeomorph
  exact cast (congrArg (fun P => P.Diffeomorph A.manifold) (sumManifold A (empty d)).symm)
    (disjointUnionEmptyRight A.manifold d)

private theorem classOf_sum_self {d : ℕ} (A : Representative d) :
    classOf (sum A A) = classOf (empty d) :=
  classOf_eq_of_bordant (doubleBounds A)

/-- The algebraic descent once disjoint union is known to preserve geometric bordism. -/
private theorem vectorSpace_of_bordantSum (hSum : bordantSumType) : vectorSpaceType := by
  intro d
  let add : N d → N d → N d := Quot.map₂ (@sum d)
    (fun A _ _ h => hSum (bordantRefl A) h) (fun _ _ B h => hSum h (bordantRefl B))
  let zero := classOf (empty d)
  let : Add (N d) := ⟨add⟩
  let : Zero (N d) := ⟨zero⟩
  let : Neg (N d) := ⟨id⟩
  have ha (A B : Representative d) : add (classOf A) (classOf B) = classOf (sum A B) :=
    rfl
  have hd (x : N d) : add x x = zero := by
    obtain ⟨A, rfl⟩ := classOfSurjective d x
    exact classOf_sum_self A
  let G : AddCommGroup (N d) := by
    refine {
      add := add
      zero := zero
      neg := id
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := ?_
      zero_add := ?_
      add_zero := ?_
      add_comm := ?_
      neg_add_cancel := hd }
    · intro x y z
      obtain ⟨A, rfl⟩ := classOfSurjective d x
      obtain ⟨B, rfl⟩ := classOfSurjective d y
      obtain ⟨C, rfl⟩ := classOfSurjective d z
      exact classOf_sum_assoc A B C
    · intro x
      obtain ⟨A, rfl⟩ := classOfSurjective d x
      exact (classOf_sum_comm (empty d) A).trans (classOf_sum_empty A)
    · intro x
      obtain ⟨A, rfl⟩ := classOfSurjective d x
      exact classOf_sum_empty A
    · intro x y
      obtain ⟨A, rfl⟩ := classOfSurjective d x
      obtain ⟨B, rfl⟩ := classOfSurjective d y
      exact classOf_sum_comm A B
  let _ : AddCommGroup (N d) := G
  refine ⟨G, ⟨AddCommGroup.zmodModule ?_⟩, rfl, fun A B => (ha A B).symm, hd⟩
  intro x
  exact (two_nsmul x).trans (hd x)


private local instance modelSpaceNonempty (k : ℕ) (a : ModelKind) :
    Nonempty (ModelData.ModelSpace k a) :=
  ⟨⟨0, by cases a <;> cases k <;> simp [ModelData.modelSet, ModelData.halfSpaceSet]⟩⟩

section SigmaManifold

open Topology

variable {r n : ℕ} {a : ModelKind} {M : Fin r → Type u} [∀ i, TopologicalSpace (M i)]
  (S : (i : Fin r) → Manifold n a (M i))

private noncomputable def sigmaChart (i : Fin r) (c : ModelChart n a (M i)) :
    ModelChart n a (Σ j, M j) :=
  c.lift_openEmbedding IsOpenEmbedding.sigmaMk

private theorem sigmaChart_source {i : Fin r} (c : ModelChart n a (M i)) :
    (sigmaChart i c).source = Sigma.mk i '' c.source :=
  c.lift_openEmbedding_source IsOpenEmbedding.sigmaMk

private theorem sigmaChart_source_same {i : Fin r} {c : ModelChart n a (M i)} {x : M i} :
    (⟨i, x⟩ : Σ j, M j) ∈ (sigmaChart i c).source ↔ x ∈ c.source := by
  rw [sigmaChart_source]
  exact ⟨fun ⟨y, hy, h⟩ => sigma_mk_injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem sigmaChart_source_index {i j : Fin r} {c : ModelChart n a (M i)} {x : M j}
    (h : (⟨j, x⟩ : Σ j, M j) ∈ (sigmaChart i c).source) : i = j := by
  rw [sigmaChart_source] at h
  obtain ⟨y, _, hy⟩ := h
  exact congrArg Sigma.fst hy

private theorem sigmaChart_apply {i : Fin r} (c : ModelChart n a (M i)) (x : M i) :
    sigmaChart i c ⟨i, x⟩ = c x :=
  c.lift_openEmbedding_apply IsOpenEmbedding.sigmaMk

private def sigmaCharts : Set (ModelChart n a (Σ j, M j)) :=
  {c | ∃ i, ∃ b ∈ (S i).smoothStructure.val, c = sigmaChart i b}

private theorem sigmaCharts_smooth : AtlasData.IsContDiffAtlas ⊤ (sigmaCharts S) := by
  constructor
  · rintro ⟨i, x⟩
    obtain ⟨c, hc, hx⟩ := (S i).smoothStructure.property.1.1 x
    exact ⟨sigmaChart i c, ⟨i, c, hc, rfl⟩, sigmaChart_source_same.mpr hx⟩
  · rintro _ ⟨i, b, hb, rfl⟩ _ ⟨j, c, hc, rfl⟩
    by_cases h : i = j
    · subst j
      simpa only [AtlasData.ContDiffCompatible, sigmaChart,
        OpenPartialHomeomorph.lift_openEmbedding_trans] using
        (S i).smoothStructure.property.1.2 b hb c hc
    · apply contDiffCompatible_of_germs
      · rintro ⟨k, x⟩ h₁ h₂
        exact (h ((sigmaChart_source_index h₁).trans (sigmaChart_source_index h₂).symm)).elim
      · rintro ⟨k, x⟩ h₂ h₁
        exact (h ((sigmaChart_source_index h₁).trans (sigmaChart_source_index h₂).symm)).elim

private noncomputable def sigmaManifold : Manifold n a (Σ j, M j) :=
  letI (i : Fin r) : T2Space (M i) := (S i).topologicalManifold.hausdorff
  letI (i : Fin r) : SecondCountableTopology (M i) :=
    (S i).topologicalManifold.secondCountable
  let h := sigmaCharts_smooth S
  ⟨⟨inferInstance, inferInstance, sigmaCharts S, h.1⟩,
    ⟨maximalExtension ⊤ (sigmaCharts S), maximalExtension_isMaximal h⟩⟩

private theorem sigmaChart_mem {i : Fin r} {c : ModelChart n a (M i)}
    (hc : c ∈ (S i).smoothStructure.val) :
    sigmaChart i c ∈ (sigmaManifold S).smoothStructure.val :=
  subset_maximalExtension (sigmaCharts_smooth S) ⟨i, c, hc, rfl⟩

private theorem sigmaBoundary_iff (i : Fin r) (x : M i) :
    (⟨i, x⟩ : Σ j, M j) ∈ boundary (sigmaManifold S) ↔ x ∈ boundary (S i) := by
  obtain ⟨c, hc, hx⟩ := (S i).smoothStructure.property.1.1 x
  rw [intrinsicBoundary_iff_chart _ _ (sigmaChart_mem S hc) _ (sigmaChart_source_same.mpr hx),
    intrinsicBoundary_iff_chart _ _ hc _ hx, sigmaChart_apply]

end SigmaManifold

section SigmaBoundary

open Topology

variable {r d : ℕ} {a : ModelKind} {M : Fin r → Type u} [∀ i, TopologicalSpace (M i)]
  (S : (i : Fin r) → Manifold (d + 1) a (M i))
  (B : (i : Fin r) → Manifold d .euclidean (boundary (S i)))

private noncomputable def boundaryPieces : FiniteManifold.{u} :=
  ⟨r, fun i => boundary (S i), fun _ => inferInstance, fun _ => d, fun _ => .euclidean, B⟩

private noncomputable def sigmaBoundaryInclusion (i : Fin r)
    (x : boundary (S i)) : boundary (sigmaManifold S) :=
  ⟨⟨i, x.val⟩, (sigmaBoundary_iff S i x.val).mpr x.property⟩

private theorem sigmaBoundaryOpenEmbedding (i : Fin r) :
    IsOpenEmbedding (sigmaBoundaryInclusion S i) := by
  let U := boundary (sigmaManifold S)
  have he : boundary (S i) = Sigma.mk i ⁻¹' U :=
    Set.ext fun x => (sigmaBoundary_iff S i x).symm
  let e := Homeomorph.setCongr he
  exact ((IsOpenEmbedding.sigmaMk (i := i)).restrictPreimage U).comp e.isOpenEmbedding

private theorem sigmaBoundaryChart {U : Manifold d .euclidean (boundary (sigmaManifold S))}
    (hU : HasInducedBoundaryCharts (d + 1) (sigmaManifold S) U)
    (hB : ∀ i, HasInducedBoundaryCharts (d + 1) (S i) (B i))
    (i : Fin r) (x : boundary (S i)) :
    ∃ b ∈ (B i).smoothStructure.val, ∃ c ∈ U.smoothStructure.val,
      x ∈ b.source ∧ sigmaBoundaryInclusion S i x ∈ c.source ∧
      ∀ y ∈ b.source, (c (sigmaBoundaryInclusion S i y)).val = (b y).val := by
  obtain ⟨a, ha, hx⟩ := (S i).smoothStructure.property.1.1 x.val
  have hsrc : (sigmaBoundaryInclusion S i x).val ∈ (sigmaChart i a).source :=
    sigmaChart_source_same.mpr hx
  obtain ⟨b, hb, hbs, _, hbcoord⟩ := hB i a ha ⟨⟨x, hx⟩⟩
  obtain ⟨c, hc, hcs, _, hccoord⟩ :=
    hU (sigmaChart i a) (sigmaChart_mem S ha) ⟨⟨sigmaBoundaryInclusion S i x, hsrc⟩⟩
  refine ⟨b, hb, c, hc, hbs.symm ▸ hx, hcs.symm ▸ hsrc, ?_⟩
  intro y hy
  have hy' : y ∈ Subtype.val ⁻¹' a.source := hbs ▸ hy
  have hys' : sigmaBoundaryInclusion S i y ∈ Subtype.val ⁻¹' (sigmaChart i a).source :=
    sigmaChart_source_same.mpr hy'
  have hys : sigmaBoundaryInclusion S i y ∈ c.source := hcs.symm ▸ hys'
  funext j
  rw [hccoord _ hys j, hbcoord y hy j]
  exact congrFun (congrArg Subtype.val (sigmaChart_apply a y.val)) j.castSucc

private noncomputable def sigmaBoundaryEquiv : (boundaryPieces S B).Carrier ≃ boundary (sigmaManifold S) :=
  ⟨fun p => sigmaBoundaryInclusion S p.1 p.2,
    fun p => ⟨p.val.1, ⟨p.val.2, (sigmaBoundary_iff S _ _).mp p.property⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sigmaBoundaryDiffeomorph
    {U : Manifold d .euclidean (boundary (sigmaManifold S))}
    (hU : HasInducedBoundaryCharts (d + 1) (sigmaManifold S) U)
    (hB : ∀ i, HasInducedBoundaryCharts (d + 1) (S i) (B i)) :
    (boundaryPieces S B).Diffeomorph (onePiece U) := by
  let e := sigmaBoundaryEquiv S B
  let f : (boundaryPieces S B).Carrier ≃ (onePiece U).Carrier :=
    e.trans
      ⟨fun p => ⟨(0 : Fin 1), p⟩, fun p => p.2, fun _ => rfl, by
        rintro ⟨i, p⟩
        have hi : (0 : Fin 1) = i := Subsingleton.elim _ _
        subst i
        rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro i x
    change Fin r at i
    change ↥(boundary (S i)) at x
    let q := sigmaBoundaryInclusion S i
    have hq := (sigmaBoundaryOpenEmbedding S i).continuous
    obtain ⟨b, hb, c, hc, hx, hqx, hcoord⟩ := sigmaBoundaryChart S B hU hB i x
    refine ⟨(0 : Fin 1), q, ?_, Filter.EventuallyEq.rfl⟩
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ (B i).smoothStructure.property.1
      U.smoothStructure.property.1 _ _).mpr
    refine ⟨hq.continuousAt, b, hb, c, hc, hx, hqx,
      univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
    filter_upwards [b.open_source.mem_nhds hx] with y hy
    exact (hcoord y hy).symm
  · intro _ p
    change ↥(boundary (sigmaManifold S)) at p
    let i : Fin r := (e.symm p).1
    let x : boundary (S i) := (e.symm p).2
    let q := sigmaBoundaryInclusion S i
    have hp : q x = p := e.apply_symm_apply p
    have hq := sigmaBoundaryOpenEmbedding S i
    let : Nonempty (boundary (S i)) := ⟨x⟩
    let F := hq.toOpenPartialHomeomorph q
    have hF : F.symm p = x := hp ▸ hq.toOpenPartialHomeomorph_left_inv
    have hpF : p ∈ F.target := by
      exact (IsOpenEmbedding.toOpenPartialHomeomorph_target q hq).symm ▸
        (show p ∈ range q from ⟨x, hp⟩)
    have hNear : ∀ᶠ z in 𝓝 p, q (F.symm z) = z :=
      Filter.mem_of_superset (F.open_target.mem_nhds hpF) fun z hz => F.right_inv hz
    obtain ⟨b, hb, c, hc, hx, hqx, hcoord⟩ := sigmaBoundaryChart S B hU hB i x
    change q x ∈ c.source at hqx
    rw [hp] at hqx
    refine ⟨i, F.symm, ?_, ?_⟩
    · have hcont := F.continuousAt_symm hpF
      apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ U.smoothStructure.property.1
        (B i).smoothStructure.property.1 _ _).mpr
      refine ⟨hcont, c, hc, b, hb, hqx, hF.symm ▸ hx,
        univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
      filter_upwards [hNear, hcont.eventually (b.open_source.mem_nhds (hF.symm ▸ hx))]
        with z hz hz'
      exact (congrArg (fun y => (c y).val) hz).symm.trans (hcoord (F.symm z) hz')
    · filter_upwards [hNear] with z hz
      exact e.injective ((e.apply_symm_apply z).trans hz.symm)

end SigmaBoundary

private theorem hasBordism_changeEnds {d : ℕ} {A B C D : FiniteManifold.{0}}
    (h : HasBordism d A B) (e : A.Diffeomorph C) (f : B.Diffeomorph D) :
    HasBordism d C D := by
  obtain ⟨W, t, k, S, hW, T, hs, hi, ⟨g⟩⟩ := h
  exact ⟨W, t, k, S, hW, T, hs, hi,
    ⟨finiteDiffeomorph_trans g (disjointUnionDiffeomorph e f)⟩⟩

private def disjointUnionInterchange (A B C D : FiniteManifold.{0}) :
    (disjointUnion (disjointUnion A B) (disjointUnion C D)).Diffeomorph
      (disjointUnion (disjointUnion A C) (disjointUnion B D)) := by
  let h₁ := disjointUnionAssoc A B (disjointUnion C D)
  let h₂ := disjointUnionDiffeomorph (finiteDiffeomorph_refl A)
    (finiteDiffeomorph_symm (disjointUnionAssoc B C D))
  let h₃ := disjointUnionDiffeomorph (finiteDiffeomorph_refl A)
    (disjointUnionDiffeomorph (disjointUnionComm B C) (finiteDiffeomorph_refl D))
  let h₄ := disjointUnionDiffeomorph (finiteDiffeomorph_refl A) (disjointUnionAssoc C B D)
  let h₅ := finiteDiffeomorph_symm (disjointUnionAssoc A C (disjointUnion B D))
  exact finiteDiffeomorph_trans h₁ (finiteDiffeomorph_trans h₂
    (finiteDiffeomorph_trans h₃ (finiteDiffeomorph_trans h₄ h₅)))

private structure BordismPiece (d : ℕ) (k : ModelKind) where
  carrier : Type
  topology : TopologicalSpace carrier
  compact : @CompactSpace carrier topology
  atlas : @Manifold (d + 1) k carrier topology
  face : @Manifold d .euclidean (boundary atlas) (by letI := topology; infer_instance)
  isFace : @HasInducedBoundaryCharts k carrier topology (d + 1) atlas face

set_option backward.isDefEq.respectTransparency false in
private theorem hasBordism_disjointUnion_sameKind {d : ℕ} {k : ModelKind}
    {W V : Type} [TopologicalSpace W] [TopologicalSpace V] [CompactSpace W] [CompactSpace V]
    {A B C D : FiniteManifold.{0}}
    (S : Manifold (d + 1) k W) (T : Manifold (d + 1) k V)
    (S' : Manifold d .euclidean (boundary S)) (T' : Manifold d .euclidean (boundary T))
    (hS : HasInducedBoundaryCharts (d + 1) S S') (hT : HasInducedBoundaryCharts (d + 1) T T')
    (e : (onePiece S').Diffeomorph (disjointUnion A B))
    (f : (onePiece T').Diffeomorph (disjointUnion C D)) :
    HasBordism d (disjointUnion A C) (disjointUnion B D) := by
  let parts (i : Fin 2) : BordismPiece d k :=
    match i.val with
    | 0 => ⟨W, inferInstance, inferInstance, S, S', hS⟩
    | _ + 1 => ⟨V, inferInstance, inferInstance, T, T', hT⟩
  let X (i : Fin 2) : Type := (parts i).carrier
  let tX (i : Fin 2) : TopologicalSpace (X i) := (parts i).topology
  let (i : Fin 2) : CompactSpace (X i) := (parts i).compact
  let atlases (i : Fin 2) : Manifold (d + 1) k (X i) := (parts i).atlas
  let faces (i : Fin 2) : Manifold d .euclidean (boundary (atlases i)) := (parts i).face
  have hFaces (i : Fin 2) : HasInducedBoundaryCharts (d + 1) (atlases i) (faces i) :=
    (parts i).isFace
  let P := sigmaManifold atlases
  obtain ⟨U, hu, hU⟩ := boundaryAtlasExists P
  let faceDiffeo := sigmaBoundaryDiffeomorph atlases faces hU hFaces
  let pairDiffeo : (boundaryPieces atlases faces).Diffeomorph
      (disjointUnion (onePiece S') (onePiece T')) := by
    refine relabelDiffeomorph (Equiv.refl (Fin 2)) ?_
    intro i
    change Fin (1 + 1) at i
    induction i using Fin.addCases with
    | left j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (unionPiece_left (onePiece S') (onePiece T') (0 : Fin 1)).symm
    | right j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (unionPiece_right (onePiece S') (onePiece T') (0 : Fin 1)).symm
  let g := finiteDiffeomorph_trans (finiteDiffeomorph_symm faceDiffeo) pairDiffeo
  exact ⟨_, inferInstance, k, P, inferInstance, U, hu, hU,
    ⟨finiteDiffeomorph_trans (finiteDiffeomorph_trans g (disjointUnionDiffeomorph e f))
      (disjointUnionInterchange A B C D)⟩⟩

private def emptyDiffeomorph {A B : FiniteManifold.{u}} [IsEmpty A.Carrier] [IsEmpty B.Carrier] :
    A.Diffeomorph B :=
  ⟨Equiv.equivOfIsEmpty _ _, fun i x => isEmptyElim (⟨i, x⟩ : A.Carrier),
    fun i x => isEmptyElim (⟨i, x⟩ : B.Carrier)⟩

private theorem empty_of_euclidean_bordism {d : ℕ} {W : Type} [TopologicalSpace W]
    {A B : FiniteManifold.{0}} {S : Manifold (d + 1) .euclidean W}
    {T : Manifold d .euclidean (boundary S)}
    (f : (onePiece T).Diffeomorph (disjointUnion A B)) :
    IsEmpty A.Carrier ∧ IsEmpty B.Carrier := by
  have contra (p : (disjointUnion A B).Carrier) : False :=
    False.elim (show False from by
      have h : (f.toEquiv.symm p).2.val ∈ intrinsicBoundary S := (f.toEquiv.symm p).2.property
      rw [intrinsicBoundary_euclidean S] at h
      exact h)
  exact ⟨⟨fun p => contra (disjointUnionEquiv A B (.inl p))⟩,
    ⟨fun p => contra (disjointUnionEquiv A B (.inr p))⟩⟩

private def disjointUnionOfEmptyLeft {A : FiniteManifold.{0}} (B : FiniteManifold.{0})
    [IsEmpty A.Carrier] : B.Diffeomorph (disjointUnion A B) := by
  let E := (empty 0).manifold
  let : IsEmpty E.Carrier := emptyManifold 0
  let g := finiteDiffeomorph_symm (disjointUnionEmptyRight B 0)
  let h := disjointUnionComm B E
  exact finiteDiffeomorph_trans (finiteDiffeomorph_trans g h)
    (disjointUnionDiffeomorph emptyDiffeomorph (finiteDiffeomorph_refl B))

private def disjointUnionOfEmptyRight (A : FiniteManifold.{0}) {B : FiniteManifold.{0}}
    [IsEmpty B.Carrier] : A.Diffeomorph (disjointUnion A B) :=
  finiteDiffeomorph_trans (disjointUnionOfEmptyLeft A) (disjointUnionComm B A)

private theorem hasBordism_disjointUnion {d : ℕ} {A B C D : FiniteManifold.{0}}
    (h : HasBordism d A B) (h' : HasBordism d C D) :
    HasBordism d (disjointUnion A C) (disjointUnion B D) := by
  obtain ⟨W, t, k, S, hW, S', hs, hS, ⟨e⟩⟩ := h
  let : TopologicalSpace W := t
  let : CompactSpace W := hW
  cases k with
  | euclidean =>
    obtain ⟨hA, hB⟩ := empty_of_euclidean_bordism e
    exact hasBordism_changeEnds h' (disjointUnionOfEmptyLeft C) (disjointUnionOfEmptyLeft D)
  | halfSpace =>
    obtain ⟨V, t', k, T, hV, T', ht, hT, ⟨f⟩⟩ := h'
    let : TopologicalSpace V := t'
    let : CompactSpace V := hV
    cases k with
    | euclidean =>
      obtain ⟨hC, hD⟩ := empty_of_euclidean_bordism f
      exact hasBordism_changeEnds ⟨W, t, .halfSpace, S, hW, S', hs, hS, ⟨e⟩⟩
        (disjointUnionOfEmptyRight A) (disjointUnionOfEmptyRight B)
    | halfSpace => exact hasBordism_disjointUnion_sameKind S T S' T' hS hT e f

theorem bordantSum : bordantSumType := by
  intro d A B C D h h'
  exact cast (congrArg₂ (HasBordism d) (sumManifold A C).symm (sumManifold B D).symm)
    (hasBordism_disjointUnion h h')

theorem vectorSpace : vectorSpaceType :=
  vectorSpace_of_bordantSum bordantSum


noncomputable instance bordismAddCommGroup (d : ℕ) : AddCommGroup (N d) :=
  Classical.choose (vectorSpace d)

noncomputable instance bordismModule (d : ℕ) : Module (ZMod 2) (N d) :=
  Classical.choice (Classical.choose_spec (vectorSpace d)).1

@[simp] theorem classOf_empty (d : ℕ) : classOf (empty d) = (0 : N d) :=
  (Classical.choose_spec (vectorSpace d)).2.1

@[simp] theorem classOf_sum {d : ℕ} (A B : Representative d) :
    classOf (sum A B) = classOf A + classOf B :=
  (Classical.choose_spec (vectorSpace d)).2.2.1 A B

theorem add_self_eq_zero {d : ℕ} (x : N d) : x + x = 0 :=
  (Classical.choose_spec (vectorSpace d)).2.2.2 x

section BoundaryEnds

open Topology

local instance (P : ManifoldPiece.{u}) : TopologicalSpace (ManifoldPiece.Carrier P) :=
  ManifoldPiece.topology P

private def pieceHomeomorph {P Q : ManifoldPiece.{u}} (h : P = Q) :
    @Homeomorph (ManifoldPiece.Carrier P) (ManifoldPiece.Carrier Q)
      (ManifoldPiece.topology P) (ManifoldPiece.topology Q) := by
  subst Q
  exact Homeomorph.refl _

private theorem pieceHomeomorph_toEquiv {P Q : ManifoldPiece.{u}} (h : P = Q) :
    (pieceHomeomorph h).toEquiv = pieceEquiv h := by
  subst Q
  rfl

set_option backward.isDefEq.respectTransparency false in
private def disjointUnionHomeomorph (A B : FiniteManifold.{u}) :
    A.Carrier ⊕ B.Carrier ≃ₜ (disjointUnion A B).Carrier := by
  let l (i : Fin A.count) : A.Piece i ≃ₜ (disjointUnion A B).Piece (i.castAdd B.count) :=
    pieceHomeomorph (unionPiece_left A B i).symm
  let r (i : Fin B.count) : B.Piece i ≃ₜ (disjointUnion A B).Piece (i.natAdd A.count) :=
    pieceHomeomorph (unionPiece_right A B i).symm
  have hl (i : Fin A.count) : (fun x => disjointUnionEquiv A B (.inl ⟨i, x⟩)) =
      (Sigma.mk (i.castAdd B.count) ∘ l i) := by
    funext x
    exact (disjointUnionEquiv_left A B i x).trans
      (congrArg (Sigma.mk (i.castAdd B.count)) (congrFun
        (congrArg DFunLike.coe (pieceHomeomorph_toEquiv (unionPiece_left A B i).symm)) x).symm)
  have hr (i : Fin B.count) : (fun x => disjointUnionEquiv A B (.inr ⟨i, x⟩)) =
      (Sigma.mk (i.natAdd A.count) ∘ r i) := by
    funext x
    exact (disjointUnionEquiv_right A B i x).trans
      (congrArg (Sigma.mk (i.natAdd A.count)) (congrFun
        (congrArg DFunLike.coe (pieceHomeomorph_toEquiv (unionPiece_right A B i).symm)) x).symm)
  refine (disjointUnionEquiv A B).toHomeomorphOfContinuousOpen ?_ ?_
  · apply continuous_sum_dom.mpr
    constructor
    · apply continuous_sigma
      intro i
      exact (hl i).symm ▸ (continuous_sigmaMk.comp (l i).continuous)
    · apply continuous_sigma
      intro i
      exact (hr i).symm ▸ (continuous_sigmaMk.comp (r i).continuous)
  · apply isOpenMap_sum.mpr
    constructor
    · apply isOpenMap_sigma.mpr
      intro i
      exact (hl i).symm ▸ (isOpenMap_sigmaMk.comp (l i).isOpenMap)
    · apply isOpenMap_sigma.mpr
      intro i
      exact (hr i).symm ▸ (isOpenMap_sigmaMk.comp (r i).isOpenMap)

private def onePieceHomeomorph {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d k M) : (onePiece S).Carrier ≃ₜ M where
  toFun := fun p => p.2
  invFun := fun x => ⟨(0 : Fin 1), x⟩
  left_inv := by
    rintro ⟨i, x⟩
    change Fin 1 at i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_sigma fun _ => continuous_id
  continuous_invFun := @continuous_sigmaMk (Fin 1) (fun _ => M) (fun _ => inferInstance) 0

private def boundaryEndsHomeomorph {d : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : Manifold (d + 1) k M} {T : Manifold d .euclidean (boundary S)}
    {A B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion A B)) :
    A.Carrier ⊕ B.Carrier ≃ₜ boundary S :=
  (disjointUnionHomeomorph A B).trans (f.toHomeomorph.symm.trans (onePieceHomeomorph T))

private theorem end_closedEmbedding {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold (d + 1) k M} {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ boundary S)
    (f : B → A) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (fun b => (e (f b)).val) :=
  (isClosed_intrinsicBoundary S).isClosedEmbedding_subtypeVal.comp (e.isClosedEmbedding.comp hf)

end BoundaryEnds
section BoundaryGluing

open Topology

variable {X Y Z : Type u} (i : Z → X) (j : Z → Y)
  (hi : Function.Injective i) (hj : Function.Injective j)

private def gluedRel : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => ∃ z, i z = x ∧ j z = y
  | .inr y, .inl x => ∃ z, i z = x ∧ j z = y

private def gluedSetoid : Setoid (X ⊕ Y) where
  r := gluedRel i j
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | _) <;> rfl
    · rintro (_ | _) (_ | _) h <;> first | exact h | exact Eq.symm h
    · rintro (x | x) (y | y) (z | z) h₁ h₂
      · exact h₁.trans h₂
      · obtain ⟨a, ha, hb⟩ := h₂
        exact ⟨a, ha.trans h₁.symm, hb⟩
      · obtain ⟨a, ha, hb⟩ := h₁
        obtain ⟨b, hc, hd⟩ := h₂
        have h := hj (hb.trans hd.symm)
        exact ha.symm.trans (congrArg i h |>.trans hc)
      · obtain ⟨a, ha, hb⟩ := h₁
        exact ⟨a, ha, hb.trans h₂⟩
      · obtain ⟨a, ha, hb⟩ := h₁
        exact ⟨a, ha.trans h₂, hb⟩
      · obtain ⟨a, ha, hb⟩ := h₁
        obtain ⟨b, hc, hd⟩ := h₂
        have h := hi (ha.trans hc.symm)
        exact hb.symm.trans (congrArg j h |>.trans hd)
      · obtain ⟨a, ha, hb⟩ := h₂
        exact ⟨a, ha, hb.trans h₁.symm⟩
      · exact h₁.trans h₂

private abbrev GluedSpace := Quotient (gluedSetoid i j hi hj)

private def glueProjection : X ⊕ Y → GluedSpace i j hi hj :=
  Quotient.mk (gluedSetoid i j hi hj)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

omit [TopologicalSpace Z] in
private theorem glueProjection_quotient : IsQuotientMap (glueProjection i j hi hj) :=
  isQuotientMap_quotient_mk'

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
private theorem glueProjection_rel {x y : X ⊕ Y} :
    glueProjection i j hi hj x = glueProjection i j hi hj y ↔ gluedRel i j x y :=
  Quotient.eq

private theorem gluedRel_graph_closed [T2Space X] [T2Space Y] [CompactSpace Z]
    (ci : Continuous i) (cj : Continuous j) :
    IsClosed {p : (X ⊕ Y) × (X ⊕ Y) | gluedRel i j p.1 p.2} := by
  let L : Z → (X ⊕ Y) × (X ⊕ Y) := fun z => (Sum.inl (i z), Sum.inr (j z))
  let R : Z → (X ⊕ Y) × (X ⊕ Y) := fun z => (Sum.inr (j z), Sum.inl (i z))
  have hL : IsClosed (range L) := (isCompact_range
    ((continuous_inl.comp ci).prodMk (continuous_inr.comp cj))).isClosed
  have hR : IsClosed (range R) := (isCompact_range
    ((continuous_inr.comp cj).prodMk (continuous_inl.comp ci))).isClosed
  have he : {p : (X ⊕ Y) × (X ⊕ Y) | gluedRel i j p.1 p.2} =
      diagonal (X ⊕ Y) ∪ range L ∪ range R := by
    ext ⟨x, y⟩
    rcases x with (x | x) <;> rcases y with (y | y)
    · simp [gluedRel, L, R, mem_diagonal_iff, Prod.ext_iff]
    · simp [gluedRel, L, R, mem_diagonal_iff, Prod.ext_iff]
    · simp [gluedRel, L, R, mem_diagonal_iff, Prod.ext_iff, and_comm]
    · simp [gluedRel, L, R, mem_diagonal_iff, Prod.ext_iff]
  rw [he]
  exact (isClosed_diagonal.union hL).union hR

private theorem glueProjection_closed [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] [CompactSpace Z] (ci : Continuous i) (cj : Continuous j) :
    IsClosedMap (glueProjection i j hi hj) := by
  let q := glueProjection i j hi hj
  let G : Set ((X ⊕ Y) × (X ⊕ Y)) := {p | gluedRel i j p.1 p.2}
  have hQ := glueProjection_quotient i j hi hj
  intro s hs
  apply hQ.isClosed_preimage.mp
  have hEq : q ⁻¹' (q '' s) = Prod.snd '' (s ×ˢ (univ : Set (X ⊕ Y)) ∩ G) := by
    ext p
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨(x, p), ⟨⟨hx, mem_univ _⟩, (glueProjection_rel i j hi hj).mp he⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, _⟩, hxy⟩, rfl⟩
      exact ⟨x, hx, (glueProjection_rel i j hi hj).mpr hxy⟩
  change IsClosed (q ⁻¹' (q '' s))
  rw [hEq]
  exact ((hs.prod isClosed_univ).inter (gluedRel_graph_closed i j ci cj)).isCompact
    |>.image continuous_snd |>.isClosed

omit [TopologicalSpace Z] in
private theorem glueProjection_finiteFiber (p : GluedSpace i j hi hj) :
    (glueProjection i j hi hj ⁻¹' {p}).Finite := by
  classical
  obtain ⟨v, rfl⟩ := (glueProjection_quotient i j hi hj).surjective p
  cases v with
  | inl x =>
    by_cases h : ∃ z, i z = x
    · obtain ⟨z, hz⟩ := h
      refine (finite_singleton (Sum.inl x) |>.insert (Sum.inr (j z))).subset ?_
      intro w hw
      have he := (glueProjection_rel i j hi hj).mp (show
        glueProjection i j hi hj w = glueProjection i j hi hj (.inl x) from hw)
      cases w with
      | inl x' => exact Or.inr (congrArg Sum.inl he)
      | inr y' =>
        obtain ⟨z', h₁, h₂⟩ := he
        have hzz := hi (h₁.trans hz.symm)
        exact Or.inl (congrArg Sum.inr (h₂.symm.trans (congrArg j hzz)))
    · refine (finite_singleton (Sum.inl x)).subset ?_
      intro w hw
      have he := (glueProjection_rel i j hi hj).mp (show
        glueProjection i j hi hj w = glueProjection i j hi hj (.inl x) from hw)
      cases w with
      | inl x' => exact congrArg Sum.inl he
      | inr y' => obtain ⟨z', h₁, _⟩ := he; exact (h ⟨z', h₁⟩).elim
  | inr y =>
    by_cases h : ∃ z, j z = y
    · obtain ⟨z, hz⟩ := h
      refine (finite_singleton (Sum.inr y) |>.insert (Sum.inl (i z))).subset ?_
      intro w hw
      have he := (glueProjection_rel i j hi hj).mp (show
        glueProjection i j hi hj w = glueProjection i j hi hj (.inr y) from hw)
      cases w with
      | inr y' => exact Or.inr (congrArg Sum.inr he)
      | inl x' =>
        obtain ⟨z', h₁, h₂⟩ := he
        have hzz := hj (h₂.trans hz.symm)
        exact Or.inl (congrArg Sum.inl (h₁.symm.trans (congrArg i hzz)))
    · refine (finite_singleton (Sum.inr y)).subset ?_
      intro w hw
      have he := (glueProjection_rel i j hi hj).mp (show
        glueProjection i j hi hj w = glueProjection i j hi hj (.inr y) from hw)
      cases w with
      | inr y' => exact congrArg Sum.inr he
      | inl x' => obtain ⟨z', _, h₂⟩ := he; exact (h ⟨z', h₂⟩).elim

private theorem gluedSpace_hausdorff [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] [CompactSpace Z] (ci : Continuous i) (cj : Continuous j) :
    T2Space (GluedSpace i j hi hj) := by
  have hQ := glueProjection_quotient i j hi hj
  have hp : IsProperMap (glueProjection i j hi hj) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hQ.continuous,
      glueProjection_closed i j hi hj ci cj, fun y => (glueProjection_finiteFiber i j hi hj y).isCompact⟩
  have hProd := hp.prodMap hp
  have hq := hProd.isClosedMap.isQuotientMap hProd.continuous (hQ.surjective.prodMap hQ.surjective)
  apply t2_iff_isClosed_diagonal.mpr
  apply hq.isClosed_preimage.mp
  convert gluedRel_graph_closed i j ci cj using 1
  ext p
  exact glueProjection_rel i j hi hj

private theorem gluedSpace_secondCountable [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] [CompactSpace Z] [SecondCountableTopology X] [SecondCountableTopology Y]
    (ci : Continuous i) (cj : Continuous j) : SecondCountableTopology (GluedSpace i j hi hj) := by
  classical
  let q := glueProjection i j hi hj
  have hQ := glueProjection_quotient i j hi hj
  have hClosed := glueProjection_closed i j hi hj ci cj
  let B := TopologicalSpace.countableBasis (X ⊕ Y)
  let U : Set (Set (X ⊕ Y)) := sUnion '' {F | F.Finite ∧ F ⊆ B}
  let V := kernImage q '' U
  have hV : V.Countable :=
    ((countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis (X ⊕ Y))).image sUnion)
      |>.image _
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) hV
  · rintro _ ⟨_, ⟨F, ⟨_, hFB⟩, rfl⟩, rfl⟩
    exact isClosedMap_iff_kernImage.mp hClosed
      (isOpen_sUnion fun W hw => TopologicalSpace.isOpen_of_mem_countableBasis (hFB hw))
  · intro y W hy hW
    let : Finite (q ⁻¹' {y}) := (glueProjection_finiteFiber i j hi hj y).to_subtype
    have hlocal (x : q ⁻¹' {y}) : ∃ O ∈ B, x.val ∈ O ∧ O ⊆ q ⁻¹' W :=
      (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open
        (show q x.val ∈ W from x.property.symm ▸ hy) (hW.preimage hQ.continuous)
    choose O hOB hxO hOW using hlocal
    refine ⟨kernImage q (⋃₀ range O), ⟨_, ⟨range O, ⟨finite_range O, ?_⟩, rfl⟩, rfl⟩,
      ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hOB x
    · intro x hx
      exact mem_sUnion.mpr ⟨O ⟨x, hx⟩, mem_range_self _, hxO ⟨x, hx⟩⟩
    · intro z hz
      obtain ⟨x, rfl⟩ := hQ.surjective z
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := mem_sUnion.mp (hz rfl)
      exact hOW v hv


open SmoothManifolds.CollarData (CollarTime timeZero)
open Specs.Geo06.CollarDouble (signedTime)
open private homeomorph_of_same_fibers signedTime_eq_iff signedTime_closedEmbedding
  signedTime_surj unsignedTime from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

private abbrev SignedInterval := ↥(Ioo (-1 : ℝ) 1)

private def signedHalfProjection {Z : Type u} :
    (Z × CollarTime) ⊕ (Z × CollarTime) → Z × SignedInterval :=
  Sum.elim (fun p => (p.1, signedTime false p.2)) (fun p => (p.1, signedTime true p.2))

private theorem signedHalfProjection_quotient {Z : Type u} [TopologicalSpace Z] :
    IsQuotientMap (signedHalfProjection (Z := Z)) := by
  have he (b : Bool) : IsClosedEmbedding
      (fun p : Z × CollarTime => (p.1, signedTime b p.2)) :=
    IsClosedEmbedding.id.prodMap (signedTime_closedEmbedding b)
  refine IsClosedMap.isQuotientMap (isClosedMap_sum.mpr ⟨(he false).isClosedMap,
    (he true).isClosedMap⟩) (continuous_sum_dom.mpr ⟨(he false).continuous,
    (he true).continuous⟩) ?_
  rintro ⟨z, t⟩
  obtain ⟨b, hb⟩ := signedTime_surj t
  cases b
  · exact ⟨.inl (z, unsignedTime t), Prod.ext rfl hb⟩
  · exact ⟨.inr (z, unsignedTime t), Prod.ext rfl hb⟩

private theorem sumMap_openEmbedding {X Y Z W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {f : X → Z} {g : Y → W} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (Sum.map f g) := by
  refine (IsOpenEmbedding.inl.comp hf).sumElim (IsOpenEmbedding.inr.comp hg) ?_
  rintro (x | y) (x' | y') he
  · exact congrArg Sum.inl (hf.injective (Sum.inl.inj he))
  · cases he
  · cases he
  · exact congrArg Sum.inr (hg.injective (Sum.inr.inj he))

variable {l : Z × CollarTime → X} {r : Z × CollarTime → Y}
  (hl : IsOpenEmbedding l) (hr : IsOpenEmbedding r)
  (hₗ : ∀ z, l (z, timeZero) = i z) (hᵣ : ∀ z, r (z, timeZero) = j z)

include hl hr hₗ hᵣ in
private theorem gluedCollar_fibers (a b : (Z × CollarTime) ⊕ (Z × CollarTime)) :
    signedHalfProjection a = signedHalfProjection b ↔
      glueProjection i j hi hj (Sum.map l r a) = glueProjection i j hi hj (Sum.map l r b) := by
  have hsame (s : Bool) (a b : Z × CollarTime) :
      (a.1, signedTime s a.2) = (b.1, signedTime s b.2) ↔ a = b := by
    rw [Prod.ext_iff, Prod.ext_iff (x := a) (y := b), signedTime_eq_iff]
    simp
  have hcross (a b : Z × CollarTime) :
      (a.1, signedTime false a.2) = (b.1, signedTime true b.2) ↔
        ∃ z, i z = l a ∧ j z = r b := by
    constructor
    · intro h
      have ⟨he, hs⟩ := Prod.ext_iff.mp h
      change signedTime false a.2 = signedTime true b.2 at hs
      have ⟨ht, hz⟩ := signedTime_eq_iff.mp hs
      have ha : a.2 = timeZero := hz.resolve_left Bool.false_ne_true
      have ea : a = (a.1, timeZero) := Prod.ext rfl ha
      have eb : b = (a.1, timeZero) := Prod.ext he.symm (ht.symm.trans ha)
      exact ⟨a.1, (hₗ _).symm.trans (congrArg l ea).symm,
        (hᵣ _).symm.trans (congrArg r eb).symm⟩
    · rintro ⟨z, h₁, h₂⟩
      have ha := hl.injective ((hₗ z).trans h₁)
      have hb := hr.injective ((hᵣ z).trans h₂)
      rw [← ha, ← hb]
      have h : signedTime false timeZero = signedTime true timeZero :=
        signedTime_eq_iff.mpr ⟨rfl, Or.inr rfl⟩
      exact congrArg (Prod.mk z) h
  rw [glueProjection_rel]
  cases a with
  | inl a =>
    cases b with
    | inl b => exact (hsame false a b).trans hl.injective.eq_iff.symm
    | inr b => exact hcross a b
  | inr a =>
    cases b with
    | inl b =>
      change (a.1, signedTime true a.2) = (b.1, signedTime false b.2) ↔ _
      rw [eq_comm]
      exact hcross b a
    | inr b => exact (hsame true a b).trans hr.injective.eq_iff.symm

include hₗ hᵣ in
omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
private theorem gluedCollar_saturated :
    (glueProjection i j hi hj) ⁻¹'
      ((glueProjection i j hi hj) '' range (Sum.map l r)) = range (Sum.map l r) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    have h := (glueProjection_rel i j hi hj).mp hy
    cases y with
    | inl y =>
      cases x with
      | inl x =>
        exact ⟨.inl y, congrArg Sum.inl h⟩
      | inr x =>
        obtain ⟨z, _, hz⟩ := h
        exact ⟨.inr (z, timeZero), congrArg Sum.inr ((hᵣ z).trans hz)⟩
    | inr y =>
      cases x with
      | inl x =>
        obtain ⟨z, hz, _⟩ := h
        exact ⟨.inl (z, timeZero), congrArg Sum.inl ((hₗ z).trans hz)⟩
      | inr x => exact ⟨.inr y, congrArg Sum.inr h⟩
  · intro h
    exact ⟨x, h, rfl⟩

include hl hr hₗ hᵣ in
/-- The pasted collar gives an open product chart on the topological gluing.
The two embeddings use the same boundary parameter and agree in the quotient
at time zero. -/
private theorem exists_gluedSignedCollar :
    ∃ F : Z × SignedInterval → GluedSpace i j hi hj, IsOpenEmbedding F ∧
      (∀ p, F (p.1, signedTime false p.2) = glueProjection i j hi hj (.inl (l p))) ∧
      (∀ p, F (p.1, signedTime true p.2) = glueProjection i j hi hj (.inr (r p))) := by
  let q := glueProjection i j hi hj
  let m := Sum.map l r
  let U := q '' range m
  have hQ := glueProjection_quotient i j hi hj
  have hm := sumMap_openEmbedding hl hr
  have hsat : q ⁻¹' U = range m := gluedCollar_saturated i j hi hj hₗ hᵣ
  have hU : IsOpen U := hQ.isOpen_preimage.mp (hsat.symm ▸ hm.isOpen_range)
  let e : (Z × CollarTime) ⊕ (Z × CollarTime) ≃ₜ (q ⁻¹' U) :=
    hm.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hsat.symm)
  let mp := U.restrictPreimage q ∘ e
  have hmp : IsQuotientMap mp := (hQ.restrictPreimage_isOpen hU).comp e.isQuotientMap
  have hmp_val (x : (Z × CollarTime) ⊕ (Z × CollarTime)) : (mp x).val = q (m x) := rfl
  have hfib (x y : (Z × CollarTime) ⊕ (Z × CollarTime)) :
      signedHalfProjection x = signedHalfProjection y ↔ mp x = mp y := by
    rw [Subtype.ext_iff, hmp_val, hmp_val]
    exact gluedCollar_fibers i j hi hj hl hr hₗ hᵣ x y
  let F := homeomorph_of_same_fibers signedHalfProjection_quotient hmp hfib
  refine ⟨Subtype.val ∘ F.val, hU.isOpenEmbedding_subtypeVal.comp F.val.isOpenEmbedding, ?_, ?_⟩
  · intro p
    exact (congrArg Subtype.val (F.property (.inl p))).trans (hmp_val (.inl p))
  · intro p
    exact (congrArg Subtype.val (F.property (.inr p))).trans (hmp_val (.inr p))

end BoundaryGluing

section SelectedEnd
open Specs.Geo06.CollarDouble (signedTime)

open Topology

private def leftEndMap {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold (d + 1) k M} {T : Manifold d .euclidean (boundary S)}
    {A B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion A B)) :
    A.Carrier → boundary S :=
  boundaryEndsHomeomorph f ∘ Sum.inl

private theorem leftEnd_openEmbedding {d : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {A B : FiniteManifold.{u}}
    (f : (onePiece T).Diffeomorph (disjointUnion A B)) : IsOpenEmbedding (leftEndMap f) :=
  (boundaryEndsHomeomorph f).isOpenEmbedding.comp IsOpenEmbedding.inl

private theorem leftEnd_closedEmbedding {d : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {A B : FiniteManifold.{u}}
    (f : (onePiece T).Diffeomorph (disjointUnion A B)) :
    IsClosedEmbedding (fun x => (leftEndMap f x).val) :=
  end_closedEmbedding (boundaryEndsHomeomorph f) _ IsClosedEmbedding.inl

set_option backward.isDefEq.respectTransparency false in
private theorem leftEnd_parametrization_smooth {d : ℕ} {k : ModelKind} {M X : Type u}
    [TopologicalSpace M] [TopologicalSpace X] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {E : Manifold d .euclidean X}
    {B : FiniteManifold.{u}}
    (f : (onePiece T).Diffeomorph (disjointUnion (onePiece E) B)) :
    Smooth.IsSmoothMap E T (fun x => leftEndMap f ⟨(0 : Fin 1), x⟩) := by
  intro x
  let i : Fin (onePiece E).count := (0 : Fin 1)
  let j := i.castAdd B.count
  let castX : X ≃ (disjointUnion (onePiece E) B).Piece j :=
    pieceEquiv (unionPiece_left (onePiece E) B i).symm
  have hc := pieceEquiv_smooth (unionPiece_left (onePiece E) B i).symm x
  obtain ⟨k, h, hh, he⟩ := f.smooth_invFun j (castX x)
  have hs : ManifoldSmoothAt E.smoothStructure.val T.smoothStructure.val
      (h ∘ castX) x :=
    manifoldContDiffAt_comp
      ((disjointUnion (onePiece E) B).atlas j).smoothStructure.property.1.1 hc hh
  apply manifoldContDiffAt_congr hs
  filter_upwards [hc.1.eventually he] with y hy
  change h (castX y) = (f.toEquiv.symm (disjointUnionEquiv (onePiece E) B
    (.inl ⟨i, y⟩))).2
  rw [disjointUnionEquiv_left]
  exact (congrArg Sigma.snd hy).symm

private theorem bordant_trans_of_empty_middle {d : ℕ} {A B C : Representative d}
    (h : Bordant A B) (h' : Bordant B C) (he : IsEmpty B.manifold.Carrier) : Bordant A C :=
  hasBordism_changeEnds (hasBordism_disjointUnion h h')
    (finiteDiffeomorph_symm (@disjointUnionOfEmptyRight A.manifold B.manifold he))
    (finiteDiffeomorph_symm (@disjointUnionOfEmptyLeft B.manifold C.manifold he))

private def leftEndParam {d : ℕ} {k : ModelKind} {M X : Type u}
    [TopologicalSpace M] [TopologicalSpace X] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {E : Manifold d .euclidean X}
    {B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion (onePiece E) B)) :
    X → boundary S :=
  fun x => leftEndMap f ⟨(0 : Fin 1), x⟩

private theorem leftEndParam_embedding {d : ℕ} {k : ModelKind} {M X : Type u}
    [TopologicalSpace M] [TopologicalSpace X] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {E : Manifold d .euclidean X}
    {B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion (onePiece E) B)) :
    IsOpenEmbedding (leftEndParam f) :=
  (leftEnd_openEmbedding f).comp (onePieceHomeomorph E).symm.isOpenEmbedding

set_option backward.isDefEq.respectTransparency false in
private theorem leftEndParam_inverse_smooth {d : ℕ} {k : ModelKind} {M X : Type u}
    [TopologicalSpace M] [TopologicalSpace X] [Nonempty X] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {E : Manifold d .euclidean X}
    {B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion (onePiece E) B))
    (x : X) : ManifoldSmoothAt T.smoothStructure.val E.smoothStructure.val
      ((leftEndParam_embedding f).toOpenPartialHomeomorph (leftEndParam f)).symm
      (leftEndParam f x) := by
  let q := leftEndParam f
  let F := (leftEndParam_embedding f).toOpenPartialHomeomorph q
  let i : Fin (onePiece E).count := (0 : Fin 1)
  let j := i.castAdd B.count
  let e := pieceEquiv (unionPiece_left (onePiece E) B i)
  have hparam (y : X) : f.toEquiv ⟨(0 : Fin 1), q y⟩ =
      ⟨j, e.symm y⟩ := by
    have h := disjointUnionEquiv_left (onePiece E) B i y
    have hh : (⟨(0 : Fin 1), q y⟩ : (onePiece T).Carrier) =
        f.toEquiv.symm (disjointUnionEquiv (onePiece E) B (.inl ⟨i, y⟩)) := by
      apply Sigma.ext (Subsingleton.elim (0 : Fin 1) _)
      exact HEq.rfl
    exact (congrArg f.toEquiv hh).trans ((f.toEquiv.apply_symm_apply _).trans h)
  obtain ⟨l, g, hg, he⟩ := f.smooth_toFun (0 : Fin 1) (q x)
  have ht := he.eq_of_nhds
  have htag : l = j := congrArg Sigma.fst (ht.symm.trans (hparam x))
  subst l
  have hcomp : ManifoldSmoothAt T.smoothStructure.val E.smoothStructure.val
      (e ∘ g) (q x) := manifoldContDiffAt_comp
    ((disjointUnion (onePiece E) B).atlas j).smoothStructure.property.1.1 hg
    (pieceEquiv_smooth (unionPiece_left (onePiece E) B i) _)
  apply manifoldContDiffAt_congr hcomp
  filter_upwards [he] with z hz
  have hp : q (e (g z)) = z := by
    have hf := (hparam (e (g z))).trans (congrArg (Sigma.mk j) (e.symm_apply_apply (g z)))
    have hv := f.toEquiv.injective (hf.trans hz.symm)
    exact congrArg (fun p : (onePiece T).Carrier => p.2) hv
  change e (g z) = F.symm z
  calc
    e (g z) = F.symm (q (e (g z))) :=
      ((leftEndParam_embedding f).toOpenPartialHomeomorph_left_inv (x := e (g z))).symm
    _ = F.symm z := congrArg F.symm hp
end SelectedEnd

section GluingCharts

open Topology
open private chart_from_open_embeddings snocHomeomorph germ_congr_input
  germ_from_openEmbedding from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

private theorem openEmbedding_into_subtype {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set Y} {f : X → Y} (hf : IsOpenEmbedding f) (hA : ∀ x, f x ∈ A) :
    IsOpenEmbedding (fun x => (⟨f x, hA x⟩ : A)) := by
  refine ⟨hf.isEmbedding.codRestrict A hA, ?_⟩
  have h : range (fun x => (⟨f x, hA x⟩ : A)) = Subtype.val ⁻¹' range f := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_range_self x
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  rw [h]
  exact hf.isOpen_range.preimage continuous_subtype_val

private theorem exists_seamChart {d : ℕ} {Z Q : Type u} [TopologicalSpace Z] [TopologicalSpace Q]
    [Nonempty Q] {F : Z × SignedInterval → Q} (hF : IsOpenEmbedding F)
    (b : ModelChart d .euclidean Z) :
    ∃ c : ModelChart (d + 1) .halfSpace Q,
      c.source = F '' (b.source ×ˢ (univ : Set SignedInterval)) ∧
        ∀ p : Z × SignedInterval, p.1 ∈ b.source →
          (c (F p)).val = Fin.snoc (b p.1).val (p.2.val + 1) := by
  let A := b.source ×ˢ (univ : Set SignedInterval)
  let f (p : A) := F p.val
  have hf : IsOpenEmbedding f :=
    hF.comp (b.open_source.prod isOpen_univ).isOpenEmbedding_subtypeVal
  let g (p : A) : ModelData.Euclidean (d + 1) :=
    Fin.snoc (b p.val.1).val (p.val.2.val + 1)
  have h1 : IsOpenEmbedding (fun x : b.source => (b x.val).val) :=
    (isOpen_univ.isOpenEmbedding_subtypeVal (s := ModelData.modelSet d .euclidean)).comp
      b.isOpenEmbedding_restrict
  have h2 : IsOpenEmbedding (fun t : SignedInterval => t.val + 1) :=
    (Homeomorph.addRight (1 : ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  let e := (Homeomorph.Set.prod b.source (univ : Set SignedInterval)).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.Set.univ _))
  have hg : IsOpenEmbedding g :=
    (snocHomeomorph d).isOpenEmbedding.comp ((h1.prodMap h2).comp e.isOpenEmbedding)
  have hmem (p : A) : g p ∈ ModelData.modelSet (d + 1) .halfSpace := by
    change 0 ≤ g p (Fin.last d)
    simp only [g, Fin.snoc_last]
    linarith [p.val.2.property.1]
  obtain ⟨c, hc, he⟩ := chart_from_open_embeddings f (fun p => (⟨g p, hmem p⟩ : ModelData.ModelSpace (d + 1) .halfSpace))
    hf (openEmbedding_into_subtype hg hmem)
  refine ⟨c, hc.trans ?_, fun p hp => ?_⟩
  · ext z
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, ha, hp⟩ => ⟨⟨p, ha⟩, hp⟩⟩
  · exact congrArg Subtype.val (he ⟨p, hp, mem_univ _⟩)

private theorem lift_germ_last_coordinate {d : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : X → ModelData.Euclidean d}
    {p : X × Y} (h : LocalCoordinateExtension ⊤ f g p.1) (t : Y → ℝ) :
    LocalCoordinateExtension ⊤
      (fun x : X × Y => Fin.snoc (f x.1) (t x.2))
      (fun x => Fin.snoc (g x.1) (t x.2)) p := by
  let L := appendCoordinates d 1
  have hL (y : ModelData.Euclidean d) (s : ℝ) :
      L (y, fun _ => s) = Fin.snoc y s := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact appendCoordinates_natAdd d 1 (y, fun _ => s) (Fin.last 0)
    · rw [Fin.snoc_castSucc]
      exact appendCoordinates_castAdd d 1 (y, fun _ => s) i
  obtain ⟨U, hU, hp, G, hG, he⟩ := h
  let drop (z : ModelData.Euclidean (d + 1)) := (L.symm z).1
  have hdrop : ContDiff ℝ ∞ drop := L.symm.contDiff.fst
  let H (z : ModelData.Euclidean (d + 1)) := L (G (drop z), (L.symm z).2)
  have hH : ContDiffOn ℝ ∞ H (drop ⁻¹' U) :=
    L.contDiff.contDiffOn.comp ((hG.comp hdrop.contDiffOn (fun _ h => h)).prodMk
      L.symm.contDiff.snd.contDiffOn) (mapsTo_univ _ _)
  refine ⟨drop ⁻¹' U, hU.preimage hdrop.continuous, ?_, H, hH, ?_⟩
  · change drop (Fin.snoc (f p.1) (t p.2)) ∈ U
    rw [← hL]
    change (L.symm (L (f p.1, fun _ => t p.2))).1 ∈ U
    rwa [L.symm_apply_apply]
  · filter_upwards [he.comp_tendsto (continuous_fst.continuousAt (x := p))] with x hx
    change H (Fin.snoc (f x.1) (t x.2)) = Fin.snoc (g x.1) (t x.2)
    rw [← hL, ← hL]
    change L (G (L.symm (L (f x.1, fun _ => t x.2))).1,
      (L.symm (L (f x.1, fun _ => t x.2))).2) = _
    rw [L.symm_apply_apply]
    exact congrArg (fun y => L (y, fun _ => t x.2)) hx

/-- The seam charts have the horizontal coordinate changes of the selected
closed end and an unchanged, translated signed time coordinate. -/
private theorem seamCharts_germ {d : ℕ} {Z Q : Type u} [TopologicalSpace Z] [TopologicalSpace Q]
    {F : Z × SignedInterval → Q} (hF : IsOpenEmbedding F)
    {R : Manifold d .euclidean Z}
    {b b' : ModelChart d .euclidean Z} (hb : b ∈ R.smoothStructure.val)
    (hb' : b' ∈ R.smoothStructure.val)
    {c c' : ModelChart (d + 1) .halfSpace Q}
    (hc : ∀ p : Z × SignedInterval, p.1 ∈ b.source →
      (c (F p)).val = Fin.snoc (b p.1).val (p.2.val + 1))
    (hc' : ∀ p : Z × SignedInterval, p.1 ∈ b'.source →
      (c' (F p)).val = Fin.snoc (b' p.1).val (p.2.val + 1))
    {p : Z × SignedInterval} (hp : p.1 ∈ b.source) (hp' : p.1 ∈ b'.source) :
    MapData.ChartContDiffAt ⊤ c c' id (F p) := by
  have h := chartContDiffAt_of_compatible (R.smoothStructure.property.1.2 b hb b' hb') hp hp'
  have hr := lift_germ_last_coordinate (p := p) h (fun t => t.val + 1)
  have he : (fun y : Z × SignedInterval => Fin.snoc (b y.1).val (y.2.val + 1)) =ᶠ[𝓝 p]
      (fun y => (c (F y)).val) := by
    filter_upwards [b.open_source.preimage continuous_fst |>.mem_nhds hp] with y hy
    exact (hc y hy).symm
  have he' : (fun y : Z × SignedInterval => Fin.snoc (b' y.1).val (y.2.val + 1)) =ᶠ[𝓝 p]
      (fun y => (c' (F y)).val) := by
    filter_upwards [b'.open_source.preimage continuous_fst |>.mem_nhds hp'] with y hy
    exact (hc' y hy).symm
  exact germ_from_openEmbedding hF (g := fun x => (c x).val) (h := fun x => (c' x).val)
    (germ_congr_input (LocalCoordinateExtension.congr hr he') he)


open SmoothManifolds.CollarData (SmoothCollar CollarSource CollarTime collarCoordinates)

private theorem collarCoordinates_at_face {d : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : Manifold (d + 1) a M}
    {e : ModelChart (d + 1) a M} {b : ModelChart d .euclidean (boundary S)}
    (hb : BoundaryData.IsFaceRestriction S e b) (p : CollarSource S) (hp : p.1 ∈ b.source) :
    collarCoordinates e p = Fin.snoc (b p.1).val p.2.val := by
  exact congrArg (fun z : ModelData.Euclidean d => Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) z p.2.val)
    (funext fun i => (hb.2.2 p.1 hp i).symm)

private theorem collar_germs_in_face_chart {d : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : Manifold (d + 1) a M}
    {T : Manifold d .euclidean (boundary S)}
    (hT : HasInducedBoundaryCharts (d + 1) S T)
    (c : SmoothCollar S) (p : CollarSource S)
    {e : ModelChart (d + 1) a M} (he : e ∈ S.smoothStructure.val)
    (hp : (c.toHomeomorph p).val ∈ e.source) :
    ∃ b ∈ T.smoothStructure.val, p.1 ∈ b.source ∧
      (LocalCoordinateExtension ⊤ (fun y : CollarSource S => Fin.snoc (b y.1).val y.2.val)
        (fun y => (e (c.toHomeomorph y).val).val) p) ∧
      (LocalCoordinateExtension ⊤ (fun y : CollarSource S => (e (c.toHomeomorph y).val).val)
        (fun y => Fin.snoc (b y.1).val y.2.val) p) := by
  obtain ⟨a, ha, hpa⟩ := S.smoothStructure.property.1.1 p.1.val
  obtain ⟨b, hb, hab⟩ := hT a ha ⟨⟨p.1, hpa⟩⟩
  have hpb : p.1 ∈ b.source := hab.1.symm ▸ hpa
  have heq : collarCoordinates a =ᶠ[𝓝 p]
      (fun y : CollarSource S => Fin.snoc (b y.1).val y.2.val) := by
    filter_upwards [(b.open_source.preimage continuous_fst).mem_nhds hpb] with y hy
    exact collarCoordinates_at_face hab _ hy
  refine ⟨b, hb, hpb, germ_congr_input (c.smooth_forward a e ha he p hpa hp) heq, ?_⟩
  have ht : (c.toHomeomorph.symm (c.toHomeomorph p)).1.val ∈ a.source := by
    rwa [c.toHomeomorph.symm_apply_apply]
  have inv := c.smooth_inverse e a he ha (c.toHomeomorph p) hp ht
  have inv' := LocalCoordinateExtension.precomp inv c.toHomeomorph.continuous.continuousAt rfl
  apply LocalCoordinateExtension.congr inv'
  filter_upwards [heq] with y hy
  change collarCoordinates a (c.toHomeomorph.symm (c.toHomeomorph y)) = _
  rw [c.toHomeomorph.symm_apply_apply]
  exact hy

/-- The smooth forward and inverse germs when the collar is parametrized by
a common end with its own Euclidean atlas. -/
private theorem collar_germs_under_end_parametrization {d : ℕ} {a : ModelKind}
    {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    {S : Manifold (d + 1) a M} {T : Manifold d .euclidean (boundary S)}
    {U : Manifold d .euclidean X}
    (hT : HasInducedBoundaryCharts (d + 1) S T) (c : SmoothCollar S)
    {f : X → boundary S} (hf : Smooth.IsSmoothMap U T f)
    {g : boundary S → X} {p : X × CollarTime}
    (hg : ManifoldSmoothAt T.smoothStructure.val U.smoothStructure.val g (f p.1))
    (hgf : (g ∘ f) =ᶠ[𝓝 p.1] id)
    {b : ModelChart d .euclidean X} (hb : b ∈ U.smoothStructure.val) (hp : p.1 ∈ b.source)
    {e : ModelChart (d + 1) a M} (he : e ∈ S.smoothStructure.val)
    (hpe : (c.toHomeomorph (f p.1, p.2)).val ∈ e.source) :
    (LocalCoordinateExtension ⊤ (fun y : X × CollarTime => Fin.snoc (b y.1).val y.2.val)
      (fun y => (e (c.toHomeomorph (f y.1, y.2)).val).val) p) ∧
    (LocalCoordinateExtension ⊤ (fun y : X × CollarTime => (e (c.toHomeomorph (f y.1, y.2)).val).val)
      (fun y => Fin.snoc (b y.1).val y.2.val) p) := by
  let F (y : X × CollarTime) : CollarSource S := (f y.1, y.2)
  have hF : Continuous F := ((fun x => (hf x).1) |> continuous_iff_continuousAt.mpr).comp
    continuous_fst |>.prodMk continuous_snd
  obtain ⟨b', hb', hpb', hforward, hinverse⟩ :=
    collar_germs_in_face_chart hT c (F p) he hpe
  have hq := (hf p.1).2 b hb b' hb' hp hpb'
  have heq : g (f p.1) = p.1 := hgf.eq_of_nhds
  have hr := hg.2 b' hb' b hb hpb' (heq.symm ▸ hp)
  constructor
  · exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp (h := F) (p := p) hforward hF.continuousAt rfl)
      (lift_germ_last_coordinate (p := p) hq Subtype.val)
  · have htemp :=
      LocalCoordinateExtension.precomp (h := F) (p := p)
        (lift_germ_last_coordinate (p := F p) hr Subtype.val)
        hF.continuousAt rfl
    have hInv := LocalCoordinateExtension.comp htemp
      (LocalCoordinateExtension.precomp (h := F) (p := p) hinverse hF.continuousAt rfl)
    apply LocalCoordinateExtension.congr hInv
    filter_upwards [hgf.comp_tendsto (continuous_fst.continuousAt (x := p))] with y hy
    change Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) (b (g (f y.1))).val y.2.val =
      Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) (b y.1).val y.2.val
    exact congrArg (fun t : X => Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) (b t).val y.2.val) hy
end GluingCharts

section GluingComplements

open Topology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (i : Z → X) (j : Z → Y) (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)

private abbrev glueLeft : X → GluedSpace i j hi.injective hj.injective :=
  fun x => glueProjection i j hi.injective hj.injective (.inl x)

private abbrev glueRight : Y → GluedSpace i j hi.injective hj.injective :=
  fun y => glueProjection i j hi.injective hj.injective (.inr y)

private theorem glueLeft_injective : Function.Injective (glueLeft i j hi hj) :=
  fun _ _ h => (glueProjection_rel i j hi.injective hj.injective).mp h

private theorem glueRight_injective : Function.Injective (glueRight i j hi hj) :=
  fun _ _ h => (glueProjection_rel i j hi.injective hj.injective).mp h

private theorem glueLeft_closedEmbedding [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [CompactSpace Z] : IsClosedEmbedding (glueLeft i j hi hj) :=
  IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(glueProjection_quotient i j _ _).continuous.comp continuous_inl,
      glueLeft_injective i j hi hj, (glueProjection_closed i j _ _ hi.continuous hj.continuous).comp
        IsClosedEmbedding.inl.isClosedMap⟩

private theorem glueRight_closedEmbedding [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [CompactSpace Z] : IsClosedEmbedding (glueRight i j hi hj) :=
  IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(glueProjection_quotient i j _ _).continuous.comp continuous_inr,
      glueRight_injective i j hi hj, (glueProjection_closed i j _ _ hi.continuous hj.continuous).comp
        IsClosedEmbedding.inr.isClosedMap⟩

private theorem glueLeft_mem_right (x : X) :
    glueLeft i j hi hj x ∈ range (glueRight i j hi hj) ↔ x ∈ range i := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := (glueProjection_rel i j hi.injective hj.injective).mp hy
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨j z, (glueProjection_rel i j hi.injective hj.injective).mpr ⟨z, rfl, rfl⟩⟩

private theorem glueRight_mem_left (y : Y) :
    glueRight i j hi hj y ∈ range (glueLeft i j hi hj) ↔ y ∈ range j := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, _, hz⟩ := (glueProjection_rel i j hi.injective hj.injective).mp hx
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨i z, (glueProjection_rel i j hi.injective hj.injective).mpr ⟨z, rfl, rfl⟩⟩

private theorem glueLeft_away_openEmbedding [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] [CompactSpace Z] :
    IsOpenEmbedding (fun x : ↥((range i)ᶜ) => glueLeft i j hi hj x.val) := by
  have hRange : range (fun x : ↥((range i)ᶜ) => glueLeft i j hi hj x.val) =
      (range (glueRight i j hi hj))ᶜ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact fun h => x.property ((glueLeft_mem_right i j hi hj _).mp h)
    · intro hz
      obtain ⟨x | y, rfl⟩ := (glueProjection_quotient i j hi.injective hj.injective).surjective z
      · exact ⟨⟨x, fun h => hz ((glueLeft_mem_right i j hi hj _).mpr h)⟩, rfl⟩
      · exact (hz ⟨y, rfl⟩).elim
  refine ⟨(glueLeft_closedEmbedding i j hi hj).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [hRange]
  exact (glueRight_closedEmbedding i j hi hj).isClosed_range.isOpen_compl

private theorem glueRight_away_openEmbedding [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] [CompactSpace Z] :
    IsOpenEmbedding (fun y : ↥((range j)ᶜ) => glueRight i j hi hj y.val) := by
  have hRange : range (fun y : ↥((range j)ᶜ) => glueRight i j hi hj y.val) =
      (range (glueLeft i j hi hj))ᶜ := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact fun h => y.property ((glueRight_mem_left i j hi hj _).mp h)
    · intro hz
      obtain ⟨x | y, rfl⟩ := (glueProjection_quotient i j hi.injective hj.injective).surjective z
      · exact (hz ⟨x, rfl⟩).elim
      · exact ⟨⟨y, fun h => hz ((glueRight_mem_left i j hi hj _).mpr h)⟩, rfl⟩
  refine ⟨(glueRight_closedEmbedding i j hi hj).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [hRange]
  exact (glueLeft_closedEmbedding i j hi hj).isClosed_range.isOpen_compl

end GluingComplements

section BulkCharts
open private germ_from_openEmbedding germ_congr_input from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

open Topology

private noncomputable def bulkChart {n : ℕ} {a : ModelKind} {X Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Q] {U : Set X} [Nonempty U] (hU : IsOpen U)
    {f : U → Q} (hf : IsOpenEmbedding f) (c : ModelChart n a X) :
    ModelChart n a Q :=
  (c.subtypeRestr (s := ⟨U, hU⟩) inferInstance).lift_openEmbedding hf

private theorem bulkChart_source {n : ℕ} {a : ModelKind} {X Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Q] {U : Set X} [Nonempty U] (hU : IsOpen U)
    {f : U → Q} (hf : IsOpenEmbedding f) (c : ModelChart n a X) :
    (bulkChart hU hf c).source = f '' (Subtype.val ⁻¹' c.source) := by
  simp only [bulkChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    OpenPartialHomeomorph.subtypeRestr_source]
  rfl

private theorem bulkChart_apply {n : ℕ} {a : ModelKind} {X Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Q] {U : Set X} [Nonempty U] (hU : IsOpen U)
    {f : U → Q} (hf : IsOpenEmbedding f) (c : ModelChart n a X) (x : U) :
    bulkChart hU hf c (f x) = c x.val :=
  (c.subtypeRestr (s := ⟨U, hU⟩) inferInstance).lift_openEmbedding_apply hf

private theorem bulkChart_same_side_germ {d : ℕ} {a : ModelKind} {X Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Q] {U : Set X} [Nonempty U] (hU : IsOpen U)
    {f : U → Q} (hf : IsOpenEmbedding f) {S : Manifold d a X}
    {c c' : ModelChart d a X} (hc : c ∈ S.smoothStructure.val) (hc' : c' ∈ S.smoothStructure.val)
    {x : U} (hx : x.val ∈ c.source) (hx' : x.val ∈ c'.source) :
    MapData.ChartContDiffAt ⊤ (bulkChart hU hf c) (bulkChart hU hf c') id (f x) := by
  have hg := chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc c' hc') hx hx'
  have hg' := LocalCoordinateExtension.precomp (h := Subtype.val) (p := x) hg continuousAt_subtype_val rfl
  apply germ_from_openEmbedding hf
  apply germ_congr_input _ (Filter.Eventually.of_forall fun y => congrArg Subtype.val
    (bulkChart_apply hU hf c y).symm)
  exact LocalCoordinateExtension.congr hg' (Filter.Eventually.of_forall fun y => congrArg Subtype.val
    (bulkChart_apply hU hf c' y).symm)

end BulkCharts

section MixedGerms

open Topology
open SmoothManifolds.CollarData (CollarTime timeZero)
open Specs.Geo06.CollarDouble (signedTime)
open private unsignedTime flipCoordinates flip_germ flipCoordinates_twice
  germ_from_openEmbedding germ_congr_input from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

private theorem continuous_unsignedTime : Continuous unsignedTime :=
  continuous_subtype_val.abs.subtype_mk _

private theorem flipCoordinates_snoc {d : ℕ} (b : Bool) (x : ModelData.Euclidean d) (t : CollarTime) :
    flipCoordinates b (d + 1) (Fin.snoc x t.val) =
      Fin.snoc x (signedTime b t).val := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · cases b <;> simp [flipCoordinates, signedTime, Specs.Geo06.CollarDouble.reflectTime]
  · have h : i.val ≠ d := Nat.ne_of_lt i.isLt
    simp [flipCoordinates, h]

private theorem translate_last_germ {d : ℕ} {X : Type u} [TopologicalSpace X]
    (f : X → ModelData.Euclidean d) (t : X → ℝ) (x : X) (a : ℝ) :
    LocalCoordinateExtension ⊤
      (fun y => Fin.snoc (f y) (t y)) (fun y => Fin.snoc (f y) (t y + a)) x := by
  let v : ModelData.Euclidean (d + 1) := Fin.snoc (0 : ModelData.Euclidean d) a
  refine ⟨univ, isOpen_univ, mem_univ _, fun z => z + v,
    (contDiff_id.add contDiff_const).contDiffOn, Filter.Eventually.of_forall ?_⟩
  intro y
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [v]

private theorem signed_collar_coordinate_germs {d : ℕ} {X : Type u} [TopologicalSpace X]
    (b : Bool) (f : X → ModelData.Euclidean d) (p : X × SignedInterval)
    (hs : (fun y : X × SignedInterval => signedTime b (unsignedTime y.2)) =ᶠ[𝓝 p] Prod.snd) :
    let raw (y : X × SignedInterval) := Fin.snoc (f y.1) (unsignedTime y.2).val
    let sig (y : X × SignedInterval) := Fin.snoc (f y.1) (y.2.val + 1)
    LocalCoordinateExtension ⊤ raw sig p ∧ LocalCoordinateExtension ⊤ sig raw p := by
  let raw (y : X × SignedInterval) : ModelData.Euclidean (d + 1) :=
    Fin.snoc (f y.1) (unsignedTime y.2).val
  let sig (y : X × SignedInterval) : ModelData.Euclidean (d + 1) :=
    Fin.snoc (f y.1) (y.2.val + 1)
  let sn (y : X × SignedInterval) : ModelData.Euclidean (d + 1) :=
    Fin.snoc (f y.1) y.2.val
  have he : (flipCoordinates b (d + 1) ∘ raw) =ᶠ[𝓝 p] sn := by
    filter_upwards [hs] with y hy
    exact (flipCoordinates_snoc b (f y.1) (unsignedTime y.2)).trans
      (congrArg (fun t : SignedInterval =>
        Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) (f y.1) t.val) hy)
  have he' : (flipCoordinates b (d + 1) ∘ sn) =ᶠ[𝓝 p] raw := by
    filter_upwards [he] with y hy
    exact (congrArg (flipCoordinates b (d + 1)) hy).symm.trans
      (flipCoordinates_twice b (d + 1) (raw y))
  have ha : LocalCoordinateExtension ⊤ sn sig p :=
    translate_last_germ (fun y => f y.1) (fun y => y.2.val) p 1
  have hb : LocalCoordinateExtension ⊤ sig sn p := by
    apply LocalCoordinateExtension.congr
      (translate_last_germ (fun y : X × SignedInterval => f y.1) (fun y => y.2.val + 1) p (-1))
    exact Filter.Eventually.of_forall fun y => by simp [sn]
  exact ⟨LocalCoordinateExtension.comp ha (LocalCoordinateExtension.congr (flip_germ b raw p) he),
    LocalCoordinateExtension.comp (LocalCoordinateExtension.congr (flip_germ b sn p) he') hb⟩

private theorem glued_mixed_chart_germs {d : ℕ} {X Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Q] {F : X × SignedInterval → Q}
    (hF : IsOpenEmbedding F) {r : Bool} {p : X × SignedInterval}
    (hr : (fun y : X × SignedInterval => signedTime r (unsignedTime y.2)) =ᶠ[𝓝 p] Prod.snd)
    {e b : ModelChart (d + 1) .halfSpace Q}
    {s : X → ModelData.Euclidean d}
    {g : X × CollarTime → ModelData.Euclidean (d + 1)}
    (he : (fun y : X × SignedInterval => (e (F y)).val) =ᶠ[𝓝 p]
      (fun y => g (y.1, unsignedTime y.2)))
    (hb : (fun y : X × SignedInterval => (b (F y)).val) =ᶠ[𝓝 p]
      (fun y => Fin.snoc (s y.1) (y.2.val + 1)))
    (hg : LocalCoordinateExtension ⊤
      (fun y : X × CollarTime => Fin.snoc (s y.1) y.2.val) g (p.1, unsignedTime p.2))
    (hg' : LocalCoordinateExtension ⊤ g
      (fun y : X × CollarTime => Fin.snoc (s y.1) y.2.val) (p.1, unsignedTime p.2)) :
    MapData.ChartContDiffAt ⊤ e b id (F p) ∧ MapData.ChartContDiffAt ⊤ b e id (F p) := by
  let H (y : X × SignedInterval) := (y.1, unsignedTime y.2)
  have hH : Continuous H := continuous_fst.prodMk (continuous_unsignedTime.comp continuous_snd)
  obtain ⟨h₁, h₂⟩ := signed_collar_coordinate_germs r s p hr
  have h₃ := LocalCoordinateExtension.precomp (h := H) (p := p) hg hH.continuousAt rfl
  have h₄ := LocalCoordinateExtension.precomp (h := H) (p := p) hg' hH.continuousAt rfl
  exact ⟨germ_from_openEmbedding hF (g := fun x => (e x).val) (h := fun x => (b x).val)
      (germ_congr_input (LocalCoordinateExtension.congr (LocalCoordinateExtension.comp h₁ h₄)
        hb.symm) he.symm),
    germ_from_openEmbedding hF (g := fun x => (b x).val) (h := fun x => (e x).val)
      (germ_congr_input (LocalCoordinateExtension.congr (LocalCoordinateExtension.comp h₃ h₂)
        he.symm) hb.symm)⟩

end MixedGerms

section GluingAtlas

open Topology
open SmoothManifolds.CollarData (SmoothCollar CollarTime timeZero)
open Specs.Geo06.CollarDouble (signedTime)
open private unsignedTime signedTime_surj from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

private structure CollaredEnd {d : ℕ} {Z : Type u} [TopologicalSpace Z] [Nonempty Z]
    (R : Manifold d .euclidean Z) (X : Type u) [TopologicalSpace X] where
  manifold : Manifold (d + 1) .halfSpace X
  face : Manifold d .euclidean (boundary manifold)
  induced : HasInducedBoundaryCharts (d + 1) manifold face
  collar : SmoothCollar manifold
  endMap : Z → boundary manifold
  endOpen : IsOpenEmbedding endMap
  endClosed : IsClosedEmbedding (Subtype.val ∘ endMap)
  endSmooth : Smooth.IsSmoothMap R face endMap
  inverseSmooth : ∀ z,
    ManifoldSmoothAt face.smoothStructure.val R.smoothStructure.val
      (endOpen.toOpenPartialHomeomorph endMap).symm (endMap z)

private def CollaredEnd.parametrize {d : ℕ} {Z X : Type u} [TopologicalSpace Z] [Nonempty Z]
    [TopologicalSpace X] {R : Manifold d .euclidean Z} (S : CollaredEnd R X)
    (p : Z × CollarTime) : X :=
  (S.collar.toHomeomorph (S.endMap p.1, p.2)).val

private theorem CollaredEnd.parametrize_open {d : ℕ} {Z X : Type u} [TopologicalSpace Z] [Nonempty Z]
    [TopologicalSpace X] {R : Manifold d .euclidean Z} (S : CollaredEnd R X) :
    IsOpenEmbedding S.parametrize :=
  S.collar.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp
    (S.collar.toHomeomorph.isOpenEmbedding.comp (S.endOpen.prodMap IsOpenEmbedding.id))

private theorem time_of_signed_branch {Z : Type u} [TopologicalSpace Z] {p : Z × SignedInterval}
    {b : Bool} (h : if b then 0 < p.2.val else p.2.val < 0) :
    (fun y : Z × SignedInterval => signedTime b (unsignedTime y.2)) =ᶠ[𝓝 p] Prod.snd := by
  have ht : Continuous (fun y : Z × SignedInterval => y.2.val) :=
    continuous_subtype_val.comp continuous_snd
  cases b
  · change p.2.val < 0 at h
    filter_upwards [ht.continuousAt.eventually_lt continuousAt_const h] with y hy
    apply Subtype.ext
    change -|y.2.val| = y.2.val
    rw [abs_of_neg hy, neg_neg]
  · change 0 < p.2.val at h
    filter_upwards [continuousAt_const.eventually_lt ht.continuousAt h] with y hy
    apply Subtype.ext
    change |y.2.val| = y.2.val
    exact abs_of_pos hy

variable {d : ℕ} {Z W V : Type u}
  [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace V] [Nonempty Z]
  [CompactSpace Z] [CompactSpace W] [CompactSpace V]
  {R : Manifold d .euclidean Z}
  (L : CollaredEnd R W) (K : CollaredEnd R V)

private abbrev EndGluing := GluedSpace (Subtype.val ∘ L.endMap) (Subtype.val ∘ K.endMap)
  L.endClosed.injective K.endClosed.injective

private abbrev SideType (b : Bool) : Type u := if b then V else W

private instance sideTopology (b : Bool) : TopologicalSpace (SideType (W := W) (V := V) b) :=
  match b with
  | false => inferInstanceAs (TopologicalSpace W)
  | true => inferInstanceAs (TopologicalSpace V)

private def gluingSide (b : Bool) : CollaredEnd R (SideType (W := W) (V := V) b) :=
  match b with
  | false => L
  | true => K

private def gluedSide (b : Bool) : SideType (W := W) (V := V) b → EndGluing L K :=
  match b with
  | false => glueLeft _ _ L.endClosed K.endClosed
  | true => glueRight _ _ L.endClosed K.endClosed

omit [CompactSpace Z] [CompactSpace W] [CompactSpace V] in
private theorem gluedSide_injective (b : Bool) : Function.Injective (gluedSide L K b) := by
  cases b
  · exact glueLeft_injective _ _ L.endClosed K.endClosed
  · exact glueRight_injective _ _ L.endClosed K.endClosed

private abbrev selectedEnd (b : Bool) : Z → SideType (W := W) (V := V) b :=
  Subtype.val ∘ (gluingSide L K b).endMap

private abbrev away (b : Bool) : Set (SideType (W := W) (V := V) b) :=
  (range (selectedEnd L K b))ᶜ

omit [CompactSpace Z] [CompactSpace W] [CompactSpace V] in
private theorem away_open (b : Bool) : IsOpen (away L K b) :=
  (gluingSide L K b).endClosed.isClosed_range.isOpen_compl

private theorem gluedSide_away_open (b : Bool) :
    IsOpenEmbedding (fun x : away L K b => gluedSide L K b x.val) := by
  let : T2Space W := L.manifold.topologicalManifold.hausdorff
  let : T2Space V := K.manifold.topologicalManifold.hausdorff
  cases b
  · exact glueLeft_away_openEmbedding _ _ L.endClosed K.endClosed
  · exact glueRight_away_openEmbedding _ _ L.endClosed K.endClosed

omit [CompactSpace Z] [CompactSpace W] [CompactSpace V] in
private theorem gluedSide_not_other {b b' : Bool}
    (h : b ≠ b') (x : away L K b) (y : SideType (W := W) (V := V) b') :
    gluedSide L K b x.val ≠ gluedSide L K b' y := by
  cases b <;> cases b'
  · exact (h rfl).elim
  · exact fun he => x.property ((glueLeft_mem_right _ _ L.endClosed K.endClosed _).mp ⟨y, he.symm⟩)
  · exact fun he => x.property ((glueRight_mem_left _ _ L.endClosed K.endClosed _).mp ⟨y, he.symm⟩)
  · exact (h rfl).elim

omit [CompactSpace Z] [CompactSpace W] [CompactSpace V] in
private theorem exists_signedEndGluing :
    ∃ F : Z × SignedInterval → EndGluing L K, IsOpenEmbedding F ∧
      ∀ b p, F (p.1, signedTime b p.2) = gluedSide L K b ((gluingSide L K b).parametrize p) := by
  obtain ⟨F, hF, h₁, h₂⟩ := exists_gluedSignedCollar _ _ L.endClosed.injective K.endClosed.injective
    L.parametrize_open K.parametrize_open (fun z => L.collar.zero_section (L.endMap z))
    (fun z => K.collar.zero_section (K.endMap z))
  refine ⟨F, hF, fun b => ?_⟩
  cases b
  · exact h₁
  · exact h₂

variable {F : Z × SignedInterval → EndGluing L K}
  (hF : IsOpenEmbedding F)
  (hSigned : ∀ b p, F (p.1, signedTime b p.2) = gluedSide L K b ((gluingSide L K b).parametrize p))

include hSigned in
omit [CompactSpace Z] [CompactSpace W] [CompactSpace V] in
private theorem signed_of_overlap {b : Bool} {p : Z × SignedInterval} {x : away L K b}
    (hx : F p = gluedSide L K b x.val) :
    (if b then 0 < p.2.val else p.2.val < 0) ∧
      (gluingSide L K b).parametrize (p.1, unsignedTime p.2) = x.val := by
  obtain ⟨r, hr⟩ := signedTime_surj p.2
  have he : gluedSide L K b x.val =
      gluedSide L K r ((gluingSide L K r).parametrize (p.1, unsignedTime p.2)) := by
    rw [← hSigned, hr]
    exact hx.symm
  have h : b = r := Classical.byContradiction fun h => gluedSide_not_other L K h x _ he
  subst r
  have heq := (gluedSide_injective L K b he).symm
  have hn : unsignedTime p.2 ≠ timeZero := by
    intro hz
    apply x.property
    refine ⟨p.1, ?_⟩
    let S := gluingSide L K b
    have hzero : S.parametrize (p.1, timeZero) = selectedEnd L K b p.1 :=
      S.collar.zero_section (S.endMap p.1)
    exact hzero.symm.trans (by simpa only [hz] using heq)
  have hp : 0 < (unsignedTime p.2).val := lt_of_le_of_ne (unsignedTime p.2).property.1
    (fun h => hn (Subtype.ext h.symm))
  refine ⟨?_, heq⟩
  rw [← hr]
  cases b
  · change -(unsignedTime p.2).val < 0
    exact neg_lt_zero.mpr hp
  · exact hp

include hF hSigned in
private theorem seam_bulk_germs {b : Bool} [Nonempty (away L K b)]
    {c : ModelChart (d + 1) .halfSpace (SideType (W := W) (V := V) b)}
    (hc : c ∈ (gluingSide L K b).manifold.smoothStructure.val)
    {a : ModelChart d .euclidean Z} (ha : a ∈ R.smoothStructure.val)
    {e : ModelChart (d + 1) .halfSpace (EndGluing L K)}
    (he : ∀ p : Z × SignedInterval, p.1 ∈ a.source →
      (e (F p)).val = Fin.snoc (a p.1).val (p.2.val + 1))
    {p : Z × SignedInterval} (hp : p.1 ∈ a.source) (x : away L K b)
    (hx : F p = gluedSide L K b x.val) (hxc : x.val ∈ c.source) :
    let g := bulkChart (away_open L K b) (gluedSide_away_open L K b) c
    MapData.ChartContDiffAt ⊤ g e id (F p) ∧ MapData.ChartContDiffAt ⊤ e g id (F p) := by
  let S := gluingSide L K b
  let g := bulkChart (away_open L K b) (gluedSide_away_open L K b) c
  obtain ⟨ht, htime⟩ := signed_of_overlap L K hSigned hx
  have hsign := time_of_signed_branch ht
  have hParsed : Continuous (fun y : Z × SignedInterval =>
      S.parametrize (y.1, unsignedTime y.2)) :=
    S.parametrize_open.continuous.comp (continuous_fst.prodMk
      (continuous_unsignedTime.comp continuous_snd))
  have hAt : S.parametrize (p.1, unsignedTime p.2) ∈ away L K b := by
    change (gluingSide L K b).parametrize (p.1, unsignedTime p.2) ∈ away L K b
    rw [htime]
    exact x.property
  have hy : ∀ᶠ y in 𝓝 p, S.parametrize (y.1, unsignedTime y.2) ∈ away L K b :=
    hParsed.continuousAt.eventually ((away_open L K b).mem_nhds hAt)
  have hBulk : (fun y : Z × SignedInterval => (g (F y)).val) =ᶠ[𝓝 p]
      (fun y => (c (S.parametrize (y.1, unsignedTime y.2))).val) := by
    filter_upwards [hsign, hy] with y hs hy'
    have h := hSigned b (y.1, unsignedTime y.2)
    change signedTime b (unsignedTime y.2) = y.2 at hs
    rw [hs] at h
    exact (congrArg (fun z => (g z).val) h).trans
      (congrArg Subtype.val (bulkChart_apply (away_open L K b) (gluedSide_away_open L K b) c
        ⟨S.parametrize (y.1, unsignedTime y.2), hy'⟩))
  have hSeam : (fun y : Z × SignedInterval => (e (F y)).val) =ᶠ[𝓝 p]
      (fun y => Fin.snoc (a y.1).val (y.2.val + 1)) := by
    filter_upwards [(a.open_source.preimage continuous_fst).mem_nhds hp] with y hy'
    exact he y hy'
  let j := (S.endOpen.toOpenPartialHomeomorph S.endMap).symm
  have hInv : (j ∘ S.endMap) =ᶠ[𝓝 p.1] id :=
    Filter.Eventually.of_forall fun _ => S.endOpen.toOpenPartialHomeomorph_left_inv
  obtain ⟨ha₁, ha₂⟩ := collar_germs_under_end_parametrization S.induced S.collar
    S.endSmooth (S.inverseSmooth p.1) hInv ha hp hc (htime.symm ▸ hxc)
  exact glued_mixed_chart_germs (e := g) (b := e) (s := fun y => (a y).val)
    (g := fun y => (c (S.parametrize y)).val) hF hsign hBulk hSeam ha₁ ha₂


private def gluingAtlas : Set (ModelChart (d + 1) .halfSpace (EndGluing L K)) :=
  {e | (∃ (b : Bool) (_h : Nonempty (away L K b)), ∃ c ∈ (gluingSide L K b).manifold.smoothStructure.val,
      e = bulkChart (away_open L K b) (gluedSide_away_open L K b) c) ∨
    ∃ a ∈ R.smoothStructure.val,
      e.source = F '' (a.source ×ˢ (univ : Set SignedInterval)) ∧
      ∀ p : Z × SignedInterval, p.1 ∈ a.source →
        (e (F p)).val = Fin.snoc (a p.1).val (p.2.val + 1)}

include hF hSigned in
private theorem gluingAtlas_covers : IsAtlas (gluingAtlas (F := F) L K) := by
  intro q
  let : Nonempty (EndGluing L K) := ⟨q⟩
  have hrep : ∃ b x, q = gluedSide L K b x := by
    obtain ⟨w | v, hw⟩ := (glueProjection_quotient _ _ L.endClosed.injective K.endClosed.injective).surjective q
    · exact ⟨false, w, hw.symm⟩
    · exact ⟨true, v, hw.symm⟩
  obtain ⟨b, x, rfl⟩ := hrep
  by_cases h : x ∈ range (selectedEnd L K b)
  · obtain ⟨z, rfl⟩ := h
    obtain ⟨a, ha, hza⟩ := R.smoothStructure.property.1.1 z
    obtain ⟨e, hsource, hval⟩ := exists_seamChart hF a
    refine ⟨e, Or.inr ⟨a, ha, hsource, hval⟩, ?_⟩
    rw [hsource]
    refine ⟨(z, signedTime b timeZero), ⟨hza, mem_univ _⟩, ?_⟩
    exact (hSigned b (z, timeZero)).trans
      (congrArg (gluedSide L K b) ((gluingSide L K b).collar.zero_section _))
  · let x' : away L K b := ⟨x, h⟩
    let : Nonempty (away L K b) := ⟨x'⟩
    obtain ⟨c, hc, hxc⟩ := (gluingSide L K b).manifold.smoothStructure.property.1.1 x
    refine ⟨bulkChart (away_open L K b) (gluedSide_away_open L K b) c,
      Or.inl ⟨b, inferInstance, c, hc, rfl⟩, ?_⟩
    rw [bulkChart_source]
    exact ⟨x', hxc, rfl⟩

include hF hSigned in
private theorem gluingAtlas_transition {e e' : ModelChart (d + 1) .halfSpace (EndGluing L K)}
    (he : e ∈ gluingAtlas (F := F) L K) (he' : e' ∈ gluingAtlas (F := F) L K)
    (q : EndGluing L K) (hq : q ∈ e.source) (hq' : q ∈ e'.source) :
    MapData.ChartContDiffAt ⊤ e e' id q := by
  rcases he with ⟨b, h, c, hc, rfl⟩ | ⟨a, ha, hsource, hval⟩
  · rw [bulkChart_source] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    rcases he' with ⟨b', h', c', hc', rfl⟩ | ⟨a, ha, hsource, hval⟩
    · rw [bulkChart_source] at hq'
      obtain ⟨y, hy, heq⟩ := hq'
      have hh : b = b' := Classical.byContradiction fun h =>
        gluedSide_not_other L K h x y.val heq.symm
      subst b'
      have he : x = y := Subtype.ext ((gluedSide_injective L K b heq).symm)
      subst y
      exact bulkChart_same_side_germ (away_open L K b) (gluedSide_away_open L K b) hc hc' hx hy
    · rw [hsource] at hq'
      obtain ⟨p, hp, hpq⟩ := hq'
      rw [← hpq]
      exact (seam_bulk_germs L K hF hSigned hc ha hval hp.1 x hpq hx).1
  · obtain ⟨p, hp, rfl⟩ := hsource ▸ hq
    rcases he' with ⟨b, h, c, hc, rfl⟩ | ⟨a', ha', hsource', hval'⟩
    · rw [bulkChart_source] at hq'
      obtain ⟨x, hx, hpq⟩ := hq'
      exact (seam_bulk_germs L K hF hSigned hc ha hval hp.1 x hpq.symm hx).2
    · obtain ⟨p', hp', hpq⟩ := hsource' ▸ hq'
      have h := hF.injective hpq
      subst p'
      exact seamCharts_germ hF ha ha' hval hval' hp.1 hp'.1

include hF hSigned in
private theorem gluingAtlas_smooth : AtlasData.IsContDiffAtlas ⊤ (gluingAtlas (F := F) L K) :=
  ⟨gluingAtlas_covers L K hF hSigned, fun _ he _ he' => contDiffCompatible_of_germs
    (gluingAtlas_transition L K hF hSigned he he') (gluingAtlas_transition L K hF hSigned he' he)⟩

private noncomputable def gluedManifold : Manifold (d + 1) .halfSpace (EndGluing L K) :=
  letI : T2Space W := L.manifold.topologicalManifold.hausdorff
  letI : T2Space V := K.manifold.topologicalManifold.hausdorff
  letI : SecondCountableTopology W := L.manifold.topologicalManifold.secondCountable
  letI : SecondCountableTopology V := K.manifold.topologicalManifold.secondCountable
  letI : T2Space (EndGluing L K) := gluedSpace_hausdorff _ _ _ _
    L.endClosed.continuous K.endClosed.continuous
  letI : SecondCountableTopology (EndGluing L K) := gluedSpace_secondCountable _ _ _ _
    L.endClosed.continuous K.endClosed.continuous
  let h := gluingAtlas_smooth L K hF hSigned
  ⟨⟨inferInstance, inferInstance, gluingAtlas (F := F) L K, h.1⟩,
    ⟨maximalExtension ⊤ _, maximalExtension_isMaximal h⟩⟩

private theorem glueBoundary_away_iff (b : Bool) (x : away L K b) :
    gluedSide L K b x.val ∈ boundary (gluedManifold L K hF hSigned) ↔
      x.val ∈ boundary (gluingSide L K b).manifold := by
  let : Nonempty (away L K b) := ⟨x⟩
  obtain ⟨c, hc, hx⟩ := (gluingSide L K b).manifold.smoothStructure.property.1.1 x.val
  let e := bulkChart (away_open L K b) (gluedSide_away_open L K b) c
  have he : e ∈ (gluedManifold L K hF hSigned).smoothStructure.val :=
    subset_maximalExtension (gluingAtlas_smooth L K hF hSigned) (Or.inl ⟨b, inferInstance, c, hc, rfl⟩)
  have hx' : gluedSide L K b x.val ∈ e.source := by
    rw [bulkChart_source]
    exact ⟨x, hx, rfl⟩
  rw [intrinsicBoundary_iff_chart _ e he _ hx', intrinsicBoundary_iff_chart _ c hc _ hx]
  exact Iff.of_eq (congrArg (fun y => y.val ∈ BoundaryData.modelFace (d + 1) .halfSpace)
    (bulkChart_apply (away_open L K b) (gluedSide_away_open L K b) c x))

private theorem glueBoundary_off_signed (p : Z × SignedInterval) :
    F p ∉ boundary (gluedManifold L K hF hSigned) := by
  let : Nonempty (EndGluing L K) := ⟨F p⟩
  obtain ⟨a, ha, hp⟩ := R.smoothStructure.property.1.1 p.1
  obtain ⟨e, hsource, hval⟩ := exists_seamChart hF a
  have he : e ∈ (gluedManifold L K hF hSigned).smoothStructure.val :=
    subset_maximalExtension (gluingAtlas_smooth L K hF hSigned) (Or.inr ⟨a, ha, hsource, hval⟩)
  have hx : F p ∈ e.source := hsource.symm ▸
    (show F p ∈ F '' (a.source ×ˢ univ) from ⟨p, ⟨hp, mem_univ _⟩, rfl⟩)
  rw [intrinsicBoundary_iff_chart _ _ he _ hx, hval p hp]
  change ¬ (Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) (a p.1).val (p.2.val + 1)
    (Fin.last d) = 0)
  rw [Fin.snoc_last]
  linarith [p.2.property.1]

end GluingAtlas

section BoundarySwap

open Topology

private theorem disjointUnionComm_inr (A B : FiniteManifold.{u}) (x : B.Carrier) :
    (disjointUnionComm A B).toEquiv (disjointUnionEquiv A B (.inr x)) =
      disjointUnionEquiv B A (.inl x) := by
  rcases x with ⟨i, x⟩
  rw [disjointUnionEquiv_right, disjointUnionEquiv_left]
  let e : Fin (A.count + B.count) ≃ Fin (B.count + A.count) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine Sigma.ext ?_ ?_
  · change e (i.natAdd A.count) = i.castAdd A.count
    simp [e]
  · exact ((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _).symm

private def swapEnds {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold (d + 1) k M} {T : Manifold d .euclidean (boundary S)}
    {A B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion A B)) :
    (onePiece T).Diffeomorph (disjointUnion B A) :=
  finiteDiffeomorph_trans f (disjointUnionComm A B)

private theorem leftEndMap_swap {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold (d + 1) k M} {T : Manifold d .euclidean (boundary S)}
    {A B : FiniteManifold.{u}} (f : (onePiece T).Diffeomorph (disjointUnion A B))
    (x : B.Carrier) :
    leftEndMap (swapEnds f) x = boundaryEndsHomeomorph f (.inr x) := by
  have h := congrArg (disjointUnionComm A B).toEquiv.symm (disjointUnionComm_inr A B x)
  rw [Equiv.symm_apply_apply] at h
  exact congrArg (fun y => (onePieceHomeomorph T) (f.toEquiv.symm y)) h.symm

end BoundarySwap

section GluedBoundaryTransport

open Topology
open SmoothManifolds.CollarData (CollarTime)
open Specs.Geo06.CollarDouble (signedTime)
open private germ_from_openEmbedding germ_congr_input from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble

variable {d : ℕ} {Z W V : Type u} [TopologicalSpace Z] [Nonempty Z]
  [TopologicalSpace W] [TopologicalSpace V]
  [CompactSpace Z] [CompactSpace W] [CompactSpace V] {R : Manifold d .euclidean Z}
  (L : CollaredEnd R W) (K : CollaredEnd R V)
  {F : Z × SignedInterval → EndGluing L K}
  (hF : IsOpenEmbedding F)
  (hSig : ∀ b p, F (p.1, signedTime b p.2) = gluedSide L K b ((gluingSide L K b).parametrize p))

private def liftUnusedBoundary (b : Bool)
    (x : {p : boundary (gluingSide L K b).manifold // p.val ∈ away L K b}) :
    boundary (gluedManifold L K hF hSig) :=
  ⟨gluedSide L K b x.val.val, (glueBoundary_away_iff L K hF hSig b ⟨x.val.val, x.property⟩).mpr
    x.val.property⟩

private theorem liftUnusedBoundary_open (b : Bool) :
    IsOpenEmbedding (liftUnusedBoundary L K hF hSig b) := by
  let D := boundary (gluedManifold L K hF hSig)
  let f (x : away L K b) := gluedSide L K b x.val
  let P := {p : boundary (gluingSide L K b).manifold | p.val ∈ away L K b}
  let e : P ≃ₜ (f ⁻¹' D) :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, (liftUnusedBoundary L K hF hSig b x).property⟩
      invFun := fun y => ⟨⟨y.val.val, (glueBoundary_away_iff L K hF hSig b y.val).mp y.property⟩,
        y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact ((gluedSide_away_open L K b).restrictPreimage D).comp e.isOpenEmbedding

private theorem glueBoundary_faceCharts
    {U : Manifold d .euclidean (boundary (gluedManifold L K hF hSig))}
    (hU : HasInducedBoundaryCharts (d + 1) (gluedManifold L K hF hSig) U)
    (b : Bool) (x : {p : boundary (gluingSide L K b).manifold // p.val ∈ away L K b}) :
    ∃ e ∈ (gluingSide L K b).face.smoothStructure.val, ∃ e' ∈ U.smoothStructure.val,
      x.val ∈ e.source ∧ liftUnusedBoundary L K hF hSig b x ∈ e'.source ∧
      ∀ y : {p : boundary (gluingSide L K b).manifold // p.val ∈ away L K b},
        y.val ∈ e.source → (e' (liftUnusedBoundary L K hF hSig b y)).val = (e y.val).val := by
  let S := gluingSide L K b
  let : Nonempty (away L K b) := ⟨⟨x.val.val, x.property⟩⟩
  obtain ⟨c, hc, hx⟩ := S.manifold.smoothStructure.property.1.1 x.val.val
  let c' := bulkChart (away_open L K b) (gluedSide_away_open L K b) c
  have hc' : c' ∈ (gluedManifold L K hF hSig).smoothStructure.val :=
    subset_maximalExtension (gluingAtlas_smooth L K hF hSig)
      (Or.inl ⟨b, inferInstance, c, hc, rfl⟩)
  have hx' : (liftUnusedBoundary L K hF hSig b x).val ∈ c'.source := by
    rw [bulkChart_source]
    exact ⟨⟨x.val.val, x.property⟩, hx, rfl⟩
  obtain ⟨e, he, hs, _, hcoord⟩ := S.induced c hc ⟨⟨x.val, hx⟩⟩
  obtain ⟨e', he', hs', _, hcoord'⟩ := hU c' hc'
    ⟨⟨liftUnusedBoundary L K hF hSig b x, hx'⟩⟩
  refine ⟨e, he, e', he', hs.symm ▸ hx, hs'.symm ▸ hx', ?_⟩
  intro y hy
  have hyc : y.val ∈ Subtype.val ⁻¹' c.source := hs ▸ hy
  have hyc' : (liftUnusedBoundary L K hF hSig b y).val ∈ c'.source := by
    rw [bulkChart_source]
    exact ⟨⟨y.val.val, y.property⟩, hyc, rfl⟩
  have hy' : liftUnusedBoundary L K hF hSig b y ∈ e'.source := hs'.symm ▸ hyc'
  funext i
  rw [hcoord' _ hy' i, hcoord _ hy i]
  exact congrFun (congrArg Subtype.val
    (bulkChart_apply (away_open L K b) (gluedSide_away_open L K b) c
      ⟨y.val.val, y.property⟩)) i.castSucc

private structure BoundaryParametrization {d : ℕ} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (A : Manifold d .euclidean X) (B : Manifold d .euclidean Y) where
  toFun : X → Y
  openEmbedding : IsOpenEmbedding toFun
  smooth : Smooth.IsSmoothMap A B toFun
  inverseSmooth : ∀ [Nonempty X] x, ManifoldSmoothAt B.smoothStructure.val A.smoothStructure.val
    (openEmbedding.toOpenPartialHomeomorph toFun).symm (toFun x)

private noncomputable def liftBoundaryParametrization
    {U : Manifold d .euclidean (boundary (gluedManifold L K hF hSig))}
    (hU : HasInducedBoundaryCharts (d + 1) (gluedManifold L K hF hSig) U)
    (b : Bool) {X : Type u} [TopologicalSpace X] {A : Manifold d .euclidean X}
    (q : BoundaryParametrization A (gluingSide L K b).face)
    (hAway : ∀ x, (q.toFun x).val ∈ away L K b) : BoundaryParametrization A U := by
  let S := gluingSide L K b
  let q' (x : X) := liftUnusedBoundary L K hF hSig b ⟨q.toFun x, hAway x⟩
  have hq' : IsOpenEmbedding q' := (liftUnusedBoundary_open L K hF hSig b).comp
    (openEmbedding_into_subtype (A := Subtype.val ⁻¹' (away L K b)) q.openEmbedding hAway)
  refine ⟨q', hq', ?_, ?_⟩
  · intro x
    obtain ⟨e, he, e', he', hx, hx', hcoord⟩ :=
      glueBoundary_faceCharts L K hF hSig hU b ⟨q.toFun x, hAway x⟩
    obtain ⟨a, ha, hxa⟩ := A.smoothStructure.property.1.1 x
    have h := (q.smooth x).2 a ha e he hxa hx
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ A.smoothStructure.property.1
      U.smoothStructure.property.1 _ _).mpr
    refine ⟨hq'.continuous.continuousAt, a, ha, e', he', hxa, hx', LocalCoordinateExtension.congr h ?_⟩
    filter_upwards [q.openEmbedding.continuous.continuousAt.eventually (e.open_source.mem_nhds hx)]
      with y hy
    exact (hcoord ⟨q.toFun y, hAway y⟩ hy).symm
  · intro _ x
    let f := q.openEmbedding.toOpenPartialHomeomorph q.toFun
    let g := hq'.toOpenPartialHomeomorph q'
    have hg : g.symm (q' x) = x := hq'.toOpenPartialHomeomorph_left_inv
    have hgTarget : q' x ∈ g.target :=
      (IsOpenEmbedding.toOpenPartialHomeomorph_target q' hq').symm ▸ mem_range_self x
    obtain ⟨e, he, e', he', hx, hx', hcoord⟩ :=
      glueBoundary_faceCharts L K hF hSig hU b ⟨q.toFun x, hAway x⟩
    obtain ⟨a, ha, hxa⟩ := A.smoothStructure.property.1.1 x
    have hfx : f.symm (q.toFun x) ∈ a.source :=
      q.openEmbedding.toOpenPartialHomeomorph_left_inv.symm ▸ hxa
    have h := (q.inverseSmooth x).2 e he a ha hx hfx
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ U.smoothStructure.property.1
      A.smoothStructure.property.1 _ _).mpr
    refine ⟨g.continuousAt_symm hgTarget, e', he', a, ha, hx', hg.symm ▸ hxa, ?_⟩
    apply germ_from_openEmbedding hq' (g := fun y => (e' y).val) (h := fun y => (a (g.symm y)).val)
    have h0 := LocalCoordinateExtension.precomp (h := q.toFun) (p := x) h
      q.openEmbedding.continuous.continuousAt rfl
    have h1 : LocalCoordinateExtension ⊤ (fun y => (e (q.toFun y)).val)
        (fun y => (a (g.symm (q' y))).val) x :=
      LocalCoordinateExtension.congr h0 (Filter.Eventually.of_forall fun y =>
        congrArg (fun z => (a z).val) ((q.openEmbedding.toOpenPartialHomeomorph_left_inv (x := y)).trans
          (hq'.toOpenPartialHomeomorph_left_inv (x := y)).symm))
    refine germ_congr_input h1 ?_
    filter_upwards [q.openEmbedding.continuous.continuousAt.eventually (e.open_source.mem_nhds hx)]
      with y hy
    exact (hcoord ⟨q.toFun y, hAway y⟩ hy).symm

end GluedBoundaryTransport

section FiniteBoundaryParams

open Topology

variable {r d : ℕ} {X : Fin r → Type u} [∀ i, TopologicalSpace (X i)]
  (A : (i : Fin r) → Manifold d .euclidean (X i))

private def ordinaryPieces : FiniteManifold.{u} :=
  ⟨r, X, fun _ => inferInstance, fun _ => d, fun _ => .euclidean, A⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def parametrizationsDiffeomorph {Y : Type u} [TopologicalSpace Y]
    {B : Manifold d .euclidean Y} (P : (i : Fin r) → BoundaryParametrization (A i) B)
    (h : Function.Bijective (fun x : Σ i, X i => (P x.1).toFun x.2)) :
    (ordinaryPieces A).Diffeomorph (onePiece B) := by
  let E := Equiv.ofBijective _ h
  let H : (ordinaryPieces A).Carrier ≃ (onePiece B).Carrier :=
    E.trans (onePieceHomeomorph B).symm.toEquiv
  refine ⟨H, fun i x => ⟨(0 : Fin 1), (P i).toFun, (P i).smooth x, Filter.EventuallyEq.rfl⟩, ?_⟩
  intro i z
  change Y at z
  let j : Fin r := (E.symm z).1
  let x : X j := (E.symm z).2
  have hz : (P j).toFun x = z := E.apply_symm_apply z
  let : Nonempty (X j) := ⟨x⟩
  let e := (P j).openEmbedding.toOpenPartialHomeomorph (P j).toFun
  have ht : z ∈ e.target := by
    have he := IsOpenEmbedding.toOpenPartialHomeomorph_target (P j).toFun (P j).openEmbedding
    exact he.symm ▸ ⟨x, hz⟩
  refine ⟨j, e.symm, hz ▸ (P j).inverseSmooth x, ?_⟩
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  change Y at y
  change E.symm y = ⟨j, e.symm y⟩
  apply E.injective
  exact (E.apply_symm_apply y).trans (e.right_inv hy).symm

private noncomputable def onePieceBoundaryParam {d : ℕ} {k : ModelKind} {M X : Type u}
    [TopologicalSpace M] [TopologicalSpace X] {S : Manifold (d + 1) k M}
    {T : Manifold d .euclidean (boundary S)} {A : Manifold d .euclidean X}
    {B : FiniteManifold.{u}}
    (e : (onePiece T).Diffeomorph (disjointUnion (onePiece A) B)) :
    BoundaryParametrization A T :=
  ⟨leftEndParam e, leftEndParam_embedding e, leftEnd_parametrization_smooth e,
    fun x => leftEndParam_inverse_smooth e x⟩

end FiniteBoundaryParams

section CollarComposition

open Topology
open SmoothManifolds.CollarData (SmoothCollar CollarTime timeZero)
open Specs.Geo06.CollarDouble (signedTime)

private def collaredOnePieceEnd {d : ℕ} {W Z : Type} [TopologicalSpace W]
    [TopologicalSpace Z] [Nonempty Z] {S : Manifold (d + 1) .halfSpace W}
    {T : Manifold d .euclidean (boundary S)} {R : Manifold d .euclidean Z}
    {B : FiniteManifold.{0}} (hT : HasInducedBoundaryCharts (d + 1) S T)
    (c : SmoothCollar S) (e : (onePiece T).Diffeomorph (disjointUnion (onePiece R) B)) :
    CollaredEnd R W :=
  ⟨S, T, hT, c, leftEndParam e, leftEndParam_embedding e,
    (leftEnd_closedEmbedding e).comp (onePieceHomeomorph R).symm.isClosedEmbedding,
    leftEnd_parametrization_smooth e, leftEndParam_inverse_smooth e⟩

private theorem otherEnd_disjoint {d : ℕ} {W Z X : Type} [TopologicalSpace W] [TopologicalSpace Z]
    [TopologicalSpace X] {S : Manifold (d + 1) .halfSpace W}
    {T : Manifold d .euclidean (boundary S)} {R : Manifold d .euclidean Z}
    {A : Manifold d .euclidean X}
    (f : (onePiece T).Diffeomorph (disjointUnion (onePiece R) (onePiece A))) (x : X) :
    (leftEndParam (swapEnds f) x).val ∉ range (Subtype.val ∘ leftEndParam f) := by
  rintro ⟨z, hz⟩
  have he := Subtype.ext hz
  change boundaryEndsHomeomorph f (.inl ⟨(0 : Fin 1), z⟩) =
    leftEndMap (swapEnds f) ⟨(0 : Fin 1), x⟩ at he
  rw [leftEndMap_swap] at he
  have h := (boundaryEndsHomeomorph f).injective he
  cases h

private theorem otherEnd_covers {d : ℕ} {W Z X : Type} [TopologicalSpace W] [TopologicalSpace Z]
    [TopologicalSpace X] {S : Manifold (d + 1) .halfSpace W}
    {T : Manifold d .euclidean (boundary S)} {R : Manifold d .euclidean Z}
    {A : Manifold d .euclidean X}
    (f : (onePiece T).Diffeomorph (disjointUnion (onePiece R) (onePiece A)))
    (p : boundary S) (hp : p.val ∉ range (Subtype.val ∘ leftEndParam f)) :
    ∃ x, leftEndParam (swapEnds f) x = p := by
  obtain ⟨⟨i, z⟩ | ⟨i, x⟩, h⟩ := (boundaryEndsHomeomorph f).surjective p
  · change Fin 1 at i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact (hp ⟨z, congrArg Subtype.val h⟩).elim
  · change Fin 1 at i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    refine ⟨x, ?_⟩
    exact (leftEndMap_swap f _).trans h

private structure BoundaryAssemblyPiece {d : ℕ} {Y : Type} [TopologicalSpace Y]
    (U : Manifold d .euclidean Y) where
  carrier : Type
  topology : TopologicalSpace carrier
  atlas : @Manifold d .euclidean carrier topology
  param : @BoundaryParametrization d carrier Y topology _ atlas U

private theorem compact_bordism_glue {d : ℕ} {W V X Y Z : Type}
    [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Nonempty Z] [CompactSpace W] [CompactSpace V] [CompactSpace Z]
    {S : Manifold (d + 1) .halfSpace W} {T : Manifold (d + 1) .halfSpace V}
    {S' : Manifold d .euclidean (boundary S)} {T' : Manifold d .euclidean (boundary T)}
    {R : Manifold d .euclidean Z} {A : Manifold d .euclidean X} {C : Manifold d .euclidean Y}
    (hS : HasInducedBoundaryCharts (d + 1) S S') (hT : HasInducedBoundaryCharts (d + 1) T T')
    (cS : SmoothCollar S) (cT : SmoothCollar T)
    (f : (onePiece S').Diffeomorph (disjointUnion (onePiece R) (onePiece A)))
    (g : (onePiece T').Diffeomorph (disjointUnion (onePiece R) (onePiece C))) :
    HasBordism d (onePiece A) (onePiece C) := by
  let L := collaredOnePieceEnd hS cS f
  let K := collaredOnePieceEnd hT cT g
  obtain ⟨F, hF, hSig⟩ := exists_signedEndGluing L K
  let P := gluedManifold L K hF hSig
  obtain ⟨U, hu, hU⟩ := boundaryAtlasExists P
  let e := liftBoundaryParametrization L K hF hSig hU false
    (onePieceBoundaryParam (swapEnds f)) (otherEnd_disjoint f)
  let e' := liftBoundaryParametrization L K hF hSig hU true
    (onePieceBoundaryParam (swapEnds g)) (otherEnd_disjoint g)
  have hsum : Function.Bijective (Sum.elim e.toFun e'.toFun) := by
    constructor
    · rintro (x | y) (x' | y') h
      · exact congrArg Sum.inl (e.openEmbedding.injective h)
      · exact (gluedSide_not_other L K Bool.false_ne_true
          ⟨(leftEndParam (swapEnds f) x).val, otherEnd_disjoint f x⟩
          (leftEndParam (swapEnds g) y').val (congrArg Subtype.val h)).elim
      · exact (gluedSide_not_other L K (Ne.symm Bool.false_ne_true)
          ⟨(leftEndParam (swapEnds g) y).val, otherEnd_disjoint g y⟩
          (leftEndParam (swapEnds f) x').val (congrArg Subtype.val h)).elim
      · exact congrArg Sum.inr (e'.openEmbedding.injective h)
    · intro p
      have hd : ∃ b x, gluedSide L K b x = p.val := by
        obtain ⟨w | v, hw⟩ := (glueProjection_quotient _ _ L.endClosed.injective K.endClosed.injective).surjective p.val
        · exact ⟨false, w, hw⟩
        · exact ⟨true, v, hw⟩
      obtain ⟨b, x, hx⟩ := hd
      have hAway : x ∈ away L K b := by
        rintro ⟨z, rfl⟩
        have he : F (z, signedTime b timeZero) = p.val :=
          (hSig b (z, timeZero)).trans
            ((congrArg (gluedSide L K b) ((gluingSide L K b).collar.zero_section _)).trans hx)
        exact glueBoundary_off_signed L K hF hSig _ (he.symm ▸ p.property)
      have hface := (glueBoundary_away_iff L K hF hSig b ⟨x, hAway⟩).mp (hx.symm ▸ p.property)
      cases b
      · obtain ⟨z, hz⟩ := otherEnd_covers f ⟨x, hface⟩ hAway
        exact ⟨.inl z, Subtype.ext ((congrArg (fun q : boundary S => gluedSide L K false q.val) hz).trans hx)⟩
      · obtain ⟨z, hz⟩ := otherEnd_covers g ⟨x, hface⟩ hAway
        exact ⟨.inr z, Subtype.ext ((congrArg (fun q : boundary T => gluedSide L K true q.val) hz).trans hx)⟩
  let pieces (i : Fin 2) : BoundaryAssemblyPiece U :=
    match i.val with
    | 0 => ⟨X, inferInstance, A, e⟩
    | _ + 1 => ⟨Y, inferInstance, C, e'⟩
  let X' (i : Fin 2) := (pieces i).carrier
  let (i : Fin 2) : TopologicalSpace (X' i) := (pieces i).topology
  let atlases (i : Fin 2) : Manifold d .euclidean (X' i) := (pieces i).atlas
  let params (i : Fin 2) : BoundaryParametrization (atlases i) U := (pieces i).param
  have index_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have := i.isLt; change i.val = 1; omega))
  have hp : Function.Bijective (fun x : Σ i, X' i => (params x.1).toFun x.2) := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      rcases index_cases i with rfl | rfl <;> rcases index_cases j with rfl | rfl
      · exact congrArg (Sigma.mk (0 : Fin 2)) (e.openEmbedding.injective h)
      · have hne := hsum.1 (a₁ := Sum.inl x) (a₂ := Sum.inr y) h
        cases hne
      · have hne := hsum.1 (a₁ := Sum.inr x) (a₂ := Sum.inl y) h
        cases hne
      · exact congrArg (Sigma.mk (1 : Fin 2)) (e'.openEmbedding.injective h)
    · intro x
      obtain ⟨a | c, h⟩ := hsum.2 x
      · exact ⟨⟨0, a⟩, h⟩
      · exact ⟨⟨1, c⟩, h⟩
  let H := parametrizationsDiffeomorph atlases params hp
  let G : (ordinaryPieces atlases).Diffeomorph (disjointUnion (onePiece A) (onePiece C)) := by
    refine relabelDiffeomorph (Equiv.refl (Fin 2)) ?_
    intro i
    change Fin 2 at i
    rcases index_cases i with rfl | rfl
    · exact (unionPiece_left (onePiece A) (onePiece C) (0 : Fin 1)).symm
    · exact (unionPiece_right (onePiece A) (onePiece C) (0 : Fin 1)).symm
  exact ⟨EndGluing L K, inferInstance, .halfSpace, P, inferInstance, U, hu, hU,
    ⟨finiteDiffeomorph_trans (finiteDiffeomorph_symm H) G⟩⟩

theorem bordantTrans : bordantTransType := by
  intro d A B C h h'
  by_cases hem : IsEmpty B.manifold.Carrier
  · exact bordant_trans_of_empty_middle h h' hem
  · let : Nonempty B.manifold.Carrier := not_isEmpty_iff.mp hem
    let : CompactSpace B.manifold.Carrier := (manifoldClosed B).1
    obtain ⟨a, _, ⟨ea⟩⟩ := realize A
    obtain ⟨b, _, ⟨eb⟩⟩ := realize B
    obtain ⟨c, _, ⟨ec⟩⟩ := realize C
    obtain ⟨W, tW, k, S, hW, S', hs, hS, ⟨e⟩⟩ := hasBordism_changeEnds h ea eb
    let : TopologicalSpace W := tW
    let : CompactSpace W := hW
    obtain ⟨V, tV, l, T, hV, T', ht, hT, ⟨f⟩⟩ := hasBordism_changeEnds h' eb ec
    let : TopologicalSpace V := tV
    let : CompactSpace V := hV
    cases k with
    | euclidean =>
      have hEmpty := (empty_of_euclidean_bordism e).2
      exact (hEmpty.false ((onePieceHomeomorph b).symm (Classical.arbitrary B.manifold.Carrier))).elim
    | halfSpace =>
      cases l with
      | euclidean =>
        have hEmpty := (empty_of_euclidean_bordism f).1
        exact (hEmpty.false ((onePieceHomeomorph b).symm (Classical.arbitrary B.manifold.Carrier))).elim
      | halfSpace =>
        obtain ⟨_, _, _, ⟨cS⟩⟩ := JointGeometry.Collars.collarExists S
        obtain ⟨_, _, _, ⟨cT⟩⟩ := JointGeometry.Collars.collarExists T
        exact hasBordism_changeEnds (compact_bordism_glue hS hT cS cT (swapEnds e) f)
          (finiteDiffeomorph_symm ea) (finiteDiffeomorph_symm ec)

theorem classOfEqIff : classOfEqIffType :=
  fun A B => classOf_eq_iff_of_trans bordantTrans A B

end CollarComposition

/-- The class of an ordinary closed smooth manifold, using a coded representative. -/
noncomputable def closedClass {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d k M) (hS : IsClosedManifold S) : N d :=
  classOf (Classical.choose (represents S hS))

/-- Every smooth identification with a coded representative gives the same class. -/
theorem closedClass_eq_classOf {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold d k M} (hS : IsClosedManifold S) {A : Representative d}
    (e : (onePiece S).Diffeomorph A.manifold) : closedClass S hS = classOf A := by
  obtain ⟨f⟩ := Classical.choose_spec (represents S hS)
  exact classOf_eq_of_bordant (bordant_of_diffeomorph
    (finiteDiffeomorph_trans (finiteDiffeomorph_symm f) e))

/-- The class equality criterion for ordinary closed manifolds. -/
theorem closedClass_eq_iff {d : ℕ} {a b : ModelKind} {M P : Type}
    [TopologicalSpace M] [TopologicalSpace P]
    {S : Manifold d a M} {T : Manifold d b P}
    (hS : IsClosedManifold S) (hT : IsClosedManifold T) :
    closedClass S hS = closedClass T hT ↔ HasBordism d (onePiece S) (onePiece T) := by
  obtain ⟨A, ⟨e⟩⟩ := represents S hS
  obtain ⟨B, ⟨f⟩⟩ := represents T hT
  rw [closedClass_eq_classOf hS e, closedClass_eq_classOf hT f]
  exact (classOfEqIff A B).trans
    ⟨fun h => hasBordism_changeEnds h (finiteDiffeomorph_symm e) (finiteDiffeomorph_symm f),
     fun h => hasBordism_changeEnds h e f⟩

end JointGeometry.Bordism
