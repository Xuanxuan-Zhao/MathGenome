import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.TupleTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.OperatorSegal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.TensorOperators

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Limits Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08.Operadic Specs.JointFoundations.FND08.D04_03
noncomputable section
namespace JointFoundations.FND08.D04_03
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
attribute [local instance] uliftCategory

section
variable {E : SSet.{u}} (p : E ⟶ Base) (n : FinStar)
abbrev coord (j : Fin n.size) : powers p n ⟶ E :=
  Pi.π (fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet) j ≫ (fiber p ⟨1⟩).ι

lemma coord_ext {d : ℕ} {x y : (powers p n) _⦋d⦌}
    (h : ∀ j, (coord p n j).app _ x = (coord p n j).app _ y) : x = y := by
  apply yonedaEquiv.symm.injective
  apply Pi.hom_ext
  intro j
  rw [← cancel_mono (fiber p ⟨1⟩).ι,Category.assoc,Category.assoc]
  exact (yonedaEquiv_symm_comp x (coord p n j)).trans
    ((congrArg yonedaEquiv.symm (h j)).trans (yonedaEquiv_symm_comp y (coord p n j)).symm)

lemma assemble {d : ℕ} (x : Fin n.size → E _⦋d⦌)
    (h : ∀ j, yonedaEquiv.symm (x j) ≫ p = SSet.const (pt ⟨1⟩)) :
    ∃ y : (powers p n) _⦋d⦌, ∀ j, (coord p n j).app _ y = x j := by
  choose f hf using fun j => InertComparison.factor p ⟨1⟩ _ (h j)
  refine ⟨yonedaEquiv (Pi.lift f),fun j => ?_⟩
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply]
  unfold coord
  rw [Pi.lift_comp_π_assoc,hf]

variable {p n} {x y : (powers p n) _⦋0⦌}

lemma joinEdges
    (e : ∀ j, Edge ((coord p n j).app _ x) ((coord p n j).app _ y))
    (he : ∀ j, yonedaEquiv.symm (e j).edge ≫ p = line (𝟙 (FinStar.mk 1))) :
    ∃ f : Edge x y, ∀ j, (coord p n j).app _ f.edge = (e j).edge := by
  obtain ⟨v,hv⟩ := assemble p n (fun j => (e j).edge)
    (fun j => (he j).trans (InertSquares.lineId _))
  refine ⟨Edge.mk v ?_ ?_,hv⟩
  · apply coord_ext
    intro j
    rw [δ_naturality_apply,hv,Edge.src_eq]
  · apply coord_ext
    intro j
    rw [δ_naturality_apply,hv,Edge.tgt_eq]

/-- The two short edges lie over identities. Uniqueness of inner horn fillers
in the base forces the entire triangle into the unary fiber. -/
lemma joinTriangles
    {e : ∀ j, Edge ((coord p n j).app _ x) ((coord p n j).app _ y)}
    {f : ∀ j, Edge ((coord p n j).app _ y) ((coord p n j).app _ x)}
    (he : ∀ j, yonedaEquiv.symm (e j).edge ≫ p = line (𝟙 (FinStar.mk 1)))
    (hf : ∀ j, yonedaEquiv.symm (f j).edge ≫ p = line (𝟙 (FinStar.mk 1)))
    (t : ∀ j, Nonempty (Edge.CompStruct (e j) (f j) (.id _)))
    (a : Edge x y) (b : Edge y x)
    (ha : ∀ j, (coord p n j).app _ a.edge = (e j).edge)
    (hb : ∀ j, (coord p n j).app _ b.edge = (f j).edge) :
    Nonempty (Edge.CompStruct a b (.id _)) := by
  let s := fun j => Classical.choice (t j)
  have over (j) : yonedaEquiv.symm (s j).simplex ≫ p = SSet.const (pt ⟨1⟩) := by
    apply Recovery.horn_inj (i := (1 : Fin 3)) (by decide) (by decide)
    apply horn₂₁.isPushout.hom_ext
    · rw [horn.ι_ι_assoc,horn.ι_ι_assoc,← Category.assoc,stdSimplex.δ_comp_yonedaEquiv_symm,
        (s j).d₂,he,InertSquares.lineId,comp_const]
    · rw [horn.ι_ι_assoc,horn.ι_ι_assoc,← Category.assoc,stdSimplex.δ_comp_yonedaEquiv_symm,
        (s j).d₀,hf,InertSquares.lineId,comp_const]
  obtain ⟨v,hv⟩ := assemble p n _ over
  refine ⟨Edge.CompStruct.mk v ?_ ?_ ?_⟩
  · apply coord_ext
    intro j
    rw [δ_naturality_apply,hv,(s j).d₂,ha]
  · apply coord_ext
    intro j
    rw [δ_naturality_apply,hv,(s j).d₀,hb]
  · apply coord_ext
    intro j
    rw [δ_naturality_apply,hv,(s j).d₁,Edge.id_edge,Edge.id_edge,σ_naturality_apply]

lemma tupleIso [Quasicategory (powers p n)]
    (h : ∀ j, ∃ c : Edge ((coord p n j).app _ x) ((coord p n j).app _ y),
      Specs.JointFoundations.FND08.Choices.vertical p ⟨1⟩ c) :
    Nonempty (vertex x ≅ vertex y) := by
  choose e he using h
  choose f hf using fun j => (he j).2
  have l := fun j => (he j).1
  have r := fun j => (hf j).1
  obtain ⟨a,ha⟩ := joinEdges e l
  obtain ⟨b,hb⟩ := joinEdges f r
  exact ⟨⟨edgeClass a,edgeClass b,
    (EdgeProof.triangle _ _ _).mp (joinTriangles l r (fun j => (hf j).2.1) a b ha hb),
    (EdgeProof.triangle _ _ _).mp (joinTriangles r l (fun j => (hf j).2.2) b a hb ha)⟩⟩

lemma comparisonEdge [Quasicategory E]
    {F G : (fiber p n).toSSet ⟶ powers p n}
    (hF : IsComparison p n F) (hG : IsComparison p n G)
    (t : (fiber p n).toSSet _⦋0⦌) (j : Fin n.size) :
    ∃ c : Edge ((coord p n j).app _ (F.app _ t)) ((coord p n j).app _ (G.app _ t)),
      Specs.JointFoundations.FND08.Choices.vertical p ⟨1⟩ c := by
  obtain ⟨H,_,_,h,Ht⟩ := hF j
  obtain ⟨K,_,_,k,Kt⟩ := hG j
  obtain ⟨e,he,ce⟩ := Ht t
  obtain ⟨f,hf,cf⟩ := Kt t
  obtain ⟨c,hc,_⟩ := Choices.comparison p (rho (n := n) j) e f
    (by rw [he,Category.assoc,h,lift_snd_assoc,Category.id_comp])
    (by rw [hf,Category.assoc,k,lift_snd_assoc,Category.id_comp]) ce cf
  exact ⟨c,hc⟩

/-- Compare the chosen projections at the inverse image of each tuple under
the coordinate isomorphism. This supplies essential surjectivity for the tuple test. -/
lemma comparisons (hp : InfinityOperad p)
    (h : ∀ n, ∃ G : (fiber p n).toSSet ≅ powers p n, IsComparison p n G.hom) :
    AllComparisons p := by
  have := hp.1
  intro n
  obtain ⟨hx,hy,_,test⟩ := TupleTest.tupleTest p hp.2.1 hp.2.2.1 n
  refine ⟨hx,hy,fun F hF => (test F hF).2.mpr ?_⟩
  intro y
  obtain ⟨G,hG⟩ := h n
  let t := G.inv.app _ y
  have ht : G.hom.app _ t = y := congr($(G.inv_hom_id).app _ y)
  refine ⟨t,?_⟩
  exact ht ▸ (tupleIso (x := F.app _ t) (y := G.hom.app _ t)
    (comparisonEdge hF hG t))
end

theorem tuples : Specs.JointFoundations.FND08.D04_03.tuples.{u} :=
  ⟨TupleTest.tupleTest,TupleTest.fiberTupleTest⟩

theorem symmetric : Specs.JointFoundations.FND08.D04_03.symmetric.{u} := by
  intro E p hp
  have := hp.1
  exact ⟨fun h => ⟨⟨hp,h⟩,OperatorSegal.inner p⟩,fun h => h.1.2⟩

open OperatorSegal
theorem operadicNerveMixed : Specs.JointFoundations.FND08.D04_03.operadicNerveMixed.{u,v,w} := by
  intro P hP
  have h := infinity P hP
  have := h.1
  exact ⟨SOp.category P,SOp.realizes P,proj P,proj_labels P,h,inner _,
    projectionCoordinates P,comparisons h (projectionCoordinates P)⟩

lemma discreteKan (A : Type u) : KanComplex (disc A) := by
  apply KanComplex.iff.mpr
  intro r i a ha
  obtain ⟨k,hk⟩ : ∃ k : Fin (r+2), k ≠ i := by
    by_cases h : i = 0
    · subst i; exact ⟨⟨1,by omega⟩, by simp⟩
    · exact ⟨0, Ne.symm h⟩
  have same (j l : Fin (r+2)) (hj : j ≠ i) (hl : l ≠ i) :
      yonedaEquiv (a j hj) = yonedaEquiv (a l hl) := by
    cases r with
    | zero =>
      have : j = l := by omega
      subst l
      rfl
    | succ r =>
      have aux (j l : Fin (r+3)) (hj : j ≠ i) (hl : l ≠ i) (h : j < l) :
          yonedaEquiv (a j hj) = yonedaEquiv (a l hl) := by
        have e := congrArg SSet.yonedaEquiv (ha.δ_pred_comp j l hj hl h)
        rw [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_δ_comp] at e
        exact e
      rcases lt_trichotomy j l with h|h|h
      · exact aux j l hj hl h
      · subst l; rfl
      · exact (aux l j hl hj h).symm
  refine ⟨yonedaEquiv.symm (show (disc A) _⦋r+1⦌ from (SSet.yonedaEquiv (a k hk) : A)),?_⟩
  intro j hj
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply]
  exact same k j hk hj

open Specs.JointFoundations.FND08.Operators
/-- For discrete operation spaces a universal operator induces a degreewise
isomorphism by precomposition, hence a coCartesian edge of the coherent nerve. -/
lemma discreteLiftsMixed (Q : ColoredOperad.{u,v,w})
    (h : ∀ {m n : FinStar} (a : m ⟶ n) (U : Tuple Q m),
      ∃ (V : Tuple Q n) (s : Over Q a U V), ∀ {k : FinStar} (b : n ⟶ k) (W : Tuple Q k),
        Function.Bijective (fun z : Over Q b V W => Operators.compose s z)) :
    ∀ x n (a : arity (proj (discreteSimp Q)) x ⟶ n), HasLift (proj (discreteSimp Q)) x a := by
  let P := discreteSimp Q
  intro x
  obtain ⟨X,rfl⟩ : ∃ X, v P X = x := ⟨x.obj 0,Box.zero_ext _ _ rfl⟩
  intro n a
  obtain ⟨V,s,hs⟩ := h a X.2
  let Y : Obj P := ⟨n,V⟩
  let t : 𝟙_ SSet ⟶ part P a X.2 Y.2 :=
    { app := fun _ => ↾fun _ => s
      naturality := by intros; rfl }
  refine ⟨v P Y,opEdge P X Y a t,?_,coCart P X Y a t ?_⟩
  · have e := Choices.canonical (proj P) (opEdge P X Y a t)
    rw [opArrow] at e
    exact e
  intro Z b
  refine ⟨NatIso.ofComponents (fun _ => (Equiv.ofBijective _ (hs b Z.2)).toIso) ?_,fun _ _ => rfl⟩
  intros
  rfl

theorem tensorNerveMixed : Specs.JointFoundations.FND08.D04_03.tensorNerveMixed.{u,v,w} := by
  obtain ⟨d,hd⟩ := TensorOperators.construction.{w,u,v}
  refine ⟨d,?_⟩
  intro D _ _ _ T
  obtain ⟨hc,h,hu⟩ := hd D
  refine ⟨hc,h,hu,?_⟩
  let Q := Specs.JointFoundations.FND08.D04.endo T id h
  let P := discreteSimp Q
  have hp := infinity P (fun x z => discreteKan (Q.Op x z))
  have := hp.1
  refine ⟨SOp.category P,SOp.realizes P,proj P,proj_labels P,⟨hp,discreteLiftsMixed Q ?_⟩,
    inner _,projectionCoordinates P,comparisons hp (projectionCoordinates P)⟩
  intro m n a U
  let V : Tuple Q n := fun j => T.obj (fun i : Block.{w} a j => U (idx i))
  exact ⟨V,fun j => 𝟙 (show D from V j),hu a U⟩

lemma discreteLifts (Q : ColoredOperad.{u,u,w})
    (h : ∀ {m n : FinStar} (a : m ⟶ n) (U : Tuple Q m),
      ∃ (V : Tuple Q n) (s : Over Q a U V), ∀ {k : FinStar} (b : n ⟶ k) (W : Tuple Q k),
        Function.Bijective (fun z : Over Q b V W => Operators.compose s z)) :
    ∀ x n (a : arity (proj (discreteSimp Q)) x ⟶ n), HasLift (proj (discreteSimp Q)) x a :=
  discreteLiftsMixed Q h

theorem operadicNerve : Specs.JointFoundations.FND08.D04_03.operadicNerve.{u,w} :=
  operadicNerveMixed.{u,u,w}

theorem tensorNerve : Specs.JointFoundations.FND08.D04_03.tensorNerve.{u,w} :=
  tensorNerveMixed.{u,u,w}

end JointFoundations.FND08.D04_03
