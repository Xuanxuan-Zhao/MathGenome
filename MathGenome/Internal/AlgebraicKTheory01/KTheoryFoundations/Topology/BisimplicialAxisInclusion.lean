import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialAxisInclusion
import Mathlib.Tactic.FinCases

/-! The map from the total two-skeleton presentation to the diagonal presentation. -/

noncomputable section

open CategoryTheory Opposite P202.Cellular
open scoped Simplicial

universe u

namespace KTheoryFoundations.Topology

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal)

abbrev BiSimplex := @BisimplicialAxisSpec.BiSimplex
abbrev biPull := @BisimplicialAxisSpec.biPull
abbrev horizontalFace := @BisimplicialAxisSpec.horizontalFace
abbrev verticalFace := @BisimplicialAxisSpec.verticalFace
abbrev BiEdge := @BisimplicialAxisSpec.BiEdge
abbrev biEndpoints := @BisimplicialAxisSpec.biEndpoints
abbrev horizontalDegeneracy := @BisimplicialAxisSpec.horizontalDegeneracy
abbrev verticalDegeneracy := @BisimplicialAxisSpec.verticalDegeneracy
abbrev biDiagonalEdge := @BisimplicialAxisSpec.biDiagonalEdge
abbrev biRelators := @BisimplicialAxisSpec.biRelators
abbrev simplicialEnds := @BisimplicialAxisSpec.simplicialEnds
abbrev simplexTriangleWord := @BisimplicialAxisSpec.simplexTriangleWord
abbrev deadEdges := @BisimplicialAxisSpec.deadEdges
abbrev simplexRelators := @BisimplicialAxisSpec.simplexRelators

/-- A spanning tree is preserved by relabelling its vertices and selected
edges, with their endpoints. Unselected edges play no role. -/
theorem spanningTreeCongr {V W E F : Type*}
    (d : EdgeEndpoints V E) (d' : EdgeEndpoints W F) {T : Set E} {T' : Set F}
    (α : V ≃ W) (β : T ≃ T')
    (hs : ∀ e : T, d'.source (β e).val = α (d.source e.val))
    (ht : ∀ e : T, d'.target (β e).val = α (d.target e.val))
    (h : d.IsSpanningTree T) : d'.IsSpanningTree T' := by
  have matchEnds (e f : T) (he : d'.ends (β e).val = d'.ends (β f).val) :
      d.ends e.val = d.ends f.val := by
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp he with he | he
    · exact Or.inl ⟨α.injective ((hs e).symm.trans (he.1.trans (hs f))),
        α.injective ((ht e).symm.trans (he.2.trans (ht f)))⟩
    · exact Or.inr ⟨α.injective ((hs e).symm.trans (he.1.trans (ht f))),
        α.injective ((ht e).symm.trans (he.2.trans (hs f)))⟩
  let φ : d.support T ≃g d'.support T' :=
    { toEquiv := α
      map_rel_iff' := by
        intro x y
        constructor
        · rintro ⟨hne,f,hf,he⟩
          obtain ⟨e,eq⟩ := β.surjective ⟨f,hf⟩
          have eq' : (β e).val = f := congrArg Subtype.val eq
          refine ⟨fun h ↦ hne (congrArg α h),e.val,e.property,?_⟩
          rw [← eq',hs,ht] at he
          rcases he with he | he
          · exact Or.inl ⟨α.injective he.1,α.injective he.2⟩
          · exact Or.inr ⟨α.injective he.1,α.injective he.2⟩
        · rintro ⟨hne,e,he,hxy⟩
          refine ⟨fun h ↦ hne (α.injective h),(β ⟨e,he⟩).val,(β ⟨e,he⟩).property,?_⟩
          rw [hs,ht]
          rcases hxy with hxy | hxy
          · exact Or.inl ⟨congrArg α hxy.1,congrArg α hxy.2⟩
          · exact Or.inr ⟨congrArg α hxy.1,congrArg α hxy.2⟩ }
  refine ⟨⟨?_,?_,φ.isAcyclic_iff.mp h.1.2.2⟩,φ.connected_iff.mp h.2⟩
  · intro f hf he
    obtain ⟨e,he'⟩ := β.surjective ⟨f,hf⟩
    have eq' : (β e).val = f := congrArg Subtype.val he'
    rw [← eq',hs,ht] at he
    exact h.1.1 _ e.property (α.injective he)
  · intro f hf g hg hfg
    obtain ⟨e,he⟩ := β.surjective ⟨f,hf⟩
    obtain ⟨e',he'⟩ := β.surjective ⟨g,hg⟩
    change d'.ends (⟨f,hf⟩ : T').val = d'.ends (⟨g,hg⟩ : T').val at hfg
    rw [← he,← he'] at hfg
    have eq : e = e' := Subtype.ext (h.1.2.1 e.property e'.property (matchEnds e e' hfg))
    exact congrArg Subtype.val (he.symm.trans (congrArg β eq |>.trans he'))


theorem biPull_comp (X : BisimplicialSet.{u}) {p'' q'' p' q' p q : ℕ}
    (f : ⦋p''⦌ ⟶ ⦋p'⦌) (g : ⦋q''⦌ ⟶ ⦋q'⦌)
    (f' : ⦋p'⦌ ⟶ ⦋p⦌) (g' : ⦋q'⦌ ⟶ ⦋q⦌) (a : BiSimplex X p q) :
    biPull X f g (biPull X f' g' a) = biPull X (f ≫ f') (g ≫ g') a := by
  let F : (op ⦋p'⦌,op ⦋q'⦌) ⟶ (op ⦋p''⦌,op ⦋q''⦌) := (f.op,g.op)
  let G : (op ⦋p⦌,op ⦋q⦌) ⟶ (op ⦋p'⦌,op ⦋q'⦌) := (f'.op,g'.op)
  change (X.map F) ((X.map G) a) = (X.map (G ≫ F)) a
  rw [Functor.map_comp]
  rfl

private theorem diag_delta (X : BisimplicialSet.{u}) {n : ℕ} (i : Fin (n+2))
    (a : BiSimplex X (n+1) (n+1)) :
    (bisimplicialDiagonal.obj X).δ i a =
      biPull X (SimplexCategory.δ i) (SimplexCategory.δ i) a := rfl

private theorem h_axis (X : BisimplicialSet.{u}) (i : Fin 2)
    (a : BiSimplex X 1 1) :
    biDiagonalEdge X (.inl (verticalFace i a)) =
      biPull X (𝟙 _) (SimplexCategory.σ 0 ≫ SimplexCategory.δ i) a := by
  change biPull X (𝟙 ⦋1⦌) (SimplexCategory.σ 0) (biPull X (𝟙 _) (SimplexCategory.δ i) a) = _
  rw [biPull_comp, Category.id_comp]

private theorem v_axis (X : BisimplicialSet.{u}) (i : Fin 2)
    (a : BiSimplex X 1 1) :
    biDiagonalEdge X (.inr (horizontalFace i a)) =
      biPull X (SimplexCategory.σ 0 ≫ SimplexCategory.δ i) (𝟙 _) a := by
  change biPull X (SimplexCategory.σ 0) (𝟙 ⦋1⦌) (biPull X (SimplexCategory.δ i) (𝟙 _) a) = _
  rw [biPull_comp, Category.id_comp]

private theorem oneSimplexFace_degeneracy (i : Fin 2) :
    SimplexCategory.δ i ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ := by
  apply SimplexCategory.Hom.ext_zero_left
  exact @Subsingleton.elim (Fin 1) _ _ _

theorem biPull_id (X : BisimplicialSet.{u}) {p q : ℕ} (a : BiSimplex X p q) :
    biPull X (𝟙 ⦋p⦌) (𝟙 ⦋q⦌) a = a :=
  ConcreteCategory.congr_hom (X.map_id (op ⦋p⦌,op ⦋q⦌)) a

private theorem axis_face (X : BisimplicialSet.{u}) (i : Fin 2) (a : BiEdge X) :
    (bisimplicialDiagonal.obj X).δ i (biDiagonalEdge X a) =
      a.elim (horizontalFace i) (verticalFace i) := by
  cases a with
  | inl a =>
    change biPull X (SimplexCategory.δ i) (SimplexCategory.δ i)
      (biPull X (𝟙 _) (SimplexCategory.σ 0) a) = biPull X (SimplexCategory.δ i) (𝟙 _) a
    rw [biPull_comp, Category.comp_id, oneSimplexFace_degeneracy]
  | inr a =>
    change biPull X (SimplexCategory.δ i) (SimplexCategory.δ i)
      (biPull X (SimplexCategory.σ 0) (𝟙 _) a) = biPull X (𝟙 _) (SimplexCategory.δ i) a
    rw [biPull_comp, Category.comp_id, oneSimplexFace_degeneracy]

/-- An axis edge runs between its original endpoints in the diagonal model. -/
def bisimplicialAxisEdge (X : BisimplicialSet.{u}) (a : BiEdge X) :
    (bisimplicialDiagonal.obj X).Edge ((biEndpoints X).source a) ((biEndpoints X).target a) :=
  SSet.Edge.mk (biDiagonalEdge X a) (axis_face X 1 a) (axis_face X 0 a)

private theorem square_bottom_right (X : BisimplicialSet.{u}) (a : BiSimplex X 1 1) :
    let t := biPull X (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ 0) a
    ((bisimplicialDiagonal.obj X).δ 2 t =
      biDiagonalEdge X (.inl (verticalFace 1 a))) ∧
    ((bisimplicialDiagonal.obj X).δ 0 t =
      biDiagonalEdge X (.inr (horizontalFace 0 a))) ∧
    ((bisimplicialDiagonal.obj X).δ 1 t = a) := by
  dsimp only
  simp only [diag_delta, biPull_comp, h_axis, v_axis]
  refine ⟨?_,?_,?_⟩
  · rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ (1 : Fin 2) by ext k; fin_cases k <;> rfl]
  · rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 2) by ext k; fin_cases k <;> rfl,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl]
  · rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl, biPull_id]

private theorem square_left_top (X : BisimplicialSet.{u}) (a : BiSimplex X 1 1) :
    let t := biPull X (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ 1) a
    ((bisimplicialDiagonal.obj X).δ 2 t =
      biDiagonalEdge X (.inr (horizontalFace 1 a))) ∧
    ((bisimplicialDiagonal.obj X).δ 0 t =
      biDiagonalEdge X (.inl (verticalFace 0 a))) ∧
    ((bisimplicialDiagonal.obj X).δ 1 t = a) := by
  dsimp only
  simp only [diag_delta, biPull_comp, h_axis, v_axis]
  refine ⟨?_,?_,?_⟩
  · rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ (1 : Fin 2) by ext k; fin_cases k <;> rfl,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl]
  · rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 2) by ext k; fin_cases k <;> rfl]
  · rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl, biPull_id]

private abbrev diag (X : BisimplicialSet.{u}) := bisimplicialDiagonal.obj X

private theorem diag_sigma (X : BisimplicialSet.{u}) (a : BiSimplex X 0 0) :
    (diag X).σ 0 a = biPull X (SimplexCategory.σ 0) (SimplexCategory.σ 0) a := rfl

private theorem axisDegeneracy_h (X : BisimplicialSet.{u}) (a : BiSimplex X 0 0) :
    biDiagonalEdge X (.inl (horizontalDegeneracy 0 a)) = (diag X).σ 0 a := by
  change biPull X (𝟙 ⦋1⦌) (SimplexCategory.σ 0)
      (biPull X (SimplexCategory.σ 0) (𝟙 ⦋0⦌) a) = _
  rw [biPull_comp,Category.id_comp,Category.comp_id,diag_sigma]

private theorem axisDegeneracy_v (X : BisimplicialSet.{u}) (a : BiSimplex X 0 0) :
    biDiagonalEdge X (.inr (verticalDegeneracy 0 a)) = (diag X).σ 0 a := by
  change biPull X (SimplexCategory.σ 0) (𝟙 ⦋1⦌)
      (biPull X (𝟙 ⦋0⦌) (SimplexCategory.σ 0) a) = _
  rw [biPull_comp,Category.comp_id,Category.id_comp,diag_sigma]

private def axisTriangle_h (X : BisimplicialSet.{u}) (a : BiSimplex X 2 0) :
    (diag X) _⦋2⦌ :=
  biPull X (𝟙 ⦋2⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) a

private def axisTriangle_v (X : BisimplicialSet.{u}) (a : BiSimplex X 0 2) :
    (diag X) _⦋2⦌ :=
  biPull X (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (𝟙 ⦋2⦌) a

private theorem axisTriangle_face_h (X : BisimplicialSet.{u}) (a : BiSimplex X 2 0) (i : Fin 3) :
    (diag X).δ i (axisTriangle_h X a) =
      biDiagonalEdge X (.inl (horizontalFace i a)) := by
  change biPull X (SimplexCategory.δ i) (SimplexCategory.δ i)
    (biPull X (𝟙 ⦋2⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) a) =
    biPull X (𝟙 ⦋1⦌) (SimplexCategory.σ 0) (biPull X (SimplexCategory.δ i) (𝟙 ⦋0⦌) a)
  simp only [biPull_comp,Category.comp_id,Category.id_comp]
  congr 1
  exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

private theorem axisTriangle_face_v (X : BisimplicialSet.{u}) (a : BiSimplex X 0 2) (i : Fin 3) :
    (diag X).δ i (axisTriangle_v X a) =
      biDiagonalEdge X (.inr (verticalFace i a)) := by
  change biPull X (SimplexCategory.δ i) (SimplexCategory.δ i)
    (biPull X (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (𝟙 ⦋2⦌) a) =
    biPull X (SimplexCategory.σ 0) (𝟙 ⦋1⦌) (biPull X (𝟙 ⦋0⦌) (SimplexCategory.δ i) a)
  simp only [biPull_comp,Category.comp_id,Category.id_comp]
  congr 1
  exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

theorem axisEndpoints : BisimplicialAxisSpec.axisEndpoints.{u} :=
  fun X a ↦ ⟨axis_face X 1 a, axis_face X 0 a⟩

/-- On the chosen labels, equality of diagonal edges forces equality of the
original unordered endpoints. -/
theorem axisSpanningTree : BisimplicialAxisSpec.axisSpanningTree.{u} := by
  intro X T hT
  let d := simplicialEnds (diag X)
  have hinj : Set.InjOn (biDiagonalEdge X) T := by
    intro a ha b hb hab
    apply hT.1.2.1 ha hb
    have he : d.ends (biDiagonalEdge X a) = d.ends (biDiagonalEdge X b) :=
      congrArg d.ends hab
    simp only [d, EdgeEndpoints.ends, (axisEndpoints X a).1, (axisEndpoints X a).2,
      (axisEndpoints X b).1, (axisEndpoints X b).2] at he
    exact he
  let e := Equiv.Set.imageOfInjOn (biDiagonalEdge X) T hinj
  have he (a : T) : (e a).val = biDiagonalEdge X a.val := rfl
  refine ⟨?_, e, he⟩
  exact spanningTreeCongr (biEndpoints X) d (Equiv.refl _) e
    (fun a ↦ (axisEndpoints X a.val).1) (fun a ↦ (axisEndpoints X a.val).2) hT

/-- A generator selected by the tree or by degeneracy is trivial. -/
theorem simplexGenerator_eq_one {Y : SSet.{u}} {T : Set (Y _⦋1⦌)}
    {a : Y _⦋1⦌} (ha : a ∈ deadEdges Y T) :
    PresentedGroup.of (rels := simplexRelators Y T) a = 1 :=
  PresentedGroup.one_of_mem (Or.inl ⟨a, ha, rfl⟩)

/-- In the presented group the edge from 0 to 2 is the product of the edge
from 1 to 2 with the edge from 0 to 1. -/
theorem simplexGenerator_triangle {Y : SSet.{u}} (T : Set (Y _⦋1⦌)) (a : Y _⦋2⦌) :
    let g : (Y _⦋1⦌) → PresentedGroup (simplexRelators Y T) := PresentedGroup.of
    g (Y.δ 0 a) * g (Y.δ 2 a) = g (Y.δ 1 a) := by
  have hw : simplexTriangleWord Y a ∈ simplexRelators Y T := Or.inr ⟨a, rfl⟩
  simpa only [BisimplicialAxisSpec.simplexTriangleWord, map_mul, PresentedGroup.of] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem hw)

private abbrev diagonalGenerator (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    (diag X) _⦋1⦌ → PresentedGroup (simplexRelators (diag X) (biDiagonalEdge X '' T)) :=
  PresentedGroup.of

theorem diagonalEdgeFactorization : BisimplicialAxisSpec.diagonalEdgeFactorization.{u} := by
  intro X T a
  have eq := simplexGenerator_triangle (biDiagonalEdge X '' T)
    (biPull X (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ 0) a)
  obtain ⟨h₂, h₀, h₁⟩ := square_bottom_right X a
  dsimp only at eq ⊢
  rw [h₀, h₂, h₁] at eq
  exact eq.symm

private theorem diagonalEdgeFactorizationLeft (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : BiSimplex X 1 1) :
    diagonalGenerator X T a =
      diagonalGenerator X T (biDiagonalEdge X (.inl (verticalFace 0 a))) *
        diagonalGenerator X T (biDiagonalEdge X (.inr (horizontalFace 1 a))) := by
  have eq := simplexGenerator_triangle (biDiagonalEdge X '' T)
    (biPull X (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ 1) a)
  obtain ⟨h₂, h₀, h₁⟩ := square_left_top X a
  dsimp only at eq
  rw [h₀, h₂, h₁] at eq
  exact eq.symm

private theorem axisRelatorsInDiagonal (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (w : FreeGroup (BiEdge X)) (hw : w ∈ biRelators X T) :
    FreeGroup.lift (fun a ↦ diagonalGenerator X T (biDiagonalEdge X a)) w = 1 := by
  simp only [BisimplicialAxisSpec.biRelators, Set.mem_union, Set.mem_range, Set.mem_image] at hw
  rcases hw with ((((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · rw [FreeGroup.lift_apply_of]
    exact simplexGenerator_eq_one (Or.inl ⟨a, ha, rfl⟩)
  · rw [FreeGroup.lift_apply_of, axisDegeneracy_h]
    exact simplexGenerator_eq_one (Or.inr ((diag X).σ_mem_degenerate 0 a))
  · rw [FreeGroup.lift_apply_of, axisDegeneracy_v]
    exact simplexGenerator_eq_one (Or.inr ((diag X).σ_mem_degenerate 0 a))
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← axisTriangle_face_h]
    rw [simplexGenerator_triangle, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← axisTriangle_face_v]
    rw [simplexGenerator_triangle, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have h := (diagonalEdgeFactorization X T a).symm.trans (diagonalEdgeFactorizationLeft X T a)
    rw [h, mul_inv_cancel]

/-- Include each axis generator as the corresponding diagonal generator. -/
def bisimplicialPresentationHom (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) :
    PresentedGroup (biRelators X T) →*
      PresentedGroup (simplexRelators (diag X) (biDiagonalEdge X '' T)) :=
  PresentedGroup.toGroup (axisRelatorsInDiagonal X T)

@[simp]
theorem bisimplicialPresentationHom_of (X : BisimplicialSet.{u}) (T : Set (BiEdge X))
    (a : BiEdge X) :
    bisimplicialPresentationHom X T (PresentedGroup.of a) =
      PresentedGroup.of (biDiagonalEdge X a) :=
  PresentedGroup.toGroup.of _

theorem axisPresentation : BisimplicialAxisSpec.axisPresentation.{u} :=
  fun X T ↦ ⟨bisimplicialPresentationHom X T, bisimplicialPresentationHom_of X T⟩

end KTheoryFoundations.Topology
