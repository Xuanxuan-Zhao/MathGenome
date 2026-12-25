import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.ClusterPt
import Mathlib.Algebra.Order.Field.Basic

namespace JointGeometry.GEO13_C01_06

open JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_C01_06
open Specs.JointGeometry.GEO13_RCF (coordinateTopology)
open scoped Topology
open private quantifyBlock realize_quantifyBlock conjoin realize_conjoin
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

universe u v w

section Formulas

variable {A : Type u} [CommRing A] {R : Type v} [Field R] [LinearOrder R] {n m k : ℕ}

private theorem uniformOf {n : ℕ}
    {S : ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R], (A →+* R) → Set (Fin n → R)} (φ : Formula A n)
    (h : ∀ {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R] (ι : A →+* R), locus ι φ = S ι) : Uniform.{u,v} S := by
  refine ⟨GEO13_QE.eliminate φ, GEO13_QE.eliminate_isQF φ, ?_⟩
  intro R _ _ _ _ ι
  change locus ι (GEO13_QE.eliminate φ) = S ι
  rw [← h ι]
  exact Set.ext (GEO13_QE.eliminate_realize φ ι)

private theorem realize_disjoin (L : List (Formula A n)) (ι : A →+* R) (x : Fin n → R) :
    (Formula.neg (conjoin (L.map Formula.neg))).realize ι x ↔
      ∃ p ∈ L, p.realize ι x := by
  classical
  change ¬ (conjoin (L.map Formula.neg)).realize ι x ↔ _
  rw [realize_conjoin]
  simp only [List.forall_mem_map]
  change (¬ ∀ p ∈ L, ¬ p.realize ι x) ↔ _
  simp only [not_forall, not_not, exists_prop]

theorem booleanOperations : BooleanOperations.{u,v} := by
  intro A _ n φ L
  exact ⟨uniformOf (.neg φ) (fun _ => rfl),
    uniformOf (conjoin L) (fun ι => Set.ext (realize_conjoin L ι)),
    uniformOf (.neg (conjoin (L.map Formula.neg))) (fun ι => Set.ext (realize_disjoin L ι))⟩

theorem polynomialPreimages : PolynomialPreimages.{u,v} := by
  intro A _ n m φ p
  choose t ht using fun i => Term.toPolynomial_surjective (p i)
  apply uniformOf (φ.subst t)
  intro R _ _ _ _ ι
  ext x
  change (φ.subst t).realize ι x ↔ φ.realize ι (fun i => MvPolynomial.eval₂ ι x (p i))
  rw [Formula.realize_subst]
  have heval (i : Fin m) := Term.eval_toPolynomial ι x (t i)
  simp only [← ht, heval]

theorem products : Products.{u,v} := by
  intro A _ n m φ ψ
  apply uniformOf ((φ.rename (Fin.castAdd m)).conj (ψ.rename (Fin.natAdd n)))
  intro R _ _ _ _ ι
  ext x
  change (φ.rename _).realize ι x ∧ (ψ.rename _).realize ι x ↔
    φ.realize ι (leftCoords x) ∧ ψ.realize ι (rightCoords x)
  exact and_congr (Formula.realize_rename φ _ ι x) (Formula.realize_rename ψ _ ι x)

/-- Equality of the tuples read at two lists of coordinate positions. -/
private def equalCoords (r s : Fin m → Fin n) : Formula A n :=
  conjoin ((List.finRange m).map fun j =>
    .atom .zero (.add (.var (r j)) (.neg (.var (s j)))))

private theorem realize_equalCoords (r s : Fin m → Fin n) (ι : A →+* R) (x : Fin n → R) :
    (equalCoords r s).realize ι x ↔ x ∘ r = x ∘ s := by
  rw [equalCoords, realize_conjoin]
  simp only [List.forall_mem_map, List.mem_finRange, forall_true_left, Formula.realize,
    Formula.interpret, Sign.holds, Term.eval, ← sub_eq_add_neg, sub_eq_zero,
    funext_iff, Function.comp_apply]

theorem projections : Projections.{u,v} := by
  intro A _ n m φ r
  let eqs : Formula A (m + n) := equalCoords (Fin.natAdd m ∘ r) (Fin.castAdd n)
  apply uniformOf (quantifyBlock n ((φ.rename (Fin.natAdd m)).conj eqs))
  intro R _ _ _ _ ι
  ext x
  change (quantifyBlock n _).realize ι x ↔ ∃ y, φ.realize ι y ∧ y ∘ r = x
  rw [realize_quantifyBlock]
  apply exists_congr
  intro y
  change (φ.rename _).realize ι (Fin.append x y) ∧ eqs.realize ι (Fin.append x y) ↔ _
  dsimp only [eqs]
  rw [Formula.realize_rename φ _ ι _, realize_equalCoords]
  simp [funext_iff, Function.comp_apply, show Fin.append x y ∘ Fin.natAdd m = y by ext; simp]

private theorem append_coords {α : Type*} (x : Fin (n + m) → α) :
    Fin.append (leftCoords x) (rightCoords x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [leftCoords]
  · simp [rightCoords]

/-- Rename the input and output coordinates of a graph independently. -/
private def renamePair (φ : Formula A (n + m)) (r : Fin n → Fin k)
    (s : Fin m → Fin k) : Formula A k :=
  φ.rename (Fin.append r s)

private theorem realize_renamePair (φ : Formula A (n + m)) (r : Fin n → Fin k)
    (s : Fin m → Fin k) (ι : A →+* R) (x : Fin k → R) :
    (renamePair φ r s).realize ι x ↔ φ.realize ι (Fin.append (x ∘ r) (x ∘ s)) := by
  rw [renamePair, Formula.realize_rename φ _ ι x]
  have heq : x ∘ Fin.append r s = Fin.append (x ∘ r) (x ∘ s) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [heq]

theorem relationOperations : RelationOperations.{u,v} := by
  intro A _ n m k g h s t
  let image := quantifyBlock n ((s.rename (Fin.natAdd m)).conj
    (renamePair g (Fin.natAdd m) (Fin.castAdd n)))
  let preimage := quantifyBlock m (g.conj (t.rename (Fin.natAdd n)))
  let comp := quantifyBlock m ((renamePair g (Fin.castAdd m ∘ Fin.castAdd k)
    (Fin.natAdd (n + k))).conj
      (renamePair h (Fin.natAdd (n + k)) (Fin.castAdd m ∘ Fin.natAdd n)))
  refine ⟨uniformOf image ?_, uniformOf preimage ?_, uniformOf comp ?_⟩
  · intro R _ _ _ _ ι
    ext y
    change image.realize ι y ↔ ∃ x, s.realize ι x ∧ g.realize ι (Fin.append x y)
    dsimp only [image]
    rw [realize_quantifyBlock]
    apply exists_congr
    intro x
    change (s.rename _).realize ι _ ∧ (renamePair g _ _).realize ι _ ↔ _
    rw [Formula.realize_rename s _ ι _, realize_renamePair]
    simp only [Function.comp_def, Fin.append_left, Fin.append_right]
  · intro R _ _ _ _ ι
    ext x
    change preimage.realize ι x ↔ ∃ y, t.realize ι y ∧ g.realize ι (Fin.append x y)
    dsimp only [preimage]
    rw [realize_quantifyBlock]
    apply exists_congr
    intro y
    change g.realize ι _ ∧ (t.rename _).realize ι _ ↔ _
    rw [Formula.realize_rename t _ ι _, and_comm]
    simp only [Function.comp_def, Fin.append_right]
  · intro R _ _ _ _ ι
    ext z
    change comp.realize ι z ↔ ∃ y : Fin m → R,
      g.realize ι (Fin.append (leftCoords z) y) ∧ h.realize ι (Fin.append y (rightCoords z))
    dsimp only [comp]
    rw [realize_quantifyBlock]
    apply exists_congr
    intro y
    change (renamePair g _ _).realize ι _ ∧ (renamePair h _ _).realize ι _ ↔ _
    rw [realize_renamePair, realize_renamePair]
    simp only [leftCoords, rightCoords, Function.comp_def, Fin.append_left, Fin.append_right]

end Formulas

theorem uniformSemialgebraic : UniformSemialgebraic.{u,v} := by
  intro A _ n S h R _ _ _ _ ι
  obtain ⟨φ, hφ, hEq⟩ := h
  rw [← (show locus ι φ = S ι from hEq ι)]
  exact ⟨φ, hφ, fun _ => Iff.rfl⟩

theorem uniformRecovery : UniformRecovery.{u,v} := by
  intro A _ n S h R T _ _ _ _ _ _ _ _ e he ι
  obtain ⟨φ, _, hEq⟩ := h
  rw [← (show locus ι φ = S ι from hEq ι),
    ← (show locus (e.comp ι) φ = S (e.comp ι) from hEq (e.comp ι))]
  exact Set.ext (fun x => (GEO13_QE.elementary e he ι φ x).symm)

section Topology

open Filter

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem finite_pos_le {I : Type*} (s : Set I) (hs : s.Finite)
    (r : I → R) (hr : ∀ i ∈ s, 0 < r i) : ∃ ε : R, 0 < ε ∧ ∀ i ∈ s, ε ≤ r i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨ε, hε, hεs⟩ := ih (fun j hj => hr j (Set.mem_insert_of_mem i hj))
    have hi := hr i (Set.mem_insert i s)
    refine ⟨min ε (r i), lt_min hε hi, ?_⟩
    intro j hj
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hεs j hj)

theorem boxBasis : BoxBasis.{v} := by
  intro R _ _ _ n x
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  let b (a ε : R) := Set.Ioo (a - ε) (a + ε)
  have h₁ (a : R) : (𝓝 a).HasBasis (fun ε : R => 0 < ε) (b a) := by
    refine (nhds_basis_Ioo a).to_hasBasis ?_ ?_
    · rintro ⟨l, u⟩ ⟨hl, hu⟩
      refine ⟨min (a - l) (u - a), lt_min (sub_pos.mpr hl) (sub_pos.mpr hu), ?_⟩
      intro y hy
      change a - min (a - l) (u - a) < y ∧ y < a + min (a - l) (u - a) at hy
      have hleft := min_le_left (a - l) (u - a)
      have hright := min_le_right (a - l) (u - a)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro ε hε
      exact ⟨(a - ε, a + ε), ⟨by linarith, by linarith⟩, Set.Subset.rfl⟩
  have hbox (ε : R) (y : Fin n → R) :
      y ∈ box x ε ↔ ∀ i, y i ∈ b (x i) ε := by
    change (∀ i, -ε < y i - x i ∧ y i - x i < ε) ↔ _
    apply forall_congr'
    intro i
    change (-ε < y i - x i ∧ y i - x i < ε) ↔ (x i - ε < y i ∧ y i < x i + ε)
    constructor
    · exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  change (𝓝 x).HasBasis (fun ε : R => 0 < ε) (box x)
  rw [nhds_pi]
  refine (Filter.hasBasis_pi (fun i => h₁ (x i))).to_hasBasis ?_ ?_
  · rintro ⟨s, r⟩ ⟨hs, hr⟩
    obtain ⟨ε, hε, hεr⟩ := finite_pos_le s hs r hr
    refine ⟨ε, hε, ?_⟩
    intro y hy i hi
    obtain ⟨hlo, hhi⟩ := (hbox ε y).mp hy i
    have hle := hεr i hi
    exact ⟨by change x i - r i < y i; change x i - ε < y i at hlo; linarith,
      by change y i < x i + r i; change y i < x i + ε at hhi; linarith⟩
  · intro ε hε
    refine ⟨(Set.univ, fun _ => ε), ⟨Set.finite_univ, fun _ _ => hε⟩, ?_⟩
    intro y hy
    exact (hbox ε y).mpr fun i => hy i (Set.mem_univ i)

private def boxFormula {A : Type u} (n : ℕ) : Formula A ((n + 1) + n) :=
  let ε : Term A ((n + 1) + n) := .var (Fin.castAdd n (Fin.last n))
  let difference (i : Fin n) : Term A ((n + 1) + n) :=
    .add (.var (Fin.natAdd (n + 1) i))
      (.neg (.var (Fin.castAdd n (Fin.castSucc i))))
  conjoin ((List.finRange n).map fun i =>
    (Formula.atom .positive (.add ε (difference i))).conj
      (Formula.atom .positive (.add ε (.neg (difference i)))))

private def closureFormula {A : Type u} {n : ℕ} (φ : Formula A n) : Formula A n :=
  .all ((Formula.atom .positive (.var (Fin.last n))).neg.disj
    (quantifyBlock n ((φ.rename (Fin.natAdd (n + 1))).conj (boxFormula n))))

private theorem realize_closureFormula {A : Type u} [CommRing A] {n : ℕ}
    (φ : Formula A n) (ι : A →+* R) :
    locus ι (closureFormula φ) = @closure _ (coordinateTopology R n) (locus ι φ) := by
  classical
  let := coordinateTopology R n
  ext x
  rw [mem_closure_iff_nhds_basis (boxBasis x)]
  change (∀ ε : R, ¬ 0 < Fin.snoc (α := fun _ => R) x ε (Fin.last n) ∨
    (quantifyBlock n ((φ.rename (Fin.natAdd (n + 1))).conj (boxFormula n))).realize ι
      (Fin.snoc x ε)) ↔ _
  simp only [Fin.snoc_last, ← imp_iff_not_or, realize_quantifyBlock]
  refine forall_congr' (fun ε => imp_congr_right (fun _ => ?_))
  apply exists_congr
  intro y
  change (φ.rename _).realize ι (Fin.append (Fin.snoc x ε) y) ∧
    (boxFormula n).realize ι (Fin.append (Fin.snoc x ε) y) ↔ _
  rw [Formula.realize_rename φ _ ι _, boxFormula, realize_conjoin]
  simp only [List.forall_mem_map, List.mem_finRange, forall_true_left, Formula.realize,
    Formula.interpret, Sign.holds, Term.eval, Fin.append_left, Fin.append_right,
    Fin.snoc_last, Fin.snoc_castSucc, Function.comp_def, box, Set.mem_ofPred_eq]
  change φ.realize ι y ∧ _ ↔ φ.realize ι y ∧ _
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩

theorem topologicalOperations : TopologicalOperations.{u,v} := by
  intro A _ n φ
  refine ⟨uniformOf (closureFormula φ) (fun ι => realize_closureFormula φ ι),
    uniformOf (.neg (closureFormula (.neg φ))) ?_,
    uniformOf ((closureFormula φ).conj (closureFormula (.neg φ))) ?_⟩
  · intro R _ _ _ _ ι
    let := coordinateTopology R n
    change (locus ι (closureFormula (.neg φ)))ᶜ = interior (locus ι φ)
    rw [realize_closureFormula, interior_eq_compl_closure_compl]
    rfl
  · intro R _ _ _ _ ι
    let := coordinateTopology R n
    change locus ι (closureFormula φ) ∩ locus ι (closureFormula (.neg φ)) =
      frontier (locus ι φ)
    rw [realize_closureFormula, realize_closureFormula, frontier_eq_closure_inter_closure]
    rfl

end Topology

section Sets

variable {A : Type u} [CommRing A] {R : Type v} [Field R] [LinearOrder R]
  {n m k : ℕ} (ι : A →+* R)

private theorem semialgebraic_locus {S : Set (Fin n → R)} (h : IsSemialgebraicOver ι S) :
    ∃ φ : Formula A n, locus ι φ = S := by
  obtain ⟨φ, _, hφ⟩ := h
  exact ⟨φ, Set.ext (fun x => (hφ x).symm)⟩

variable [IsStrictOrderedRing R] [IsRealClosed R]

theorem semialgebraic_compl {S : Set (Fin n → R)} (h : IsSemialgebraicOver ι S) :
    IsSemialgebraicOver ι Sᶜ := by
  obtain ⟨φ, rfl⟩ := semialgebraic_locus ι h
  exact uniformSemialgebraic (booleanOperations φ []).1 ι

theorem semialgebraic_finiteBoolean (S : Fin k → Set (Fin n → R))
    (h : ∀ i, IsSemialgebraicOver ι (S i)) :
    IsSemialgebraicOver ι (⋂ i, S i) ∧ IsSemialgebraicOver ι (⋃ i, S i) := by
  choose φ hφ using fun i => semialgebraic_locus ι (h i)
  have hB := (booleanOperations Formula.verum ((List.finRange k).map φ)).2
  have hi := uniformSemialgebraic hB.1 ι
  have hu := uniformSemialgebraic hB.2 ι
  change IsSemialgebraicOver ι {x | ∀ p ∈ (List.finRange k).map φ, x ∈ locus ι p} at hi
  change IsSemialgebraicOver ι {x | ∃ p ∈ (List.finRange k).map φ, x ∈ locus ι p} at hu
  have heq : {x | ∃ p ∈ (List.finRange k).map φ, x ∈ locus ι p} = ⋃ i, S i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hx⟩
      exact ⟨i, hφ i ▸ hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨φ i, ⟨i, rfl⟩, (hφ i).symm ▸ hx⟩
  rw [heq] at hu
  simp only [List.forall_mem_map, List.mem_finRange, forall_true_left, hφ,
    ← Set.iInter_ofPred, Set.ofPred_mem_eq] at hi
  exact ⟨hi, hu⟩

theorem semialgebraic_polynomial_preimage {S : Set (Fin m → R)}
    (h : IsSemialgebraicOver ι S) (p : Fin m → MvPolynomial (Fin n) A) :
    IsSemialgebraicOver ι ((fun x i => MvPolynomial.eval₂ ι x (p i)) ⁻¹' S) := by
  obtain ⟨φ, rfl⟩ := semialgebraic_locus ι h
  exact uniformSemialgebraic (polynomialPreimages φ p) ι

theorem semialgebraic_product {S : Set (Fin n → R)} {T : Set (Fin m → R)}
    (hs : IsSemialgebraicOver ι S) (ht : IsSemialgebraicOver ι T) :
    IsSemialgebraicOver ι (coordinateProduct S T) := by
  obtain ⟨φ, rfl⟩ := semialgebraic_locus ι hs
  obtain ⟨ψ, rfl⟩ := semialgebraic_locus ι ht
  exact uniformSemialgebraic (products φ ψ) ι

theorem semialgebraic_projection {S : Set (Fin n → R)}
    (h : IsSemialgebraicOver ι S) (r : Fin m ↪ Fin n) :
    IsSemialgebraicOver ι ((fun x => x ∘ r) '' S) := by
  obtain ⟨φ, rfl⟩ := semialgebraic_locus ι h
  exact uniformSemialgebraic (projections φ r) ι

theorem semialgebraic_topological_operations {S : Set (Fin n → R)}
    (h : IsSemialgebraicOver ι S) :
    letI := coordinateTopology R n
    IsSemialgebraicOver ι (closure S) ∧ IsSemialgebraicOver ι (interior S) ∧
      IsSemialgebraicOver ι (frontier S) := by
  obtain ⟨φ, rfl⟩ := semialgebraic_locus ι h
  obtain ⟨hc, hi, hf⟩ := topologicalOperations φ
  exact ⟨uniformSemialgebraic hc ι, uniformSemialgebraic hi ι, uniformSemialgebraic hf ι⟩

end Sets

section Maps

variable {R : Type v} {n m k : ℕ} {D : Set (Fin n → R)} {E : Set (Fin m → R)}

private theorem graphOn_pair (f : D → Fin m → R) (x : Fin n → R) (y : Fin m → R) :
    Fin.append x y ∈ graphOn f ↔ ∃ hx : x ∈ D, f ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨z, hz⟩
    have hx : (z : Fin n → R) = x := by
      funext i
      simpa using congrFun hz (Fin.castAdd m i)
    have hy : f z = y := by
      funext i
      simpa using congrFun hz (Fin.natAdd n i)
    subst x
    exact ⟨z.property, hy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem graphOn_image (f : D → Fin m → R) (S : Set (Fin n → R)) :
    relationImage (graphOn f) S = f '' ((Subtype.val : D → Fin n → R) ⁻¹' S) := by
  ext y
  change (∃ x ∈ S, Fin.append x y ∈ graphOn f) ↔ _
  simp only [graphOn_pair]
  exact ⟨fun ⟨x, hS, hD, hf⟩ => ⟨⟨x, hD⟩, hS, hf⟩,
    fun ⟨x, hS, hf⟩ => ⟨x, hS, x.property, hf⟩⟩

private theorem graphOn_preimage (f : D → Fin m → R) (T : Set (Fin m → R)) :
    relationPreimage (graphOn f) T = (Subtype.val : D → Fin n → R) '' (f ⁻¹' T) := by
  ext x
  change (∃ y ∈ T, Fin.append x y ∈ graphOn f) ↔ _
  simp only [graphOn_pair]
  constructor
  · rintro ⟨y, hy, hx, rfl⟩
    exact ⟨⟨x, hx⟩, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨f z, hz, z.property, rfl⟩

private theorem graphOn_comp (f : D → Fin m → R) (g : E → Fin k → R)
    (h : ∀ x, f x ∈ E) :
    relationComp (graphOn f) (graphOn g) = graphOn (fun x : D => g ⟨f x, h x⟩) := by
  ext z
  rw [← append_coords (n := n) (m := k) z]
  change (∃ y, Fin.append (leftCoords (Fin.append _ _)) y ∈ graphOn f ∧
    Fin.append y (rightCoords (Fin.append _ _)) ∈ graphOn g) ↔ _
  simp only [leftCoords, rightCoords, Function.comp_def, Fin.append_left, Fin.append_right,
    graphOn_pair]
  constructor
  · rintro ⟨y, ⟨hx, rfl⟩, ⟨_, hy⟩⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hz⟩
    exact ⟨f ⟨_, hx⟩, ⟨hx, rfl⟩, ⟨h _, hz⟩⟩

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

theorem mapImage : MapImage.{v} := by
  intro R _ _ _ _ n m D f S hf hS
  obtain ⟨g, hg⟩ := semialgebraic_locus (RingHom.id _) hf
  obtain ⟨s, hs⟩ := semialgebraic_locus (RingHom.id _) hS
  have h := uniformSemialgebraic ((relationOperations g
    (Formula.verum : Formula R (m + 0)) s .verum).1) (RingHom.id R)
  change IsSemialgebraic (relationImage (locus (RingHom.id R) g) (locus (RingHom.id R) s)) at h
  rwa [hg, hs, graphOn_image] at h

theorem mapPreimage : MapPreimage.{v} := by
  intro R _ _ _ _ n m D f T hf hT
  obtain ⟨g, hg⟩ := semialgebraic_locus (RingHom.id _) hf
  obtain ⟨t, ht⟩ := semialgebraic_locus (RingHom.id _) hT
  have h := uniformSemialgebraic ((relationOperations g
    (Formula.verum : Formula R (m + 0)) .verum t).2.1) (RingHom.id R)
  change IsSemialgebraic (relationPreimage (locus (RingHom.id R) g) (locus (RingHom.id R) t)) at h
  rwa [hg, ht, graphOn_preimage] at h

theorem mapComposition : MapComposition.{v} := by
  intro R _ _ _ _ n m k D E f g h hf hg
  obtain ⟨φ, hφ⟩ := semialgebraic_locus (RingHom.id _) hf
  obtain ⟨ψ, hψ⟩ := semialgebraic_locus (RingHom.id _) hg
  have hc := uniformSemialgebraic ((relationOperations φ ψ .verum .verum).2.2) (RingHom.id R)
  change IsSemialgebraic (relationComp (locus (RingHom.id R) φ) (locus (RingHom.id R) ψ)) at hc
  rwa [hφ, hψ, graphOn_comp f g h] at hc

variable {T : Type w} [Field T] [LinearOrder T] [IsStrictOrderedRing T] [IsRealClosed T]

private def forallBlock {A : Type u} {a : ℕ} (φ : Formula A a) : Formula A 0 :=
  .neg (quantifyBlock a ((φ.rename (Fin.cast (Nat.zero_add a).symm)).neg))

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem realize_forallBlock {A : Type u} [CommRing A] {a : ℕ} (φ : Formula A a)
    (ι : A →+* R) : (forallBlock φ).realize ι Fin.elim0 ↔ ∀ x, φ.realize ι x := by
  classical
  change ¬ (quantifyBlock a _).realize ι Fin.elim0 ↔ _
  rw [realize_quantifyBlock]
  simp only [not_exists]
  apply forall_congr'
  intro x
  change ¬ ¬ (φ.rename _).realize ι (Fin.append Fin.elim0 x) ↔ _
  rw [not_not, Formula.realize_rename φ _ ι _]
  have hx : Fin.append Fin.elim0 x ∘ Fin.cast (Nat.zero_add a).symm = x := by
    funext i
    rw [Fin.elim0_append]
    rfl
  rw [hx]

private theorem transferForall (e : R →+* T) (he : StrictMono e) {a : ℕ} (φ : Formula R a) :
    (∀ x, φ.realize (RingHom.id R) x) ↔ ∀ x, φ.realize e x := by
  have ht := GEO13_QE.elementary e he (RingHom.id R) (forallBlock φ) Fin.elim0
  have h0 : e ∘ (Fin.elim0 : Fin 0 → R) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, RingHom.comp_id] at ht
  exact (realize_forallBlock φ _).symm.trans (ht.trans (realize_forallBlock φ _))

private def graphDomainFormula {A : Type u} (δ : Formula A n) (γ : Formula A (n + m)) :
    Formula A n :=
  let d := quantifyBlock m γ
  ((Formula.neg δ).disj d).conj ((Formula.neg d).disj δ)

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem realize_graphDomainFormula {A : Type u} [CommRing A]
    (δ : Formula A n) (γ : Formula A (n + m)) (ι : A →+* R) (x : Fin n → R) :
    (graphDomainFormula δ γ).realize ι x ↔
      (δ.realize ι x ↔ ∃ y, γ.realize ι (Fin.append x y)) := by
  classical
  change (¬ δ.realize ι x ∨ (quantifyBlock m γ).realize ι x) ∧
    (¬ (quantifyBlock m γ).realize ι x ∨ δ.realize ι x) ↔ _
  rw [realize_quantifyBlock]
  tauto

private theorem graphExists (e : R →+* T) (he : StrictMono e)
    (δ : Formula R n) (γ : Formula R (n + m)) (f : locus (RingHom.id R) δ → Fin m → R)
    (hf : locus (RingHom.id R) γ = graphOn f) :
    ∀ x, δ.realize e x ↔ ∃ y, γ.realize e (Fin.append x y) := by
  have hbase (x : Fin n → R) : (graphDomainFormula δ γ).realize (RingHom.id R) x := by
    apply (realize_graphDomainFormula δ γ _ x).mpr
    change x ∈ locus (RingHom.id R) δ ↔ ∃ y, Fin.append x y ∈ locus (RingHom.id R) γ
    rw [hf]
    simp only [graphOn_pair]
    exact ⟨fun hx => ⟨f ⟨x, hx⟩, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  intro x
  exact (realize_graphDomainFormula δ γ e x).mp
    ((transferForall e he _).mp hbase x)

private def graphUniqueFormula {A : Type u} (γ : Formula A (n + m)) :
    Formula A ((n + m) + m) :=
  let left := Fin.castAdd m ∘ Fin.castAdd m
  let middle := Fin.castAdd m ∘ Fin.natAdd n
  let right := Fin.natAdd (n + m)
  (Formula.neg ((renamePair γ left middle).conj (renamePair γ left right))).disj
    (equalCoords middle right)

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem realize_graphUniqueFormula {A : Type u} [CommRing A]
    (γ : Formula A (n + m)) (ι : A →+* R) (x : Fin n → R) (y z : Fin m → R) :
    (graphUniqueFormula γ).realize ι (Fin.append (Fin.append x y) z) ↔
      γ.realize ι (Fin.append x y) → γ.realize ι (Fin.append x z) → y = z := by
  classical
  change (¬ ((renamePair γ _ _).realize ι _ ∧ (renamePair γ _ _).realize ι _) ∨
    (equalCoords _ _).realize ι _) ↔ _
  rw [realize_renamePair, realize_renamePair, realize_equalCoords]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]
  tauto

private theorem graphUnique (e : R →+* T) (he : StrictMono e)
    (δ : Formula R n) (γ : Formula R (n + m)) (f : locus (RingHom.id R) δ → Fin m → R)
    (hf : locus (RingHom.id R) γ = graphOn f) :
    ∀ x y z, γ.realize e (Fin.append x y) → γ.realize e (Fin.append x z) → y = z := by
  have hbase (w : Fin ((n + m) + m) → R) :
      (graphUniqueFormula γ).realize (RingHom.id R) w := by
    rw [← append_coords (n := n + m) (m := m) w,
      ← append_coords (n := n) (m := m) (leftCoords w), realize_graphUniqueFormula]
    intro hy hz
    change Fin.append _ _ ∈ locus (RingHom.id R) γ at hy hz
    rw [hf, graphOn_pair] at hy hz
    obtain ⟨hy, ey⟩ := hy
    obtain ⟨hz, ez⟩ := hz
    exact ey.symm.trans ez
  intro x y z
  exact (realize_graphUniqueFormula γ e x y z).mp ((transferForall e he _).mp hbase _)

theorem mapExtension : MapExtension.{v,w} := by
  classical
  intro R T _ _ _ _ _ _ _ _ n m e he δ γ f hf
  have hex := graphExists e he δ γ f hf
  have hu := graphUnique e he δ γ f hf
  choose g hg using fun x : locus e δ => (hex x.val).mp x.property
  refine ⟨g, ?_, ?_⟩
  · ext w
    rw [← append_coords (n := n) (m := m) w, graphOn_pair]
    change γ.realize e _ ↔ _
    constructor
    · intro hw
      have hx := (hex _).mpr ⟨_, hw⟩
      exact ⟨hx, hu _ _ _ (hg ⟨_, hx⟩) hw⟩
    · rintro ⟨hx, h⟩
      rw [← h]
      exact hg ⟨_, hx⟩
  · intro x hx
    have hxg : γ.realize (RingHom.id R) (Fin.append x.val (f x)) := by
      change Fin.append x.val (f x) ∈ locus (RingHom.id R) γ
      rw [hf]
      exact ⟨x, rfl⟩
    have hxg' := (GEO13_QE.elementary e he (RingHom.id R) γ _).mp hxg
    rw [RingHom.comp_id] at hxg'
    apply hu _ _ _ (hg ⟨_, hx⟩)
    convert hxg' using 2
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

end Maps

end JointGeometry.GEO13_C01_06
