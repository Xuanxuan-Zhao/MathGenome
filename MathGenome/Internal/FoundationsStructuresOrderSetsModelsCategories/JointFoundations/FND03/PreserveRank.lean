import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PreserveRank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Degree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C03_01

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {A B : Set M} {n : ℕ} {α : Ordinal.{w}}

omit [Nonempty M] in
private theorem fullDef (φ : L[[A]].Formula (Fin n)) :
    (univ : Set M).Definable L {x : Fin n → M | φ.Realize x} :=
  Definable.mono (A := A) ⟨φ, rfl⟩ (subset_univ _)

private theorem liftBasic (h : A ⊆ B) (φ : L[[A]].Formula (Fin n)) :
    ∃ ψ : L[[B]].Formula (Fin n),
      typeBasic (namedTheory L B) ψ =
        restrictParameters h ⁻¹' typeBasic (namedTheory L A) φ ∧
      {x : Fin n → M | ψ.Realize x} = {x : Fin n → M | φ.Realize x} := by
  let g := (L.lhomWithConstantsMap (inclusion h)).addConstants (Fin n)
  obtain ⟨ψ, eq⟩ := Formula.equivSentence.surjective (g.onSentence (Formula.equivSentence φ))
  refine ⟨ψ, ?_, ?_⟩
  · ext q
    change Formula.equivSentence ψ ∈ q.toTheory ↔ g.onSentence (Formula.equivSentence φ) ∈ q.toTheory
    rw [eq]
  · ext x
    let := constantsOn.structure x
    change ψ.Realize x ↔ φ.Realize x
    refine (Formula.realize_equivSentence M ψ).symm.trans ?_
    rw [eq, g.realize_onSentence M]
    exact Formula.realize_equivSentence M φ

private theorem lowSup {φ ψ : L[[B]].Formula (Fin n)}
    (a : ¬ formulaMorleyRankGE L φ α) (b : ¬ formulaMorleyRankGE L ψ α) :
    ¬ formulaMorleyRankGE L (φ ⊔ ψ) α := by
  intro r
  unfold formulaMorleyRankGE at r
  have eq : {x : Fin n → M | (φ ⊔ ψ).Realize x} =
      {x | φ.Realize x} ∪ {x | ψ.Realize x} := by ext; simp
  rw [eq] at r
  exact ((morleyRankGE_union (fullDef φ) (fullDef ψ)).mp r).elim a b

private theorem extendGE (h : A ⊆ B) (p : TypesOver L A n) (hp : typeMorleyRankGE L p α) :
    ∃ q : TypesOver L B n, restrictParameters h q = p ∧ typeMorleyRankGE L q α := by
  classical
  let a := typeBasic (namedTheory L A) (n := n)
  let b := typeBasic (namedTheory L B) (n := n)
  let I := {φ // p ∈ a φ} × {ψ : L[[B]].Formula (Fin n) // ¬ formulaMorleyRankGE L ψ α}
  have ht : p ∈ a ⊤ := by
    unfold a
    rw [(typeBasic_boolean (namedTheory L A) (n := n) ⊤ ⊤).2.2.2.1]
    trivial
  have hb : ¬ formulaMorleyRankGE L (A := B) (n := n) ⊥ α := by
    intro r
    obtain ⟨x, hx⟩ := (morleyRankGE_zero L _).mp (morleyRankGE_anti bot_le r)
    exact Formula.realize_bot.mp hx
  have : Nonempty I := ⟨⟨⟨⊤, ht⟩, ⟨⊥, hb⟩⟩⟩
  let t := fun i : I => (restrictParameters h ⁻¹' a i.1.val) \ b i.2.val
  have closed (i : I) : IsClosed (t i) := by
    obtain ⟨ψ, e, _⟩ := liftBasic h i.1.val
    unfold t a b
    rw [← e]
    exact (typeBasic_clopen _ ψ).isClosed.inter (typeBasic_clopen _ _).isOpen.isClosed_compl
  have directed : Directed (· ⊇ ·) t := by
    rintro ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ ⟨⟨χ, hχ⟩, ⟨ξ, hξ⟩⟩
    have ea : a (φ ⊓ χ) = a φ ∩ a χ := (typeBasic_boolean _ φ χ).1
    have eb : b (ψ ⊔ ξ) = b ψ ∪ b ξ := (typeBasic_boolean _ ψ ξ).2.2.1
    refine ⟨⟨⟨φ ⊓ χ, ea.symm ▸ (show p ∈ a φ ∩ a χ from ⟨hφ,hχ⟩)⟩,
      ⟨ψ ⊔ ξ, lowSup hψ hξ⟩⟩, ?_, ?_⟩ <;>
      simp only [t, ea, eb, preimage_inter] <;> exact fun _ hx => by grind
  have ne (i : I) : (t i).Nonempty := by
    obtain ⟨ψ, e, eq⟩ := liftBasic h i.1.val
    unfold t a b
    rw [← e]
    by_contra hn
    apply i.2.property
    apply morleyRankGE_mono _ (hp _ i.1.property)
    intro x hx
    by_contra hx'
    apply hn
    refine ⟨(namedTheory L B).typeOf x, (typeOf_mem_typeBasic _ _ _).mpr ?_,
      fun m => hx' ((typeOf_mem_typeBasic _ _ _).mp m)⟩
    exact (show x ∈ {x : Fin n → M | ψ.Realize x} from eq.symm ▸ hx)
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t directed ne (fun i => (closed i).isCompact) closed
  have all := mem_iInter.mp hq
  refine ⟨q, ?_, ?_⟩
  · by_contra e
    obtain ⟨φ, m, m', dis⟩ := typeBasic_separates p _ (Ne.symm e)
    exact disjoint_left.mp dis (all ⟨⟨φ,m⟩,⟨⊥,hb⟩⟩).1 m'
  · intro ψ m
    by_contra low
    exact (all ⟨⟨⊤,ht⟩,⟨ψ,low⟩⟩).2 m

private theorem boundFamily {d k : ℕ} (θ : L[[B]].Formula (Fin n))
    (hd : HasMorleyDegree L {x : Fin n → M | θ.Realize x} α d)
    (f : Fin k → TypesOver L B n) (inj : Function.Injective f)
    (hf : ∀ i, f i ∈ typeBasic (namedTheory L B) θ ∧ typeMorleyRankGE L (f i) α) :
    k ≤ d := by
  obtain ⟨U, hu, dis⟩ := (finite_range f).t2_separation
  let b := typeBasic (namedTheory L B) (n := n)
  have sep (i : Fin k) : ∃ ψ, f i ∈ b ψ ∧ b ψ ⊆ U (f i) ∩ b θ := by
    obtain ⟨_, ⟨ψ, rfl⟩, m, sub⟩ := (typeBasic_basis (namedTheory L B) n).exists_subset_of_mem_open
      (show f i ∈ U (f i) ∩ b θ from ⟨(hu _).1, (hf i).1⟩)
      ((hu _).2.inter (typeBasic_clopen _ _).isOpen)
    exact ⟨ψ, m, sub⟩
  choose ψ mem sub using sep
  let D := fun i => {x : Fin n → M | (ψ i).Realize x}
  have basic (i) {x} (hx : x ∈ D i) :
      (namedTheory L B).typeOf x ∈ U (f i) ∩ b θ :=
    sub i ((typeOf_mem_typeBasic _ _ _).mpr hx)
  refine hd.2.2 k ⟨D, ?_, ?_⟩
  · intro i
    have incl : D i ⊆ {x | θ.Realize x} :=
      fun x hx => (typeOf_mem_typeBasic _ x θ).mp (basic i hx).2
    exact ⟨incl, fullDef _, (hf i).2 _ (mem i), fun r => hd.1.2 (morleyRankGE_mono incl r)⟩
  · intro i j hij
    have dij : Disjoint (U (f i)) (U (f j)) :=
      dis (mem_range_self i) (mem_range_self j) (inj.ne hij)
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp dij (basic i hi).1 (basic j hj).1

/-- The least degree at the rank of p bounds the number of extensions
of that rank over every larger parameter set in the ambient structure. -/
theorem preserveRank (p : TypesOver L A n) {α : Ordinal.{w}} (hp : HasTypeMorleyRank L p α) :
    ∃ d : ℕ, IsLeast {k : ℕ | ∃ φ : L[[A]].Formula (Fin n),
      Formula.equivSentence φ ∈ p.toTheory ∧
      HasMorleyDegree L {x : Fin n → M | φ.Realize x} α k} d ∧
    ∀ (B : Set M) (h : A ⊆ B),
      let E := {q : TypesOver L B n | restrictParameters h q = p ∧
        HasTypeMorleyRank L q α}
      E.Nonempty ∧ E.Finite ∧ E.ncard ≤ d := by
  classical
  have degrees : ∃ k : ℕ, ∃ φ : L[[A]].Formula (Fin n),
      Formula.equivSentence φ ∈ p.toTheory ∧
      HasMorleyDegree L {x : Fin n → M | φ.Realize x} α k := by
    obtain ⟨φ, m, r⟩ := ((hasTypeMorleyRank_iff_min L p α).mp hp).2
    obtain ⟨_, _, _, _, _, _, _, hd⟩ := morleyDegreeQuotient (fullDef φ) r
    exact ⟨_, φ, m, hd⟩
  let d := Nat.find degrees
  refine ⟨d, Nat.isLeast_find degrees, ?_⟩
  intro B h E
  obtain ⟨φ, m, hd⟩ := Nat.find_spec degrees
  obtain ⟨θ, eq, same⟩ := liftBasic h φ
  have deg : HasMorleyDegree L {x : Fin n → M | θ.Realize x} α d := same.symm ▸ hd
  have contains {q : TypesOver L B n} (e : restrictParameters h q = p) :
      q ∈ typeBasic (namedTheory L B) θ := by
    rw [eq, mem_preimage, e]
    exact m
  constructor
  · obtain ⟨q, e, lo⟩ := extendGE h p hp.1
    exact ⟨q, e, lo, fun hi => deg.1.2 (hi θ (contains e))⟩
  · have bound {k : ℕ} (f : Fin k → E) (inj : Function.Injective f) : k ≤ d :=
      boundFamily θ deg (fun i => (f i).val) (Subtype.val_injective.comp inj)
        (fun i => ⟨contains (f i).property.1, (f i).property.2.1⟩)
    have fin : E.Finite := by
      by_contra inf
      let g := Set.Infinite.natEmbedding E inf
      exact Nat.not_succ_le_self d (bound (fun i : Fin (d+1) => g i.val)
        (g.injective.comp Fin.val_injective))
    let := fin.fintype
    refine ⟨fin, ?_⟩
    rw [← Set.fintypeCard_eq_ncard]
    exact bound _ (Fintype.equivFin E).symm.injective

end JointFoundations.FND03
