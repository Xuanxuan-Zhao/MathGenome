import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DivRank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork
import Mathlib.Data.Fintype.Pigeonhole
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w t
namespace JointFoundations.FND03
open private mapSum from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Nonfork
open private finiteRealizations instF realizeInst from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {n d k h r : ℕ} {m : Fin d → ℕ}
  {Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))}
  {P : Set (Fin n → M)}

theorem divRank_disjunction (Q : Fin r → Set (Fin n → M))
    (cover : ∀ a ∈ P, ∃ i, a ∈ Q i) (rank : divRankGE Δ k P h) :
    ∃ i, divRankGE Δ k (P ∩ Q i) h := by
  induction h generalizing P with
  | zero =>
    rw [divRankGE] at rank
    obtain ⟨a,ha⟩ := rank
    obtain ⟨i,hi⟩ := cover a ha
    exact ⟨i,by rw [divRankGE]; exact ⟨a,ha,hi⟩⟩
  | succ h ih =>
    rw [divRankGE] at rank
    obtain ⟨i,s,b,f⟩ := rank
    choose c hc using fun j => ih (fun a ha => cover a ha.1) (f j)
    obtain ⟨l,inf⟩ := Finite.exists_infinite_fiber c
    let e := Infinite.natEmbedding (c ⁻¹' {l})
    let g := Subtype.val ∘ e
    refine ⟨l,?_⟩
    rw [divRankGE]
    refine ⟨i,s ∘ g,fun j hj => b (g ∘ j)
      ((Subtype.val_injective.comp e.injective).comp hj),fun j => ?_⟩
    have a := hc (g j)
    rw [show c (g j) = l from (e j).property] at a
    convert a using 1
    ext x
    exact and_right_comm

variable [Nonempty M] {κ : Cardinal.{w}} {T : L.Theory} {A : Set M}

omit [Nonempty M] in
private lemma rank_map (e : M ≃[L] M) {Q : Set (Fin n → M)}
    (hp : ∀ a ∈ P, e ∘ a ∈ Q) (rank : divRankGE Δ k P h) :
    divRankGE Δ k Q h := by
  induction h generalizing P Q with
  | zero =>
    rw [divRankGE] at rank ⊢
    obtain ⟨a,ha⟩ := rank
    exact ⟨_,hp a ha⟩
  | succ h ih =>
    rw [divRankGE] at rank ⊢
    obtain ⟨i,s,b,f⟩ := rank
    refine ⟨i,fun j => e ∘ s j,?_,fun j => ih ?_ (f j)⟩
    · rintro j hj ⟨a,ha⟩
      apply b j hj
      refine ⟨e.symm ∘ a,fun l => (mapSum e _ _ _).mp ?_⟩
      simpa [Function.comp_def] using ha l
    · exact fun a ha => ⟨hp a ha.1,(mapSum e _ _ _).mpr ha.2⟩

private lemma dividing_witness (amb : IsAmbient T M κ) (b : Fin r → M)
    (hb : ∀ i, b i ∈ A) {p : ℕ} {ψ : L.Formula (Fin n ⊕ Fin p)}
    {c : Fin p → M} (div : DividesOver L κ A ψ c) :
    ∃ k : ℕ, ∃ s : ℕ → Fin p → M, DR.Bad ψ k s ∧
      ∀ j, ∃ e : M ≃[L] M, e ∘ b = b ∧ e ∘ c = s j := by
  obtain ⟨I,o,inf,_,s,i,_,rfl,hs,k,_,bad⟩ := div
  let f := Infinite.natEmbedding I
  refine ⟨k,s ∘ f,fun j hj => bad (f ∘ j) (f.injective.comp hj),fun j => ?_⟩
  have mono (a : I) : StrictMono (fun _ : Fin 1 => a) := by
    intro x y h
    omega
  have he := hs 1 _ _ (mono i) (mono (f j))
  have eq : (namedTheory L A).typeOf (s i) = (namedTheory L A).typeOf (s (f j)) := by
    apply SetLike.ext
    intro σ
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    let χ := φ.relabel (fun l => ((0 : Fin 1),l))
    have test (a : I) : Formula.equivSentence χ ∈
        (namedTheory L A).typeOf (subtuple s (fun _ : Fin 1 => a)) ↔
        Formula.equivSentence φ ∈ (namedTheory L A).typeOf (s a) := by
      rw [Theory.CompleteType.formula_mem_typeOf,Theory.CompleteType.formula_mem_typeOf]
      exact Formula.realize_relabel
    rw [← test,← test,he]
  have sub : range b ⊆ A := range_subset_iff.mpr hb
  have eq' := congrArg (restrictParameters sub) eq
  rw [restrict_typeOf,restrict_typeOf] at eq'
  have hom : IsStronglyHomogeneous L M κ :=
    fun X g hg hx => amb.2.2.2.2 X (by simpa using hx) g hg
  obtain ⟨e,fix,mov⟩ := transportTuple amb.2.2.1.le hom (range b)
    ((DR.countSmall amb.2.2.1).rng b) (s i) (s (f j)) eq'
  exact ⟨e,funext fun l => fix ⟨_,mem_range_self l⟩,funext mov⟩

private theorem finite_no_fork (amb : IsAmbient T M κ) (simple : SimpleTheory T)
    {φ : L.Formula (Fin n ⊕ Fin r)} {b : Fin r → M} (hb : ∀ i, b i ∈ A)
    (x : Fin n → M) (hx : φ.Realize (Sum.elim x b)) : ¬ ForksOver L κ A φ b := by
  classical
  rintro ⟨d,m,ψ,c,div,cover⟩
  choose l s bad mov using fun i => dividing_witness amb b hb (div i)
  let K := Finset.univ.sup l + 1
  have le (i) : l i ≤ K := Nat.le_succ_of_le (Finset.le_sup (f := l) (Finset.mem_univ i))
  let X := {a : Fin n → M | φ.Realize (Sum.elim a b)}
  let Q := fun i => {a : Fin n → M | (ψ i).Realize (Sum.elim a (c i))}
  have all (h : ℕ) : divRankGE ψ K X h := by
    induction h with
    | zero => rw [divRankGE]; exact ⟨x,hx⟩
    | succ h ih =>
      obtain ⟨i,hi⟩ := divRank_disjunction Q cover ih
      rw [divRankGE]
      refine ⟨i,s i,?_,fun j => ?_⟩
      · rintro f hf ⟨a,ha⟩
        let g := Fin.castLE (le i)
        exact bad i (f ∘ g) (hf.comp (Fin.castLE_injective _))
          ⟨a,fun t => ha (g t)⟩
      · obtain ⟨e,fix,move⟩ := mov i j
        apply rank_map e _ hi
        rintro a ⟨ha,qa⟩
        exact ⟨by simpa only [X,mem_ofPred_eq,fix] using (mapSum e φ a b).mpr ha,
          by simpa only [move] using (mapSum e (ψ i) a (c i)).mpr qa⟩
  have : M ⊨ T := amb.2.1
  obtain ⟨h,bound⟩ := divRankBound.{u,v,w} amb.1 simple ψ K (Nat.succ_pos _)
  exact bound M (DR.mono (all h) (subset_univ _) h le_rfl)

/-- A single formula of the type is realized in the ambient model even
when the entire type is too large for saturation. -/
private lemma realize_member {α : Type t} (p : (namedTheory L A).CompleteType α)
    (φ : L.Formula (α ⊕ Fin r)) (b : Fin r → A) (h : instanceSentence φ b ∈ p) :
    ∃ x : α → M, φ.Realize (Sum.elim x fun i => (b i).val) := by
  have hr := (finiteRealizations M (fun _ : Unit => instF φ b)).mp
  have hs : ((L[[A]].lhomWithConstants α).onTheory (namedTheory L A) ∪
      range (fun _ : Unit => Formula.equivSentence (instF φ b))).IsSatisfiable := by
    apply p.isMaximal.1.mono
    apply union_subset p.subset
    rintro _ ⟨_,rfl⟩
    exact h
  obtain ⟨x,hx⟩ := hr hs {()}
  exact ⟨x,(realizeInst φ b x).mp (hx () (by simp))⟩

theorem extensionBase {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} (amb : IsAmbient T M κ) (simple : SimpleTheory T)
    {A : Set M} {α : Type t} (p : (namedTheory L A).CompleteType α) :
    ¬ TypeForksOver L κ A p := by
  rintro ⟨r,φ,b,h,f⟩
  obtain ⟨x,hx⟩ := realize_member p φ b h
  have ind : IndependentOver L κ A x ∅ := by
    intro n j hf
    obtain ⟨l,ψ,c,hc,hψ,fψ⟩ := forks_typeOf_iff.mp hf
    exact finite_no_fork amb simple (A := A) (by simpa using hc) _ hψ fψ
  have hn := independent_iff_nonforking.mp ind
  rw [union_empty] at hn
  exact hn ⟨r,φ,b,(instance_mem_typeOf φ b x).mpr hx,f⟩

theorem global_nonforking_extension {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} (amb : IsAmbient T M κ) (simple : SimpleTheory T)
    {A : Set M} {α : Type t} (p : (namedTheory L A).CompleteType α) :
    ∃ q : GlobalType L M α, restrictParameters (Set.subset_univ A) q = p ∧
      ¬ TypeForksOver L κ A q :=
  extend_nonforking (subset_univ A) p (extensionBase amb simple p)

end JointFoundations.FND03
