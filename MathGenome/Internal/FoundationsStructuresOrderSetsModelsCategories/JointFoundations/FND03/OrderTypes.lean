import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BranchCuts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import Mathlib.Data.Finset.Sort

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Filter
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory} {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)}

theorem orderPatternOfFinite (h : HasOrderProperty T φ) (I : Type w) [LinearOrder I] :
    ∃ (M : Theory.ModelType.{u,v,max u v w} T)
      (a : I → Fin m → M) (b : I → Fin n → M), OrderPattern φ a b := by
  classical
  choose P a b hp using h
  let M := fun s : Finset I => (P s.card).Carrier
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let N := Filter.Product (U : Filter (Finset I)) M
  have : N ⊨ T := by
    apply (Theory.model_iff _).mpr
    intro σ hσ
    exact (Ultraproduct.sentence_realize (u := U) (M := M) σ).mpr
      (Eventually.of_forall fun s => (P s.card).is_model.realize_of_mem σ hσ)
  let x : I → Fin m → ∀ s, M s := fun i k s =>
    if hi : i ∈ s then a s.card ((s.orderIsoOfFin rfl).symm ⟨i,hi⟩) k
    else Classical.choice inferInstance
  let y : I → Fin n → ∀ s, M s := fun i k s =>
    if hi : i ∈ s then b s.card ((s.orderIsoOfFin rfl).symm ⟨i,hi⟩) k
    else Classical.choice inferInstance
  refine ⟨Theory.ModelType.of T N, fun i k => (x i k : N), fun i k => (y i k : N), ?_⟩
  intro i j
  let z := Sum.elim (x i) (y j)
  have he : Sum.elim (fun k => (x i k : N)) (fun k => (y j k : N)) =
      fun k => (z k : N) := by funext k; cases k <;> rfl
  change φ.Realize (Sum.elim (fun k => (x i k : N)) (fun k => (y j k : N))) ↔ i < j
  rw [he, Ultraproduct.realize_formula_cast (u := U) (M := M)]
  refine Iff.trans (eventually_congr ?_) eventually_const
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({i,j} : Finset I)] with s hs
  have hi : i ∈ s := hs (by simp)
  have hj : j ∈ s := hs (by simp)
  let e := (s.orderIsoOfFin rfl).symm
  have hz : (fun k => z k s) = Sum.elim (a s.card (e ⟨i,hi⟩)) (b s.card (e ⟨j,hj⟩)) := by
    funext k
    cases k <;> simp [z,x,y,hi,hj,e]
  rw [hz, hp s.card, e.lt_iff_lt]
  rfl

theorem realizeLocalInstance {M : Type w} [L.Structure M] {A : Set M}
    (a : Fin m → M) (b : Fin n → A) :
    (localInstance φ b).Realize a ↔ φ.Realize (Sum.elim a (fun k => (b k).val)) := by
  unfold localInstance Formula.Realize
  rw [← BoundedFormula.realize_constantsVarsEquiv, Equiv.apply_symm_apply]
  apply Formula.realize_relabel.trans
  have he : Sum.elim (fun c : A => (L.con c : M)) a ∘
      Sum.elim (Sum.inr : Fin m → A ⊕ Fin m) (Sum.inl ∘ b) =
      Sum.elim a (fun k => (b k).val) := by funext k; cases k <;> rfl
  rw [he]
  rfl

open BranchCuts

theorem manyOrderTypes (h : HasOrderProperty T φ) (κ : Cardinal.{w}) (hκ : ℵ₀ ≤ κ) :
    ∃ (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M),
      #A ≤ Cardinal.lift.{max u v} κ ∧
      Cardinal.lift.{max u v} κ < #(localTypes φ A) ∧
      Cardinal.lift.{max u v} κ < #(TypesOver L A m) := by
  classical
  obtain ⟨μ, -, -, hn, -, hb, ord, -, sep⟩ := exists_branchCuts κ hκ
  let : LinearOrder (Node μ ⊕ Branch μ) := ord
  obtain ⟨M,a,b,hp⟩ := orderPatternOfFinite h (Node μ ⊕ Branch μ)
  let f : Node μ × Fin n → M := fun p => b (.inl p.1) p.2
  let A := Set.range f
  have hA : #A ≤ Cardinal.lift.{max u v} κ := by
    have hd : #(Node μ × Fin n) ≤ κ := by
      rw [mk_prod]
      apply Cardinal.mul_le_of_le hκ
      · simpa using hn
      · simpa using (natCast_lt_aleph0 (n := n)).le.trans hκ
    have ht := (mk_range_le_lift (f := f)).trans (lift_le.mpr hd)
    rw [lift_id'.{w,max u v}, lift_umax.{w,max u v}] at ht
    exact ht
  let d : Node μ → Fin n → A := fun i k => ⟨f (i,k), ⟨(i,k),rfl⟩⟩
  let p : Branch μ → TypesOver L A m := fun c => (namedTheory L A).typeOf (a (.inr c))
  let g : Branch μ → localTypes φ A := fun c =>
    ⟨{t | Formula.equivSentence (localInstance φ t) ∈ p c}, p c, rfl⟩
  have test (c : Branch μ) (i : Node μ) :
      d i ∈ (g c).val ↔ ord.lt (.inr c) (.inl i) := by
    change Formula.equivSentence (localInstance φ (d i)) ∈
      (namedTheory L A).typeOf (a (.inr c)) ↔ _
    rw [Theory.CompleteType.formula_mem_typeOf, realizeLocalInstance]
    exact hp (.inr c) (.inl i)
  have inj : Function.Injective g := by
    intro c e he
    by_contra hne
    obtain ⟨i, hi⟩ := sep c e hne
    have same := (test c i).symm.trans ((show d i ∈ (g c).val ↔ d i ∈ (g e).val by rw [he]).trans (test e i))
    rcases hi with ⟨hc,he'⟩ | ⟨he',hc⟩
    · exact (lt_asymm he' (same.mp hc))
    · exact (lt_asymm hc (same.mpr he'))
  have hl : Cardinal.lift.{max u v} κ < #(localTypes φ A) := by
    have ht := lt_of_lt_of_le (lift_lt.mpr hb) (lift_mk_le_lift_mk_of_injective inj)
    rw [lift_id'.{w,max u v}, lift_umax.{w,max u v}] at ht
    exact ht
  exact ⟨M, A, hA, hl, hl.trans_le mk_range_le⟩

end JointFoundations.FND03
