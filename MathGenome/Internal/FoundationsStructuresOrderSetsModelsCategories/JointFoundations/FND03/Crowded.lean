import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pair
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DirectLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Crowded

open FirstOrder FirstOrder.Language Cardinal Filter
universe u v w z
namespace JointFoundations.FND03
namespace Crowded
variable {L : Language.{u,v}} {M N : Type z} [L.Structure M] [L.Structure N]
    {n m : ℕ}

theorem mapFiber (e : M ↪ₑ[L] N) (δ : L.Formula (Fin n ⊕ Fin m))
    (b : Fin m → M) (a : Fin n → M) :
    e ∘ a ∈ formulaFiber δ (e ∘ b) ↔ a ∈ formulaFiber δ b := by
  unfold formulaFiber
  simp only [Set.mem_ofPred_eq, ← Sum.comp_elim, e.map_formula]

/-- Use all old solutions as parameters in a finite disjunction of tuple equalities. -/
theorem reflectInfinite (e : M ↪ₑ[L] N) (δ : L.Formula (Fin n ⊕ Fin m))
    (b : Fin m → M) (h : (formulaFiber δ (e ∘ b)).Infinite) :
    (formulaFiber δ b).Infinite := by
  classical
  intro hf
  let := hf.fintype
  let p : L.Formula (M ⊕ Fin n) := δ.relabel (Sum.elim Sum.inr (Sum.inl ∘ b))
  let q : L.Formula (M ⊕ Fin n) := Formula.iSup fun a : formulaFiber δ b =>
    Formula.iInf fun j : Fin n => (Term.var (Sum.inr j)).equal (Term.var (Sum.inl (a.val j)))
  have hp (X : Type z) [L.Structure X] (f : M → X) :
      ((p.imp q).iAlls (Fin n)).Realize f ↔
      ∀ a ∈ formulaFiber δ (f ∘ b), ∃ c : formulaFiber δ b, f ∘ c.val = a := by
    rw [Formula.realize_iAlls]
    apply forall_congr'
    intro a
    unfold p q
    rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_iSup]
    have hh : (Sum.elim f a ∘ Sum.elim Sum.inr (Sum.inl ∘ b)) = Sum.elim a (f ∘ b) := by
      funext t; cases t <;> rfl
    rw [hh]
    apply imp_congr Iff.rfl
    apply exists_congr
    intro c
    rw [Formula.realize_iInf, funext_iff]
    apply forall_congr'
    intro j
    rw [Formula.realize_equal]
    exact eq_comm
  have ht := (hp N e).mp ((e.map_formula _ id).mpr ((hp M id).mpr
    fun a ha => ⟨⟨a,ha⟩,rfl⟩))
  exact h ((Set.finite_range (fun a : formulaFiber δ b => e ∘ a.val)).subset ht)

def Grows (e : M ↪ₑ[L] N) : Prop :=
  ∀ n m (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
    (formulaFiber δ b).Infinite → #M ≤ #(formulaFiber δ (e ∘ b))

/-- A fine ultrafilter on finite subsets of M lets each index in M choose a
local rank. Distinct indices have different ranks on an ultrafilter-large set. -/
theorem enlarge (L : Language.{u,v}) (M : Type z) [L.Structure M] [Nonempty M] :
    ∃ (N : Type z) (_ : L.Structure N) (_ : Nonempty N) (e : M ↪ₑ[L] N), Grows e := by
  classical
  let D := Finset M
  let U := Ultrafilter.of (atTop : Filter D)
  let P := Filter.Product (U : Filter D) (fun _ => M)
  let e : M ↪ₑ[L] P := {
    toFun := fun x => ((fun _ : D => x) : P)
    map_formula' := by
      intro n φ a
      exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
        φ (fun i _ => a i)).trans eventually_const }
  refine ⟨P, inferInstance, inferInstance, e, ?_⟩
  intro n m δ b hb
  let := hb.to_subtype
  let x := Infinite.natEmbedding (formulaFiber δ b)
  let r (i : M) (d : Finset M) : ℕ :=
    if h : i ∈ d then (Fintype.equivFin d ⟨i,h⟩).val else 0
  let a (i : M) (j : Fin n) : D → M := fun d => (x (r i d)).val j
  have ha (i : M) : (fun j => (a i j : P)) ∈ formulaFiber δ (e ∘ b) := by
    let y := Sum.elim (a i) (fun j (_ : D) => b j)
    have he : Sum.elim (fun j => (a i j : P)) (e ∘ b) = fun j => (y j : P) := by
      funext j; cases j <;> rfl
    change δ.Realize _
    erw [he]
    apply (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) δ y).mpr
    apply Eventually.of_forall
    intro d
    have hy : (fun j => y j d) = Sum.elim (x (r i d)).val b := by
      funext j; cases j <;> rfl
    rw [hy]
    exact (x _).property
  apply mk_le_of_injective (f := fun i => (⟨_,ha i⟩ : formulaFiber δ (e ∘ b)))
  intro i k h
  have hall : ∀ᶠ d in (U : Filter D), ∀ j, a i j d = a k j d :=
    eventually_all.mpr fun j => Quotient.exact' (congrFun (congrArg Subtype.val h) j)
  have hg : ∀ᶠ d in (U : Filter D), ({i,k} : Finset M) ≤ d :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨d, hd, hdk⟩ := (hall.and hg).exists
  have hr : r i d = r k d := x.injective (Subtype.ext (funext hd))
  have hi : i ∈ d := hdk (by simp)
  have hk : k ∈ d := hdk (by simp)
  simp only [r, dite_eq_left hi, dite_eq_left hk] at hr
  exact congrArg Subtype.val ((Fintype.equivFin d).injective (Fin.ext hr))

theorem tupleBound (M : Type z) (h : ℵ₀ ≤ #M) (n : ℕ) : #(Fin n → M) ≤ #M := by
  rw [mk_arrow, mk_fin, lift_natCast, lift_id', power_natCast]
  exact power_nat_le h

theorem unionBound {ι : Type w} {X : Type z} {κ : Cardinal.{z}} (h : ℵ₀ ≤ κ)
    (hi : lift.{z} #ι ≤ lift.{w} κ) (s : ι → Set X) (hs : ∀ i, #(s i) ≤ κ) :
    #(⋃ i, s i) ≤ κ :=
  lift_le.mp ((mk_iUnion_le_lift s).trans (mul_le_of_le (aleph0_le_lift.mpr h)
    hi (ciSup_le' fun i => lift_le.mpr (hs i))))

theorem countUnion {ι : Type w} [Countable ι] {X : Type z} {κ : Cardinal.{z}}
    (h : ℵ₀ ≤ κ) (s : ι → Set X) (hs : ∀ i, #(s i) ≤ κ) :
    #(⋃ i, s i) ≤ κ :=
  unionBound h ((lift_le_aleph0.mpr mk_le_aleph0).trans (aleph0_le_lift.mpr h)) s hs

/-- Keep the diagonal copy and all coordinates of the chosen witnesses. -/
theorem trim [Nonempty M] [Nonempty N] (e : M ↪ₑ[L] N) (he : Grows e)
    (hL : L.card ≤ ℵ₀) (hM : ℵ₀ ≤ #M) :
    ∃ (P : Type z) (_ : L.Structure P) (g : M ↪ₑ[L] P), #P = #M ∧ Grows g := by
  classical
  have : Countable L.Symbols := mk_le_aleph0_iff.mp hL
  have hw (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M) :
      ∃ a : M → Fin n → N, (formulaFiber δ b).Infinite →
        Function.Injective a ∧ ∀ i, a i ∈ formulaFiber δ (e ∘ b) := by
    by_cases hb : (formulaFiber δ b).Infinite
    · obtain ⟨f⟩ := he n m δ b hb
      exact ⟨fun i => (f i).val, fun _ =>
        ⟨Subtype.val_injective.comp f.injective, fun i => (f i).property⟩⟩
    · exact ⟨fun _ _ => Classical.arbitrary N, fun h => (hb h).elim⟩
  choose a ha using hw
  let A := Set.range e ∪ ⋃ n, ⋃ m, ⋃ δ, ⋃ b, ⋃ i, Set.range (a n m δ b i)
  have hA : #A ≤ #M := by
    apply (mk_union_le _ _).trans
    refine add_le_of_le hM mk_range_le ?_
    refine countUnion hM _ fun n => countUnion hM _ fun m => countUnion hM _ fun δ => ?_
    refine unionBound hM (by simpa using tupleBound M hM m) _ fun b => ?_
    refine unionBound hM le_rfl _ fun i => ?_
    exact (lift_le_aleph0.mp (mk_range_le_lift.trans
      (lift_le_aleph0.mpr mk_le_aleph0))).trans hM
  obtain ⟨S,hS,hcard⟩ := downwardExact (L := L) A (#M) hM
    ((lift_le_aleph0.mpr hL).trans (aleph0_le_lift.mpr hM))
    (lift_le.mpr hA) (lift_le.mpr (mk_le_of_injective e.injective))
  let g : M ↪ₑ[L] S := {
    toFun := fun x => ⟨e x, hS (.inl ⟨x,rfl⟩)⟩
    map_formula' := by
      intro k φ v
      exact (S.subtype.map_formula φ _).symm.trans (e.map_formula φ v) }
  refine ⟨S, inferInstance, g, lift_inj.mp hcard, ?_⟩
  intro n m δ b hb
  let c (i : M) (j : Fin n) : S := ⟨a n m δ b i j, hS (.inr (by
    simp only [Set.mem_iUnion]
    exact ⟨n,m,δ,b,i,j,rfl⟩))⟩
  have hc (i : M) : c i ∈ formulaFiber δ (g ∘ b) :=
    (mapFiber S.subtype δ (g ∘ b) (c i)).mp ((ha n m δ b hb).2 i)
  apply mk_le_of_injective (f := fun i => (⟨_, hc i⟩ : formulaFiber δ (g ∘ b)))
  intro i j hij
  exact (ha n m δ b hb).1 (congrArg (fun t : formulaFiber δ (g ∘ b) =>
    S.subtype ∘ t.val) hij)

section Chain
variable (G : ℕ → Type z) [∀ i, L.Structure (G i)]
  (s : ∀ i, G i ↪ₑ[L] G (i+1))

def chain (i j : ℕ) (h : i ≤ j) : G i ↪ₑ[L] G j :=
  Nat.leRecOn h (@fun k g => (s k).comp g) (ElementaryEmbedding.refl L _)

theorem chainFun (i j : ℕ) (h : i ≤ j) :
    (chain G s i j h : G i → G j) = Nat.leRecOn h (@fun k => s k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  ext x
  induction k with
  | zero => simp [chain, Nat.leRecOn_self]
  | succ k ih =>
    rw [Nat.leRecOn_succ le_self_add, chain, Nat.leRecOn_succ le_self_add, ← chain,
      ElementaryEmbedding.comp_apply, ih]

instance chainSystem : DirectedSystem G fun i j h => (chain G s i j h).toEmbedding := by
  change DirectedSystem G (fun i j h => (chain G s i j h : G i → G j))
  constructor
  · intro i x
    simp [chainFun, Nat.leRecOn_self]
  · intro k j i hij hjk x
    simp [chainFun, Nat.leRecOn_trans hij hjk]

/-- Parameters lift to a common stage, and the next stage supplies enough solutions. -/
theorem limitCrowded [∀ i, Nonempty (G i)] (T : L.Theory) (hT : G 0 ⊨ T)
    (κ : Cardinal.{z}) (hk : ℵ₀ ≤ κ) (hc : ∀ i, #(G i) = κ)
    (hs : ∀ i, Grows (s i)) :
    ∃ N : Theory.ModelType.{u,v,z} T, #N = κ ∧ IsCrowded L N := by
  classical
  let f := fun i j h => (chain G s i j h).toEmbedding
  let P := Language.DirectLimit G f
  obtain ⟨hne,he⟩ := directLimitElementary G (chain G s)
  choose e he using he
  have ht : P ⊨ T := ((e 0).theory_model_iff T).mp hT
  have hp : #P = κ := by
    apply le_antisymm
    · have hu : (Set.univ : Set P) = ⋃ i, Set.range (e i) := by
        symm; apply Set.eq_univ_of_forall
        intro x
        obtain ⟨i,y,rfl⟩ := Language.DirectLimit.exists_of (f := f) x
        exact Set.mem_iUnion.mpr ⟨i,y,he i y⟩
      rw [← mk_univ, hu]
      exact countUnion hk _ fun i => mk_range_le.trans (hc i).le
    · exact (hc 0).ge.trans (mk_le_of_injective (e 0).injective)
  refine ⟨ht.bundled, hp, ?_⟩
  change IsCrowded L P
  intro n m δ b hb
  apply le_antisymm
  · exact (mk_subtype_le _).trans (tupleBound P (hk.trans hp.ge) n)
  obtain ⟨i,c,hc'⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f b
  have hbe : b = e i ∘ c := hc'.trans (funext fun j => (he i (c j)).symm)
  rw [hbe] at hb
  have hg := hs i n m δ c (reflectInfinite (e i) δ c hb)
  have hnext : b = e (i+1) ∘ (s i ∘ c) := by
    rw [hbe]
    funext j
    simp only [Function.comp_apply, he]
    have hh : f i (i+1) (Nat.le_succ i) (c j) = s i (c j) := by
      change chain G s i (i+1) _ (c j) = _
      rw [chain, Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]
      rfl
    rw [← hh]
    exact Language.DirectLimit.of_f.symm
  rw [hnext, hp, ← hc i]
  refine hg.trans (mk_le_of_injective (f := fun a : formulaFiber δ (s i ∘ c) =>
    (⟨e (i+1) ∘ a.val, (mapFiber (e (i+1)) δ _ _).mpr a.property⟩ :
      formulaFiber δ (e (i+1) ∘ (s i ∘ c)))) ?_)
  intro a d h
  exact Subtype.ext (funext fun j =>
    (e (i+1)).injective (congrFun (congrArg Subtype.val h) j))

end Chain
end Crowded

open Crowded

theorem existsCrowded {L : Language.{u,v}} (T : L.Theory) (_ : T.IsComplete)
    (hL : L.card ≤ ℵ₀) (h : ∃ M : Theory.ModelType.{u,v,w} T, Infinite M)
    (κ : Cardinal.{z}) (hk : ℵ₀ < κ) :
    ∃ N : Theory.ModelType.{u,v,z} T, #N = κ ∧ IsCrowded L N := by
  classical
  obtain ⟨M,hM⟩ := modelExact T h κ hk.le
    ((lift_le_aleph0.mpr hL).trans (aleph0_le_lift.mpr hk.le))
  let Stage := {X : Theory.ModelType.{u,v,z} T // #X = κ}
  have step (X : Stage) : ∃ (Y : Stage) (e : X.val ↪ₑ[L] Y.val), Grows e := by
    obtain ⟨N,st,ne,e,he⟩ := enlarge L X.val
    obtain ⟨P,sp,g,hp,hg⟩ := trim e he hL (hk.le.trans X.property.ge)
    have : Nonempty P := Nonempty.map g inferInstance
    have ht := (g.theory_model_iff T).mp X.val.is_model
    exact ⟨⟨ht.bundled,hp.trans X.property⟩,g,hg⟩
  choose next emb grow using step
  let X : ℕ → Stage := Nat.rec ⟨M,hM⟩ (fun _ => next)
  let G : ℕ → Type z := fun i => (X i).val
  let : ∀ i, L.Structure (G i) := fun i => (X i).val.struc
  let : ∀ i, Nonempty (G i) := fun i => (X i).val.nonempty'
  exact limitCrowded G (fun i => emb (X i)) T (X 0).val.is_model κ hk.le
    (fun i => (X i).property) (fun i => grow (X i))

end JointFoundations.FND03
