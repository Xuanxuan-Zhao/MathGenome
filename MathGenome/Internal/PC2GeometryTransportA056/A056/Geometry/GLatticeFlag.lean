import Mathlib.LinearAlgebra.Dimension.Localization
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeFlag
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell
open Module Submodule
namespace A056.GLattice

variable {n : ℕ} (B : E n ≃ₗ[ℝ] E n)

private abbrev cut (V : Submodule ℝ (E n)) := lattice B ⊓ V.restrictScalars ℤ

private instance discreteCut (V : Submodule ℝ (E n)) : DiscreteTopology (cut B V) :=
  DiscreteTopology.of_continuous_injective
    (f := inclusion (show cut B V ≤ lattice B from inf_le_left))
    (continuous_subtype_val.subtype_mk _) (inclusion_injective _)

private lemma rankCut (V : Submodule ℝ (E n))
    (h : span ℝ (cut B V : Set (E n)) = V) :
    finrank ℤ (cut B V) = finrank ℝ V := by
  have hd : DiscreteTopology (span ℤ (cut B V : Set (E n))) := by
    rw [span_eq]
    infer_instance
  have e := Real.finrank_eq_int_finrank_of_discrete hd
  rw [Set.finrank, Set.finrank, span_eq, h] at e
  exact e.symm

private lemma stepCut (W V : Submodule ℝ (E n))
    (hw : span ℝ (cut B W : Set (E n)) = W)
    (hv : span ℝ (cut B V : Set (E n)) = V)
    (hle : W ≤ V) (hd : finrank ℝ V = finrank ℝ W + 1) :
    ∃ y : E n, cut B V = cut B W ⊔ span ℤ {y} := by
  let f := (W.mkQ.restrictScalars ℤ).domRestrict (cut B V)
  have hk : f.ker.map (cut B V).subtype = cut B W := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property.1, (Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hz)⟩
    · intro hx
      exact ⟨⟨x, hx.1, hle hx.2⟩, LinearMap.mem_ker.mpr ((Quotient.mk_eq_zero W).mpr hx.2), rfl⟩
  have hr := f.ker.finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, (equivMapOfInjective _
    (injective_subtype (cut B V)) f.ker).finrank_eq, hk, rankCut B W hw, rankCut B V hv, hd] at hr
  have : Module.Finite ℤ f.range := Module.Finite.range f
  have : HasUniqueDiv (E n ⧸ W) := .of_module_rat _
  have : Module.Free ℤ f.range := by infer_instance
  obtain ⟨v, -, gen⟩ := finrank_eq_one_iff'.mp (show finrank ℤ f.range = 1 by omega)
  obtain ⟨y, hy⟩ := v.property
  refine ⟨y, le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1, hle hx.2⟩)
    ((span_singleton_le_iff_mem _ _).mpr y.property))⟩
  intro x hx
  let z : cut B V := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := gen ⟨f z, LinearMap.mem_range_self f z⟩
  have hz : z - c • y ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hy, sub_eq_zero]
    exact (congrArg Subtype.val hc).symm
  refine mem_sup.mpr ⟨x - c • (y : E n), ?_, c • (y : E n), smul_mem _ _ (mem_span_singleton_self _), sub_add_cancel _ _⟩
  rw [← hk]
  exact ⟨_, hz, rfl⟩

variable (F : Set (Submodule ℝ (E n)))
private lemma nextSpace
    (chain : ∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U)
    (rat : ∀ V ∈ F, span ℝ (cut B V : Set (E n)) = V)
    (W : Submodule ℝ (E n)) (hw : span ℝ (cut B W : Set (E n)) = W)
    (comp : ∀ V ∈ F, W ≤ V ∨ V ≤ W) (small : finrank ℝ W < n) :
    ∃ V : Submodule ℝ (E n), W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧
      span ℝ (cut B V : Set (E n)) = V ∧ ∀ U ∈ F, V ≤ U ∨ U ≤ V := by
  classical
  let P (d : ℕ) := ∃ U : Submodule ℝ (E n), (U = ⊤ ∨ U ∈ F) ∧ W < U ∧ finrank ℝ U = d
  have ex : ∃ d, P d := by
    refine ⟨_, ⊤, Or.inl rfl, lt_of_le_of_ne le_top ?_, rfl⟩
    intro e
    rw [e, finrank_top, finrank_euclideanSpace_fin] at small
    exact lt_irrefl _ small
  obtain ⟨U, hu, hwu, du⟩ := Nat.find_spec ex
  have ru : span ℝ (cut B U : Set (E n)) = U := by
    rcases hu with rfl | hu
    · simp [cut, lattice]
    exact rat U hu
  obtain ⟨x,hx,hxw⟩ : ∃ x ∈ cut B U, x ∉ W := by
    by_contra! h
    exact hwu.not_ge (ru ▸ (span_le.mpr h : span ℝ (cut B U : Set (E n)) ≤ W))
  let V := W ⊔ span ℝ {x}
  have vu : V ≤ U := sup_le hwu.le ((span_singleton_le_iff_mem _ _).mpr hx.2)
  have wv : W ≤ V := le_sup_left
  refine ⟨V, wv, finrank_sup_span_singleton hxw, le_antisymm (span_le.mpr fun _ h => h.2) ?_, ?_⟩
  · apply sup_le
    · exact hw.ge.trans (span_mono fun z hz => ⟨hz.1, wv hz.2⟩)
    · exact (span_singleton_le_iff_mem _ _).mpr (subset_span
        (show x ∈ cut B V from ⟨hx.1, (le_sup_right : span ℝ {x} ≤ V) (mem_span_singleton_self _)⟩))
  intro T ht
  by_cases h : T ≤ W
  · exact Or.inr (h.trans wv)
  have wt := lt_of_le_not_ge ((comp T ht).resolve_right h) h
  have d : finrank ℝ U ≤ finrank ℝ T := du.le.trans (Nat.find_min' ex ⟨T, Or.inr ht, wt, rfl⟩)
  have c : U ≤ T ∨ T ≤ U := hu.elim (fun e => Or.inr (e ▸ le_top)) (fun a => chain U a T ht)
  exact Or.inl (vu.trans (c.elim id fun t => (eq_of_le_of_finrank_le t d).ge))

private def part (a : Fin n → E n) (k : ℕ) := a '' {i | i.val < k}

private def Good (s : Set (E n)) (k : ℕ) : Prop :=
  finrank ℝ (span ℝ s) = k ∧ span ℤ s = cut B (span ℝ s) ∧
    ∀ V ∈ F, span ℝ s ≤ V ∨ V ≤ span ℝ s

private lemma goodZero (a : Fin n → E n) : Good B F (part a 0) 0 := by
  have e : part a 0 = ∅ := by ext x; simp [part]
  rw [e]
  simp [Good, cut]

private lemma goodStep
    (chain : ∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U)
    (rat : ∀ V ∈ F, span ℝ (cut B V : Set (E n)) = V)
    (s : Set (E n)) (k : ℕ) (h : Good B F s k) (hk : k < n) :
    ∃ y, Good B F (insert y s) (k+1) := by
  let W := span ℝ s
  have hw : span ℝ (cut B W : Set (E n)) = W := by
    rw [show cut B W = span ℤ s from h.2.1.symm, span_span_of_tower]
  obtain ⟨V, le, dim, hv, comp⟩ := nextSpace B F chain rat W hw h.2.2 (h.1.symm ▸ hk)
  obtain ⟨y, hy⟩ := stepCut B W V hw hv le dim
  have hz : span ℤ (insert y s) = cut B V := by rw [hy, span_insert, sup_comm, h.2.1]
  have hr : span ℝ (insert y s) = V := by rw [← span_span_of_tower ℤ, hz, hv]
  refine ⟨y, ?_⟩
  unfold Good
  rw [hr]
  exact ⟨dim.trans (congrArg Nat.succ h.1), hz, comp⟩

private lemma extendGood
    (chain : ∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U)
    (rat : ∀ V ∈ F, span ℝ (cut B V : Set (E n)) = V)
    (k : ℕ) (hk : k ≤ n) (a : Fin n → E n) (ha : ∀ j ≤ k, Good B F (part a j) j) :
    ∃ b, Adapted B F b ∧ ∀ i : Fin n, i.val < k → b i = a i := by
  by_cases small : k < n
  · obtain ⟨y, hy⟩ := goodStep B F chain rat _ k (ha k le_rfl) small
    let c : Fin n → E n := fun i => if i.val = k then y else a i
    have old (j : ℕ) (hj : j ≤ k) : part c j = part a j :=
      Set.image_congr fun i hi => ite_eq_right (ne_of_lt (lt_of_lt_of_le hi hj))
    have new : part c (k+1) = insert y (part a k) := by
      rw [← old k le_rfl]
      have e : {i : Fin n | i.val < k+1} = insert (⟨k,small⟩ : Fin n) {i | i.val < k} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
        omega
      unfold part
      rw [e, Set.image_insert_eq, show c ⟨k,small⟩ = y from ite_eq_left rfl]
    have hc (j : ℕ) (hj : j ≤ k+1) : Good B F (part c j) j := by
      rcases hj.eq_or_lt with rfl | h
      · rwa [new]
      rw [old j (by omega)]
      exact ha _ (by omega)
    obtain ⟨b,hb,eq⟩ := extendGood chain rat (k+1) small c hc
    exact ⟨b,hb,fun i hi => (eq i (by omega)).trans (ite_eq_right (ne_of_lt hi))⟩
  have e : k = n := by omega
  subst k
  have full := ha n le_rfl
  have top : span ℝ (part a n) = ⊤ :=
    eq_of_le_of_finrank_le le_top (by rw [full.1, finrank_top, finrank_euclideanSpace_fin])
  have rg : part a n = Set.range a := by simp [part]
  let b := basisOfTopLeSpanOfCardEqFinrank a (rg ▸ top.ge : (⊤ : Submodule ℝ (E n)) ≤ _)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have eb : ⇑b = a := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  refine ⟨b, ⟨?_, ?_⟩, fun i _ => congrFun eb i⟩
  · rw [eb, ← rg, full.2.1, top]
    simp [cut]
  intro V hv
  rw [eb]
  have d : finrank ℝ V ≤ n := by simpa [E] using V.finrank_le
  obtain ⟨r,z,t⟩ := ha _ d
  have eq : span ℝ (part a (finrank ℝ V)) = V := by
    rcases t V hv with l|l
    · exact eq_of_le_of_finrank_le l r.ge
    exact (eq_of_le_of_finrank_le l r.le).symm
  exact ⟨eq, z.trans (congrArg (cut B) eq)⟩
termination_by n-k

theorem rational_flag_basis
    (chain : ∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U)
    (rat : ∀ V ∈ F, span ℝ ((lattice B : Set (E n)) ∩ V) = V) :
    ∃ b, Adapted B F b := by
  obtain ⟨b,hb,-⟩ := extendGood B F chain rat 0 (Nat.zero_le _) 0 (by
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact goodZero B F _)
  exact ⟨b,hb⟩

theorem rational_flag_basis_first
    (chain : ∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U)
    (rat : ∀ V ∈ F, span ℝ ((lattice B : Set (E n)) ∩ V) = V)
    (p : E n) (hp : p ≠ 0)
    (prim : span ℤ {p} = lattice B ⊓ (span ℝ {p}).restrictScalars ℤ)
    (mem : ∀ V ∈ F, V ≠ ⊥ → p ∈ V) :
    ∃ b, Adapted B F b ∧ ∀ i : Fin n, i.val = 0 → b i = p := by
  have d : finrank ℝ (span ℝ {p}) = 1 := by
    exact finrank_span_singleton hp
  have hn : 1 ≤ n := by
    have l := (span ℝ {p}).finrank_le
    rwa [d, finrank_euclideanSpace_fin] at l
  let a : Fin n → E n := fun _ => p
  have h (j : ℕ) (hj : j ≤ 1) : Good B F (part a j) j := by
    interval_cases j
    · exact goodZero B F _
    have e : part a 1 = {p} := by
      ext x
      constructor
      · rintro ⟨i, -, rfl⟩
        exact rfl
      rintro (rfl : x = p)
      exact ⟨⟨0,hn⟩, Nat.zero_lt_one, rfl⟩
    rw [e]
    refine ⟨d,prim,fun V hv => ?_⟩
    by_cases t : V = ⊥
    · exact Or.inr (t.le.trans bot_le)
    exact Or.inl ((span_singleton_le_iff_mem _ _).mpr (mem V hv t))
  obtain ⟨b,hb,eq⟩ := extendGood B F chain rat 1 hn a h
  exact ⟨b,hb,fun i hi => eq i (by omega)⟩

theorem lattice_flag_basis (u : Fin n → E n)
    (hu : ∀ i, u i ∈ lattice B) (li : LinearIndependent ℝ u) :
    ∃ b : Basis (Fin n) ℝ (E n), span ℤ (Set.range b) = lattice B ∧
      ∀ k : ℕ, let s := {i : Fin n | i.val < k}
               let V := span ℝ (u '' s)
               span ℝ (b '' s) = V ∧ span ℤ (b '' s) = lattice B ⊓ V.restrictScalars ℤ := by
  let V := fun k => span ℝ (part u k)
  have mono : Monotone V := fun _ _ h => span_mono
    (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)
  have ch : ∀ U ∈ Set.range V, ∀ T ∈ Set.range V, U ≤ T ∨ T ≤ U := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (le_total i j).imp (fun h => mono h) (fun h => mono h)
  have rat : ∀ T ∈ Set.range V, span ℝ ((lattice B : Set (E n)) ∩ T) = T := by
    rintro _ ⟨k,rfl⟩
    refine le_antisymm (span_le.mpr fun _ h => h.2) (span_mono ?_)
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hu i, subset_span ⟨i,hi,rfl⟩⟩
  obtain ⟨b,hb,h⟩ := rational_flag_basis B _ ch rat
  refine ⟨b,hb,fun k => ?_⟩
  let f : Fin (min k n) → Fin n := Fin.castLE (min_le_right _ _)
  have e : Set.range (u ∘ f) = part u k := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i, (lt_min_iff.mp i.isLt).1, rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i.val,lt_min hi i.isLt⟩,rfl⟩
  have dim : finrank ℝ (V k) = min k n := by
    unfold V
    rw [← e, finrank_span_eq_card (li.comp f (Fin.castLE_injective _)), Fintype.card_fin]
  have t := h (V k) ⟨k,rfl⟩
  dsimp only at t
  have eq : {i : Fin n | i.val < finrank ℝ (V k)} = {i : Fin n | i.val < k} := by
    ext i
    simp [dim, lt_min_iff]
  rw [eq] at t
  exact t

end A056.GLattice
