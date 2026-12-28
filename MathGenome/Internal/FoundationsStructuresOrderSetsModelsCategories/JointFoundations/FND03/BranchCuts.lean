import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BranchCuts

open Cardinal
universe u
namespace JointFoundations.FND03.BranchCuts
variable {μ : Cardinal.{u}}

private theorem node_bound {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hm : IsLeast {ν : Cardinal.{u} | ℵ₀ ≤ ν ∧ κ < 2 ^ ν} μ)
    (hle : μ ≤ κ) : #(Node μ) ≤ κ := by
  unfold Node
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) ?_).trans ?_
  · intro i
    have hi : #(Set.Iio i) < μ := by
      have h := mk_Iio_lt i (by simp [Index])
      simpa [Index] using h
    rw [mk_arrow, mk_bool]
    simp only [lift_uzero, lift_ofNat]
    rcases lt_or_ge #(Set.Iio i) ℵ₀ with hf | hinf
    · exact (power_le_aleph0 (by exact_mod_cast (natCast_le_aleph0 (n := 2))) hf).trans hκ
    · exact le_of_not_gt fun h => hi.not_ge (hm.2 ⟨hinf, h⟩)
  · rw [sum_const]
    simp only [Index, lift_id, mk_ord_toType]
    exact (mul_le_mul_left hle κ).trans_eq (mul_eq_self hκ)

private theorem digit_inj : Function.Injective digit := by decide
private theorem digit_ne_one (b : Bool) : digit b ≠ 1 := by cases b <;> decide

private theorem node_ne_branch (n : Node μ) (b : Branch μ) :
    code (.inl n) ≠ code (.inr b) := by
  intro h
  have e := congrFun (congrArg ofLex h) n.1
  exact digit_ne_one (b n.1) (by simpa [code] using e.symm)

theorem code_injective : Function.Injective (code (μ := μ)) := by
  rintro (⟨i,f⟩ | b) (⟨k,g⟩ | c) h
  · have e := congrFun (congrArg ofLex h)
    have hik : i = k := by
      rcases lt_trichotomy i k with hl | he | hg
      · exact False.elim (digit_ne_one (g ⟨i,hl⟩) (by simpa [code, hl] using (e i).symm))
      · exact he
      · exact False.elim (digit_ne_one (f ⟨k,hg⟩) (by simpa [code, hg] using e k))
    subst k
    have efg : f = g := by
      funext j
      apply digit_inj
      have hj : j.val < i := j.property
      simpa [code, hj] using e j.val
    rw [efg]
  · exact (node_ne_branch _ _ h).elim
  · exact (node_ne_branch _ _ h.symm).elim
  · exact congrArg Sum.inr (funext fun j => digit_inj (congrFun (congrArg ofLex h) j))

private theorem split_between (b c : Branch μ) (i : Index μ)
    (he : ∀ j < i, b j = c j) (hb : b i = false) (hc : c i = true) :
    ∃ n : Node μ, code (.inr b) < code (.inl n) ∧ code (.inl n) < code (.inr c) := by
  refine ⟨⟨i, fun j => b j.val⟩, ⟨i, ?_, ?_⟩, ⟨i, ?_, ?_⟩⟩
  · intro j hj
    simp [code, hj]
  · simp [code, hb, digit]
  · intro j hj
    simp [code, hj, he j hj]
  · simp [code, hc, digit]

theorem exists_branchCuts :
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ μ : Cardinal.{u}, IsLeast {ν : Cardinal.{u} | ℵ₀ ≤ ν ∧ κ < 2 ^ ν} μ ∧
      μ ≤ κ ∧ #(Node μ) ≤ κ ∧ #(Branch μ) = 2 ^ μ ∧ κ < #(Branch μ) ∧
      ∃ ord : LinearOrder (Node μ ⊕ Branch μ),
        (∀ x y, ord.lt x y ↔ code x < code y) ∧
        ∀ b c : Branch μ, b ≠ c → ∃ n : Node μ,
          (ord.lt (.inr b) (.inl n) ∧ ord.lt (.inl n) (.inr c)) ∨
          (ord.lt (.inr c) (.inl n) ∧ ord.lt (.inl n) (.inr b)) := by
  intro κ hκ
  let S := {ν : Cardinal.{u} | ℵ₀ ≤ ν ∧ κ < 2 ^ ν}
  have hk : κ ∈ S := ⟨hκ, cantor κ⟩
  obtain ⟨μ, hm, hmin⟩ := wellFounded_lt.has_min S ⟨κ, hk⟩
  have least : IsLeast S μ := ⟨hm, fun ν hν => le_of_not_gt (hmin ν hν)⟩
  have hle := least.2 hk
  have hbranch : #(Branch μ) = 2 ^ μ := by
    simp only [Branch, Index, mk_arrow, mk_bool, lift_ofNat, lift_uzero, mk_ord_toType]
  refine ⟨μ, least, hle, node_bound hκ least hle, hbranch, hm.2.trans_eq hbranch.symm,
    LinearOrder.lift' code code_injective, fun _ _ => Iff.rfl, ?_⟩
  intro b c hbc
  obtain ⟨i, hi, hfirst⟩ := wellFounded_lt.has_min {j | b j ≠ c j}
    (not_forall.mp (fun h => hbc (funext h)))
  change b i ≠ c i at hi
  have he : ∀ j < i, b j = c j := fun j hj => by
    by_contra h
    exact hfirst j h hj
  cases hb : b i with
  | false =>
    have hc : c i = true := by cases hc : c i <;> simp_all
    obtain ⟨n, hn⟩ := split_between b c i he hb hc
    exact ⟨n, Or.inl hn⟩
  | true =>
    have hc : c i = false := by cases hc : c i <;> simp_all
    obtain ⟨n, hn⟩ := split_between c b i (fun j hj => (he j hj).symm) hc hb
    exact ⟨n, Or.inr hn⟩

end JointFoundations.FND03.BranchCuts
