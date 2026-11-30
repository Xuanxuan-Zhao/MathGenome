import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.IntegerCongruences
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

universe s

namespace UniversalAlgebra

private abbrev cyclicGroup (n : ℕ) : Algebra groupSignature.{s} (Multiplicative (ZMod n)) :=
  groupAlgebra.{s, 0} (Multiplicative (ZMod n))

/-- Pullback along reduction modulo n, whose kernel is nℤ. -/
private def residueSubgroupOrderIso (n : ℕ) :
    AddSubgroup (ZMod n) ≃o Set.Ici (AddSubgroup.zmultiples (n : ℤ)) := by
  let f := Int.castAddHom (ZMod n)
  have hker : f.ker = AddSubgroup.zmultiples (n : ℤ) := ZMod.ker_intCastAddHom n
  have hsurj : Function.Surjective f := ZMod.intCast_surjective
  refine
    { toFun := fun H => ⟨H.comap f, hker ▸ H.ker_le_comap f⟩
      invFun := fun H => H.val.map f
      left_inv := AddSubgroup.map_comap_eq_self_of_surjective hsurj
      right_inv := fun H => Subtype.ext (AddSubgroup.comap_map_eq_self (hker.symm ▸ H.property))
      map_rel_iff' := fun {_ _} => AddSubgroup.comap_le_comap_of_surjective hsurj }

private def cyclicCongruenceOrderIso (n : ℕ) :
    Congruence (cyclicGroup.{s} n) ≃o Set.Ici (AddSubgroup.zmultiples (n : ℤ)) :=
  (abelianGroupCongruenceOrderIso.{s, 0} (ZMod n)).trans (residueSubgroupOrderIso n)

/-- Congruences on the cyclic group pull back to the integer subgroups containing nℤ. -/
theorem cyclic_group_congruence_correspondence (n : ℕ) :
    ∃ e : Congruence (cyclicGroup.{s} n) ≃o Set.Ici (AddSubgroup.zmultiples (n : ℤ)),
      ∀ (θ : Congruence (cyclicGroup.{s} n)) (a b : ℤ),
        a - b ∈ (e θ).val ↔ θ (Multiplicative.ofAdd (a : ZMod n))
          (Multiplicative.ofAdd (b : ZMod n)) := by
  refine ⟨cyclicCongruenceOrderIso n, fun θ a b => ?_⟩
  let g := abelianGroupCongruenceOrderIso.{s, 0} (ZMod n)
  change ((↑(a - b) : ZMod n) ∈ g θ) ↔ _
  rw [Int.cast_sub]
  have h := abelianGroupCongruenceOrderIso_symm_apply (g θ) (a : ZMod n) (b : ZMod n)
  change g.symm (g θ) _ _ ↔ _ at h
  rw [g.symm_apply_apply] at h
  exact h.symm

private theorem int_zmultiples_one : AddSubgroup.zmultiples (1 : ℤ) = ⊤ := by
  ext x
  simp

/-- Divisibility by p² leaves exactly the generators p², p, and 1. -/
theorem prime_square_subgroup_interval (p : ℕ) (hp : p.Prime) (H : AddSubgroup ℤ) :
    AddSubgroup.zmultiples (↑(p ^ 2 : ℕ) : ℤ) ≤ H ↔
      H = AddSubgroup.zmultiples (↑(p ^ 2 : ℕ) : ℤ) ∨
      H = AddSubgroup.zmultiples (p : ℤ) ∨ H = ⊤ := by
  have hle := (int_zmultiples_le_iff_dvd (p ^ 2) p).mpr (dvd_pow_self p (by decide))
  constructor
  · obtain ⟨m, hm, _⟩ := int_subgroup_eq_zmultiples H
    intro h
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp
      ((int_zmultiples_le_iff_dvd (p ^ 2) m).mp (hm ▸ h))
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by simpa [int_zmultiples_one] using hm))
    · exact Or.inr (Or.inl (by simpa using hm))
    · exact Or.inl hm
  · rintro (rfl | rfl | rfl)
    · exact le_rfl
    · exact hle
    · exact le_top

/-- The image of pℤ gives the unique proper nonzero congruence, which is the monolith. -/
theorem prime_square_monolith (p : ℕ) (hp : p.Prime) :
    ∃ μ : Congruence (cyclicGroup.{s} (p ^ 2)),
      μ.IsMonolith ∧ μ < ⊤ ∧
      (∀ θ, θ ≠ ⊥ → θ ≠ ⊤ → θ = μ) ∧
      (∀ x y : ZMod (p ^ 2), μ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
        x - y ∈ (AddSubgroup.zmultiples (p : ℤ)).map (Int.castAddHom (ZMod (p ^ 2)))) := by
  let f := Int.castAddHom (ZMod (p ^ 2))
  let g := abelianGroupCongruenceOrderIso.{s, 0} (ZMod (p ^ 2))
  let e := cyclicCongruenceOrderIso.{s} (p ^ 2)
  let K := AddSubgroup.zmultiples (↑(p ^ 2 : ℕ) : ℤ)
  let P := AddSubgroup.zmultiples (p : ℤ)
  have hKP : K ≤ P :=
    (int_zmultiples_le_iff_dvd (p ^ 2) p).mpr (dvd_pow_self p (by decide))
  have hKP' : K < P := lt_of_le_not_ge hKP fun h => by
    have hdvd := (int_zmultiples_le_iff_dvd p (p ^ 2)).mp h
    have hle := Nat.le_of_dvd hp.pos hdvd
    exact (lt_mul_of_one_lt_right hp.pos hp.one_lt).not_ge (by simpa only [pow_two] using hle)
  have hPt : P < ⊤ := lt_of_le_not_ge le_top fun h => by
    rw [← int_zmultiples_one] at h
    exact hp.ne_one (Nat.dvd_one.mp ((int_zmultiples_le_iff_dvd 1 p).mp h))
  let μ := e.symm ⟨P, hKP⟩
  have hmid : (e μ).val = P := congrArg Subtype.val (e.apply_symm_apply ⟨P, hKP⟩)
  have hbot : (e ⊥).val = K := by
    change (g ⊥).comap f = K
    rw [g.map_bot, AddMonoidHom.comap_bot]
    exact ZMod.ker_intCastAddHom (p ^ 2)
  have htop : (e ⊤).val = ⊤ := by
    change (g ⊤).comap f = ⊤
    rw [g.map_top, AddSubgroup.comap_top]
  have hμbot : (⊥ : Congruence (cyclicGroup.{s} (p ^ 2))) < μ := by
    apply e.lt_iff_lt.mp
    change (e ⊥).val < (e μ).val
    simpa only [hbot, hmid] using hKP'
  have hμtop : μ < ⊤ := by
    apply e.lt_iff_lt.mp
    change (e μ).val < (e ⊤).val
    simpa only [hmid, htop] using hPt
  have hcases (θ : Congruence (cyclicGroup.{s} (p ^ 2))) :
      θ = ⊥ ∨ θ = μ ∨ θ = ⊤ := by
    rcases (prime_square_subgroup_interval p hp (e θ).val).mp (e θ).property with h | h | h
    · exact Or.inl (e.injective (Subtype.ext (h.trans hbot.symm)))
    · exact Or.inr (Or.inl (e.injective (Subtype.ext (h.trans hmid.symm))))
    · exact Or.inr (Or.inr (e.injective (Subtype.ext (h.trans htop.symm))))
  refine ⟨μ, ⟨hμbot.ne', ?_⟩, hμtop, ?_, ?_⟩
  · intro θ hθ
    rcases hcases θ with rfl | rfl | rfl
    · exact (hθ rfl).elim
    · exact le_rfl
    · exact le_top
  · intro θ hθbot hθtop
    rcases hcases θ with h | h | h
    · exact (hθbot h).elim
    · exact h
    · exact (hθtop h).elim
  · intro x y
    have hpre : (g μ).comap f = P := hmid
    have himage : P.map f = g μ := by
      rw [← hpre]
      exact AddSubgroup.map_comap_eq_self_of_surjective ZMod.intCast_surjective (g μ)
    rw [himage]
    have h := abelianGroupCongruenceOrderIso_symm_apply (g μ) x y
    change g.symm (g μ) _ _ ↔ _ at h
    rwa [g.symm_apply_apply] at h

/-- The additive cyclic group of order p² is subdirectly irreducible and fails simplicity. -/
theorem prime_square_subdirectlyIrreducible_not_simple (p : ℕ) (hp : p.Prime) :
    (cyclicGroup.{s} (p ^ 2)).IsSubdirectlyIrreducible ∧
      ¬(cyclicGroup.{s} (p ^ 2)).IsSimple := by
  have : Nontrivial (ZMod (p ^ 2)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow' hp.one_lt (by decide : 2 ≠ 0)).ne'
  obtain ⟨μ, hμ, htop, _, _⟩ := prime_square_monolith.{s} p hp
  refine ⟨Algebra.isSubdirectlyIrreducible_iff_bot_isCompletelyMeetIrreducible.mpr
    (Congruence.bot_isCompletelyMeetIrreducible_iff_exists_monolith.mpr ⟨μ, hμ⟩), ?_⟩
  intro hs
  exact (hs.2 μ).elim hμ.1 htop.ne

end UniversalAlgebra
