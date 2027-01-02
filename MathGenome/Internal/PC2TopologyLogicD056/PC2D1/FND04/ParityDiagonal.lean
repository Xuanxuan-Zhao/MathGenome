import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ParityDiagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Kleene

namespace PC2D1.FND04.ParityDiagonal
open Nat.Partrec (Code)
open PairData Kleene

-- At position n the only possible successful pair is (n / 2, n % 2).
private def bit (c : Code) (a n : ℕ) : ℕ :=
  if Code.evaln (n / 2) c a = some (n % 2) ∧
      (n / 2 = 0 ∨ Code.evaln (n / 2 - 1) c a = none) then 1 else 0

private theorem bit_pr (c : Code) : Primrec₂ (bit c) := by
  have hk : Primrec (fun p : ℕ × ℕ => p.2 / 2) :=
    Primrec.nat_div.comp .snd (.const 2)
  have he {f : ℕ × ℕ → ℕ} (hf : Primrec f) :
      Primrec (fun p => Code.evaln (f p) c p.1) :=
    Code.primrec_evaln.comp ((hf.pair (.const c)).pair .fst)
  exact Primrec.ite ((Primrec.eq.comp (he hk)
    (Primrec.option_some.comp (Primrec.nat_mod.comp .snd (.const 2)))).and
    ((Primrec.eq.comp hk (.const 0)).or
      (Primrec.eq.comp (he (Primrec.nat_sub.comp hk (.const 1))) (.const none))))
    (.const 1) (.const 0)

private theorem bit_one (c : Code) (a n : ℕ) :
    bit c a n = 1 ↔ ∃ k j, FirstHit c a k j ∧ j < 2 ∧ n = 2*k+j := by
  simp only [bit, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨n / 2, n % 2, ⟨h, ?_⟩, by omega, by omega⟩
    intro l hl
    cases e : Code.evaln l c a with
    | none => rfl
    | some v =>
      have hv := Code.evaln_mono (show l ≤ n / 2 - 1 by omega)
        (show v ∈ Code.evaln l c a from e)
      rw [hp.resolve_left (by omega)] at hv
      contradiction
  · rintro ⟨k, j, ⟨h, hp⟩, hj, hn⟩
    rw [show n / 2 = k by omega, show n % 2 = j by omega]
    exact ⟨h, or_iff_not_imp_left.mpr fun hk => hp _ (by omega)⟩

private theorem first_exists {c : Code} {a j : ℕ} (h : j ∈ c.eval a) :
    ∃ k, FirstHit c a k j := by
  have hex := Code.evaln_complete.mp h
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro l hl
  cases e : Code.evaln l c a with
  | none => rfl
  | some v =>
    have hv : v ∈ Code.evaln l c a := e
    have eq := Part.mem_unique (Code.evaln_sound hv) h
    subst v
    exact False.elim (Nat.find_min hex hl hv)

private theorem first_le {c : Code} {a k j l v : ℕ}
    (h : FirstHit c a k j) (g : FirstHit c a l v) : k ≤ l := by
  by_contra! hl
  have hv := g.1
  rw [h.2 l hl] at hv
  contradiction

private theorem selfIndex (c : Code) :
    ∃ a, ∀ n, app a n = Part.some (bit c a n) := by
  obtain ⟨s, hs, es⟩ := specialization
  have hf : Computable (fun u => bit c (s (fstT u) (fstT u)) (sndT u)) :=
    (bit_pr c).to_comp.comp (hs.comp Pair.fstT_pr.to_comp Pair.fstT_pr.to_comp)
      Pair.sndT_pr.to_comp
  obtain ⟨d, hd⟩ := (representation _).mp hf.partrec
  refine ⟨s d d, fun n => ?_⟩
  rw [(es _ _ _).1, hd]
  change Part.some (bit c (s (fstT (pairT d n)) (fstT (pairT d n))) (sndT (pairT d n))) = _
  simp only [(Pair.projections _ _).1, (Pair.projections _ _).2]

theorem diagonal : Spec.diagonal := by
  intro b hb
  obtain ⟨c, rfl⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hb)
  obtain ⟨a, ha⟩ := selfIndex c
  refine ⟨c, rfl, a, bit c a, (bit_pr c).to_comp.comp (.const a) .id,
    ha, ?_, ?_, bit_one c a, ?_⟩
  · intro n
    unfold bit
    split <;> simp
  · intro m n hm hn
    obtain ⟨k, j, h, _, em⟩ := (bit_one c a m).mp hm
    obtain ⟨l, v, g, _, en⟩ := (bit_one c a n).mp hn
    have hk := Nat.le_antisymm (first_le h g) (first_le g h)
    have hj := Part.mem_unique (Code.evaln_sound h.1) (Code.evaln_sound g.1)
    rw [em, en, hk, hj]
  · intro j hj hbit
    obtain ⟨k, h⟩ := first_exists hj
    exact ⟨k, h, (bit_one c a _).mpr ⟨k, j, h, hbit, rfl⟩⟩

end PC2D1.FND04.ParityDiagonal
