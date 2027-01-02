import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniformFamily
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_06

namespace PC2D1.FND05.C01_07
open FND04.PairData FND04.Pair

theorem indices : UniformFamily.Spec.indices := UniformFamily.indices
theorem translation : UniformFamily.Spec.translation := UniformFamily.translation
theorem selfReference : UniformFamily.Spec.selfReference := UniformFamily.selfReference

theorem registerTranslations : Spec.registerTranslations := by
  intro ψ hψ
  obtain ⟨t, ht, ht'⟩ := translation hψ C01_06.acceptable
  obtain ⟨u, hu, hu'⟩ := translation C01_06.acceptable hψ
  exact ⟨t, u, ht, hu, fun e => funext (ht' e), fun e => funext (hu' e)⟩

private theorem slotList {k : ℕ → ℕ} {s : ℕ → ℕ → ℕ}
    (hk : Computable k) (hs : Computable₂ s) :
    Computable₂ (fun a i => (List.range (k a)).map (s i)) := by
  have step : Computable₂ (fun q : ℕ × ℕ => fun r : ℕ × List ℕ =>
      r.2 ++ [s q.2 r.1]) :=
    Computable.list_concat.comp (Computable.snd.comp .snd) (hs.comp (Computable.snd.comp .fst) (Computable.fst.comp .snd))
  apply (Computable.nat_rec (hk.comp (Computable.fst (β := ℕ)))
    (.const ([] : List ℕ)) step).of_eq
  intro q
  change _ = (List.range (k q.1)).map (s q.2)
  induction k q.1 with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

theorem simultaneous : Spec.simultaneous := by
  intro ψ hψ k hk G hG
  obtain ⟨s, hs, he⟩ := hψ.2.2
  let L := fun a i => (List.range (k a)).map (s i)
  have hL : Computable₂ L := slotList hk hs
  let F := fun a i y => G a (fstT y) (L a i) (sndT y)
  have hF : Partrec (fun q : ℕ × ℕ × ℕ => F q.1 q.2.1 q.2.2) :=
    hG.comp (Computable.fst.pair
      ((fstT_pr.to_comp.comp (Computable.snd.comp .snd)).pair
        ((hL.comp .fst (Computable.fst.comp .snd)).pair (sndT_pr.to_comp.comp (Computable.snd.comp .snd)))))
  obtain ⟨p, hp, ep⟩ := selfReference hψ F hF
  refine ⟨fun a => L a (p a), hL.comp .id hp, ?_, ?_, ?_⟩
  · intro a
    simp [L]
  · intro a ha
    simp [L, ha]
  intro a j hj x
  have entry : (L a (p a))[j]?.getD 0 = s (p a) j := by
    have hj' : j < (L a (p a)).length := by simpa [L] using hj
    rw [List.getElem?_eq_getElem hj']
    simp [L]
  rw [entry, he, ep]
  simp only [F, (projections j x).1, (projections j x).2]

theorem fixedPoint : Spec.fixedPoint := by
  intro ψ hψ f hf
  obtain ⟨p, _, ep⟩ := selfReference hψ (fun _ i x => ψ (f i) x)
    (hψ.2.1.comp (hf.comp (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  exact ⟨p 0, funext (ep 0)⟩

theorem successor : Spec.successor := by
  intro ψ hψ
  obtain ⟨i, hi⟩ := fixedPoint hψ Nat.succ Computable.succ
  exact ⟨i, Nat.ne_of_lt (Nat.lt_succ_self i), hi⟩

end PC2D1.FND05.C01_07
