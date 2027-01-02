import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_09

namespace PC2D1.FND06.D03_05
open FND05 Lightface C05_01 C05_02

/-- Every choice equals the proposed integer. This analytic test also
holds on empty sections, so its use as a graph requires totality. -/
theorem allChoicesEqual {m r : ℕ} {z : Base} {Q : Lightface.Relation (m+1) r}
    (h : Pi11 z Q) :
    Sigma11 (m := m+1) (r := r) z (fun b y =>
      ∀ j, ¬ Q (Fin.cons j (Fin.tail b)) y ∨ j = b 0) := by
  have he : Sigma11 (m := m+2) (r := r) z (fun b _ => b 0 = Fin.tail b 0) := by
    refine ⟨fun b _ => b 0 = Fin.tail b 0, ?_, fun b y => by simp⟩
    apply testArith
    obtain ⟨j,p⟩ := C.splitNum (a := fun b : Numbers (m+2) × Reals (r+1) => b.1) (C.input (ctx z (m+2) (r+1)))
    exact eqTest j (C.splitNum (a := fun b : Numbers (m+2) × Reals (r+1) => Fin.tail b.1) p).1
  have hn : Sigma11 (m := m+2) (r := r) z (fun b y =>
      ¬ Q (Fin.cons (b 0) (Fin.tail (Fin.tail b))) y) := by
    apply mapSigma (P := fun b y => ¬ Q b y) h
      (fun (b : Numbers (m+2)) (_ : Reals r) =>
        Fin.cons (b 0) (Fin.tail (Fin.tail b))) (fun _ y => y)
    · obtain ⟨j,p⟩ := C.splitNum (a := fun b : Numbers (m+2) × Reals r => b.1) (C.input (ctx z (m+2) r))
      exact C.cons (a := fun b : Numbers (m+2) × Reals r => Fin.tail (Fin.tail b.1)) j
        (C.splitNum (a := fun b : Numbers (m+2) × Reals r => Fin.tail b.1) p).2
    · exact combine (x := fun b : Numbers (m+2) × Reals r => b.2) (parts z (m+2) r)
  simpa only [Fin.cons_zero, Fin.tail_cons] using
    (sigmaNum (C05_01.finite z _ _ hn he).2).2

theorem selection : Expected.selection := by
  intro X m r z a c P hp
  obtain ⟨S, hs, e⟩ := hp
  let R : Lightface.Relation (m+1) r := fun b y => ¬ S b y
  have hr : Pi11 z R := sigmaEq hs (fun _ _ => not_not.symm)
  have agree (x n) : R (Fin.cons n (a x)) (c x) ↔ P x n :=
    (not_congr (e x n).symm).trans not_not
  obtain ⟨T, ht, sub, sel⟩ := C05_09.selection z R hr
  let Q := fun x n => T (Fin.cons n (a x)) (c x)
  have unique (x) (h : ∃ n, P x n) : ∃! n, Q x n := by
    obtain ⟨n, hn⟩ := h
    exact sel (a x) (c x) ⟨n, (agree x n).2 hn⟩
  refine ⟨Q, ⟨_, ht, fun _ _ => Iff.rfl⟩,
    fun x n h => (agree x n).1 (sub _ _ h), unique, ?_⟩
  intro total
  refine ⟨_, allChoicesEqual ht, ?_⟩
  intro x n
  simp only [Fin.tail_cons, Fin.cons_zero]
  obtain ⟨k, hk, hu⟩ := unique x (total x)
  constructor
  · intro hn j
    exact or_iff_not_imp_left.mpr fun hj => (hu j (not_not.mp hj)).trans (hu n hn).symm
  · intro h
    exact (h k |>.resolve_left (not_not.mpr hk)) ▸ hk

end PC2D1.FND06.D03_05
