import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmittedIterates
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PABase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.DefinableExpansion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FullSecondOrder
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.OmittedIterates
open PC2D1.FND04 Arithmetic FullSecondOrder DefinableExpansion HilbertSyntax Function
open private qSat indSat zeroSat from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.DefinableExpansion
attribute [local instance] reduct
set_option maxHeartbeats 1500000

private theorem closure {D : Type} [(lang [1]).Structure D] [Nonempty D] (a : Fm [1]) :
    (∀ v : ℕ → D, (close a).val.toFOL.Realize v) ↔ ∀ v : ℕ → D, a.toFOL.Realize v := by
  suffices ∀ l : List ℕ, (∀ v : ℕ → D, (allBlock l a).toFOL.Realize v) ↔
      ∀ v : ℕ → D, a.toFOL.Realize v from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    refine Iff.trans ?_ ih
    change (∀ (v : ℕ → D) m, (allBlock l a).toFOL.Realize (update v i m)) ↔ _
    exact ⟨fun h v => by simpa only [update_eq_self] using h v (v i), fun h _ _ => h _⟩

@[instance_reducible] private def singletonModel (k : ℕ) : (lang [1]).Structure ℕ :=
  standardExpansion [1] (fun _ t => ∀ i, t i = k)

private theorem standardPAX (k : ℕ) :
    letI := singletonModel k
    SatisfiesPAX ℕ := by
  let := singletonModel k
  intro s hs
  rcases hs with hs | ⟨x,a,_,rfl⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    apply (closure a).mpr
    intro v
    have he : (qBodies [1]).map (fun p => p.toFOL.Realize v) =
        (qBodies []).map (fun p => p.toFOL.Realize v) := by
      simp only [qBodies,List.map_cons,List.map_nil,Formula.ex,Formula.toFOL,
        FOL.Formula.neg,FOL.Formula.Realize,zeroSat,succ,mul,add,
        FirstOrder.Language.Term.realize,apply_ite]
      rfl
    have hm := List.mem_map_of_mem (f := fun p : Fm [1] => p.toFOL.Realize v) ha
    rw [he] at hm
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hm
    rw [← eq]
    let := standard
    exact (PABase.closure p).mp (PABase.standardPA _ (Or.inl (List.mem_map_of_mem hp))) v
  · apply (closure _).mpr
    intro v
    simp only [Formula.conj, Formula.toFOL, FOL.Formula.neg, FOL.Formula.Realize,
      Formula.toFOL_inst, FOL.SubProof.satInst, update_idem, zeroSat, succ,
      FirstOrder.Language.Term.realize, update_self]
    intro h n
    by_contra hn
    apply h
    intro base step
    apply hn
    clear hn
    induction n with
    | zero => exact base
    | succ n ih => exact step n ih

private def witnessAx : Sentence (lang [1]) := close (.ex 0 (X (.var 0)))
private def excludeAx (n : ℕ) : Sentence (lang [1]) := close (.neg (X (numeral n)))
private def fragment (k : ℕ) : Theory (lang [1]) :=
  {s | s ∈ PAX ∨ s = witnessAx ∨ ∃ n < k, s = excludeAx n}

private theorem fragmentSat (k : ℕ) :
    letI := singletonModel k
    Hilbert.Models (fragment k) ℕ := by
  let := singletonModel k
  rintro s (hs | rfl | ⟨n,hn,rfl⟩)
  · exact standardPAX k s hs
  · apply (closure _).mpr
    intro v h
    apply h k
    change ∀ _ : Fin 1, update v 0 k 0 = k
    simp
  · apply (closure _).mpr
    intro v h
    have en : (numeral n (P := [1])).realize v = n := by
      clear h hn
      induction n with
      | zero => rw [numeral, zeroSat]; rfl
      | succ n ih => exact congrArg Nat.succ ih
    exact hn.ne (en.symm.trans (h 0))

private def theory : Theory (lang [1]) := {s | ∃ k, s ∈ fragment k}

private theorem monoFrag {i j : ℕ} (h : i ≤ j) : fragment i ⊆ fragment j := by
  rintro s (hs | hs | ⟨n,hn,he⟩)
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr ⟨n,lt_of_lt_of_le hn h,he⟩)

-- A proof uses only a bounded initial segment of the exclusions.
private theorem bounded {a : Fm [1]} (d : HilbertTree theory a) :
    ∃ k, Derives (fragment k) a := by
  induction d with
  | premise s hs =>
    obtain ⟨k,hk⟩ := hs
    exact ⟨k,⟨.premise s hk⟩⟩
  | taut p f h => exact ⟨0,⟨.taut p f h⟩⟩
  | inst x a t b h => exact ⟨0,⟨.inst x a t b h⟩⟩
  | dist x a b h => exact ⟨0,⟨.dist x a b h⟩⟩
  | refl t => exact ⟨0,⟨.refl t⟩⟩
  | replace x a s t b c hs ht => exact ⟨0,⟨.replace x a s t b c hs ht⟩⟩
  | mp _ _ ih jh =>
    obtain ⟨i,p⟩ := ih
    obtain ⟨j,q⟩ := jh
    obtain ⟨u⟩ := Hilbert.weaken p (monoFrag (le_max_left i j))
    obtain ⟨v⟩ := Hilbert.weaken q (monoFrag (le_max_right i j))
    exact ⟨max i j,⟨.mp u v⟩⟩
  | gen x _ ih =>
    obtain ⟨i,⟨p⟩⟩ := ih
    exact ⟨i,⟨.gen x p⟩⟩

private theorem modelExists :
    ∃ (D : Type) (J : (lang [1]).Structure D) (h : Nonempty D),
      @Hilbert.Models _ theory D J h := by
  by_contra hn
  have d := (Hilbert.complete theory (close (.neg (.equal zero zero)))).mpr
    (fun D J h hm => (hn ⟨D,J,h,hm⟩).elim)
  obtain ⟨p⟩ := d
  obtain ⟨k,q⟩ := bounded p
  let := singletonModel k
  exact (closure (.neg (.equal zero zero))).mp
    (Hilbert.sound q ℕ (fragmentSat k)) (fun _ => 0) rfl

section
variable {D : Type} [(lang [1]).Structure D] [Nonempty D]

private theorem outside (H : Hilbert.Models theory D) :
    ∃ b : D, b ∉ Set.range (iter (D := D)) := by
  let v : ℕ → D := fun _ => Z
  have hx := (closure (.ex 0 (X (.var 0)))).mp
    (H witnessAx ⟨0,Or.inr (Or.inl rfl)⟩) v
  by_contra hn
  apply hx
  intro b hb
  have hmem : b ∈ Set.range (iter (D := D)) := by
    by_contra h
    exact hn ⟨b,h⟩
  obtain ⟨n,rfl⟩ := hmem
  have he := (closure (.neg (X (numeral n)))).mp
    (H (excludeAx n) ⟨n+1,Or.inr (Or.inr ⟨n,Nat.lt_succ_self _,rfl⟩)⟩) v
  have en : (numeral n (P := [1])).realize v = iter n := by
    clear hb he
    induction n with
    | zero => rw [numeral,zeroSat]; rfl
    | succ n ih => rw [iterS]; exact congrArg S ih
  apply he
  simp only [X, Formula.toFOL, FOL.Formula.Realize, en,
    FirstOrder.Language.Term.realize_var, update_self] at hb ⊢
  exact hb

private theorem inductionSets (H : SatisfiesPAX D) (U : Set D) (hu : U ∈ sets D)
    (hz : Z ∈ U) (hs : ∀ x, x ∈ U → S x ∈ U) : ∀ x, x ∈ U := by
  apply indSat H ⟨U,hu⟩ (fun _ => Z)
  · rw [evZ]
    exact hz
  · intro x hx
    rw [evS, FirstOrder.Language.Term.realize_var, update_self]
    exact hs x hx

private theorem restrictedB (H : SatisfiesPAX D) (v : ℕ → D) (e : Env D) :
    restricted (sets D) B v e := by
  have h (x y : D) := fun a ha => qSat H a ha (update (update v 0 x) 1 y)
  simp only [qBodies, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, Formula.toFOL, FOL.Formula.neg, FOL.Formula.Realize, evZ, evA, evM, evS,
    FirstOrder.Language.Term.realize_var, update_self, update_of_ne (show (0:ℕ) ≠ 1 by decide)] at h
  simp only [B, inductionSO, restricted, Formula.toFOL, FOL.Formula.neg,
    FOL.Formula.Realize, evZ, evA, evM, evS, FirstOrder.Language.Term.realize_var,
    update_self, update_of_ne (show (0:ℕ) ≠ 1 by decide)]
  refine ⟨fun x y => (h x y).2.1, fun x => (h x x).1, fun x => (h x x).2.2.2.1,
    fun x y => (h x y).2.2.2.2.1, fun x => (h x x).2.2.2.2.2.1,
    fun x y => (h x y).2.2.2.2.2.2, ?_⟩
  intro R hr hp
  exact inductionSets H _ (hr trivial) hp.1 hp.2
end

theorem omission : Expected.omission := by
  obtain ⟨D,J,hd,H⟩ := modelExists
  have hp : SatisfiesPAX D := fun s hs => H s ⟨0,Or.inl hs⟩
  obtain ⟨b,hb⟩ := outside H
  obtain ⟨hx,ha⟩ := expansion D hp
  let I := Set.range (iter (D := D))
  have hz : Z ∈ I := ⟨0,rfl⟩
  have hs : Set.MapsTo S I I := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,iterS n⟩
  refine ⟨D,hd,reduct D,sets D,⟨⟨_,hx⟩⟩,b,ha,restrictedB hp,hz,hs,hb,?_,?_⟩
  · intro hi
    exact hb (inductionSets hp I hi hz (fun _ h => hs h) b)
  · intro v e h
    exact hb ((categorical D v e h).1.2 b)

end PC2D1.FND05.OmittedIterates
