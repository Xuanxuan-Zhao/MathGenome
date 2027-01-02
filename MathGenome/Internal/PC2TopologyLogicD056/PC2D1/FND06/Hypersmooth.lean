import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hypersmooth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_03

namespace PC2D1.FND06.Hypersmooth
open C04_01 Set
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem selectors (E : Setoid X) (hc : ∀ x, {y | E.r x y}.Countable)
    (R : ℕ → Setoid X) (hm : Monotone R)
    (hb : ∀ n, MeasurableSet {p : X × X | (R n).r p.1 p.2})
    (hs : ∀ n, Smooth (R n)) (hu : ∀ x y, E.r x y ↔ ∃ n, (R n).r x y) :
    ∃ r : ℕ → X → X, (∀ x, r 0 x = x) ∧ (∀ n, Measurable (r n)) ∧
      (∀ n x, E.r (r n x) x) ∧
      (∀ n x y, r n x = r n y → r (n+1) x = r (n+1) y) ∧
      ∀ x y, E.r x y ↔ ∃ n, r n x = r n y := by
  have hc' (n : ℕ) (x : X) : {y | (R n).r x y}.Countable :=
    (hc x).mono fun y h => (hu x y).mpr ⟨n,h⟩
  choose s hmeas hconst hrep using fun n =>
    (C04_02.representatives (R n) (hb n) (hc' n)).2.mp (hs n)
  have back (n) (x y) (h : s n x = s n y) : (R n).r x y := by
    apply (R n).iseqv.trans ((R n).iseqv.symm (hrep n x))
    rw [h]
    exact hrep n y
  let r : ℕ → X → X := fun n => Nat.casesOn n id s
  refine ⟨r,fun _ => rfl,?_,?_,?_,?_⟩
  · rintro (_|n)
    · exact measurable_id
    · exact hmeas n
  · rintro (_|n) x
    · exact E.iseqv.refl x
    · exact (hu _ _).mpr ⟨n,hrep n x⟩
  · rintro (_|n) x y h
    · exact congrArg (s 0) (show x = y from h)
    · exact hconst (n+1) x y (Setoid.le_def.mp (hm (Nat.le_succ n)) (back n x y h))
  · intro x y
    constructor
    · intro h
      obtain ⟨n,hn⟩ := (hu x y).mp h
      exact ⟨n+1,hconst n x y hn⟩
    · rintro ⟨(_|n),h⟩
      · exact (show x = y from h) ▸ E.iseqv.refl x
      · exact (hu x y).mpr ⟨n,back n x y h⟩

-- Use the first graph index in the enumeration of the whole E-class.
-- Unused indices between representatives do not affect the block bound.
private theorem indices (E : Setoid X)
    (hb : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hc : ∀ x, {y | E.r x y}.Countable)
    (r : ℕ → X → X) (hr : ∀ n, Measurable (r n))
    (he : ∀ n x, E.r (r n x) x)
    (step : ∀ n x y, r n x = r n y → r (n+1) x = r (n+1) y) :
    ∃ p : ℕ → X → ℕ, (∀ i, Measurable (p i)) ∧
      (∀ i x y, r i x = r i y → p i x = p i y) ∧
      ∀ i x y, r (i+1) x = r (i+1) y → p i x = p i y → r i x = r i y := by
  classical
  obtain ⟨D,G,_,hg,hu,hsub,hcov,_⟩ :=
    RetainedPoints.retained {z : X × X | E.r z.1 z.2} hb hc
  have avail (i : ℕ) (x : X) : ∃ j, (r (i+1) x,j,r i x) ∈ G :=
    hcov _ _ (E.iseqv.trans (he (i+1) x) (E.iseqv.symm (he i x)))
  let p := fun i x => Nat.find (avail i x)
  have hit (i x) : (r (i+1) x,p i x,r i x) ∈ G := Nat.find_spec (avail i x)
  refine ⟨p,?_,?_,?_⟩
  · intro i
    exact measurable_find (avail i) fun j =>
      hg.preimage ((hr (i+1)).prodMk (measurable_const.prodMk (hr i)))
  · intro i x y h
    apply Nat.find_congr'
    intro j
    rw [step i x y h,h]
  · intro i x y h e
    have hx := hit i x
    rw [h,e] at hx
    exact ((hu _ _).mp (hsub _ _ _ hx).1).unique hx (hit i y)

private def blocks (r : ℕ → X → X) (p : ℕ → X → ℕ) (n : ℕ) : Setoid X where
  r x y := r n x = r n y ∧ ∀ i : Fin n, p i x / 2^n = p i y / 2^n
  iseqv := ⟨fun _ => ⟨rfl,fun _ => rfl⟩,
    fun h => ⟨h.1.symm,fun i => (h.2 i).symm⟩,
    fun h g => ⟨h.1.trans g.1,fun i => (h.2 i).trans (g.2 i)⟩⟩

private theorem blocks_borel (r : ℕ → X → X) (p : ℕ → X → ℕ)
    (hr : ∀ n, Measurable (r n)) (hp : ∀ n, Measurable (p n)) (n : ℕ) :
    MeasurableSet {z : X × X | (blocks r p n).r z.1 z.2} := by
  let q := fun (i : Fin n) (x : X) => p i x / 2^n
  have hq (i : Fin n) : Measurable (q i) :=
    (measurable_of_countable (fun a : ℕ => a / 2^n)).comp (hp i)
  have eq : {z : X × X | (blocks r p n).r z.1 z.2} =
      {z : X × X | r n z.1 = r n z.2} ∩ ⋂ i : Fin n, {z : X × X | q i z.1 = q i z.2} := by
    ext z
    rw [mem_inter_iff, mem_iInter]
    rfl
  rw [eq]
  exact (measurableSet_eq_fun ((hr n).comp measurable_fst) ((hr n).comp measurable_snd)).inter
    (MeasurableSet.iInter fun i =>
      measurableSet_eq_fun ((hq i).comp measurable_fst) ((hq i).comp measurable_snd))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem blocks_finite (r : ℕ → X → X) (p : ℕ → X → ℕ)
    (zero : ∀ x, r 0 x = x)
    (decode : ∀ i x y, r (i+1) x = r (i+1) y → p i x = p i y → r i x = r i y)
    (n : ℕ) (x : X) : {y | (blocks r p n).r x y}.Finite := by
  have recover (a b : X) (k : ℕ) (h : r k a = r k b)
      (e : ∀ i < k, p i a = p i b) : a = b := by
    induction k with
    | zero => simpa only [zero] using h
    | succ k ih =>
      exact ih (decode k a b h (e k (Nat.lt_succ_self k)))
        (fun i hi => e i (Nat.lt_succ_of_lt hi))
  let S := {y | (blocks r p n).r x y}
  let code (y : S) (i : Fin n) : Fin (2^n) :=
    ⟨p i y.val % 2^n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  apply finite_coe_iff.mp
  apply Finite.of_injective code
  intro a b hab
  have h := (blocks r p n).iseqv.trans ((blocks r p n).iseqv.symm a.property) b.property
  apply Subtype.ext
  apply recover a.val b.val n h.1
  intro i hi
  have hm : p i a.val % 2^n = p i b.val % 2^n :=
    congrArg Fin.val (congrFun hab ⟨i,hi⟩)
  have hd : p i a.val / 2^n = p i b.val / 2^n := h.2 ⟨i,hi⟩
  exact (Nat.mod_add_div _ (2^n)).symm.trans
    ((congrArg₂ Nat.add hm (congrArg (fun z => 2^n * z) hd)).trans (Nat.mod_add_div _ _))

theorem hyperfinite_of_hypersmooth : Expected.hyperfinite_of_hypersmooth.{u} := by
  intro X _ _ E hb hc h
  obtain ⟨R,hm,hbR,hs,hu⟩ := h
  obtain ⟨r,zero,hr,he,step,union⟩ := selectors E hc R hm hbR hs hu
  obtain ⟨p,hp,hconst,decode⟩ := indices E hb hc r hr he step
  refine ⟨blocks r p,?_,blocks_borel r p hr hp,blocks_finite r p zero decode,?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    apply Setoid.le_def.mpr
    intro x y hxy
    refine ⟨step n x y hxy.1,?_⟩
    intro i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi|hi
    · have e : p i x / 2^n = p i y / 2^n := hxy.2 ⟨i.val,hi⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]
    · rw [hi,hconst n x y hxy.1]
  · intro x y
    rw [union x y]
    constructor
    · rintro ⟨k,hk⟩
      have later (i : ℕ) (hi : k ≤ i) : r i x = r i y := by
        induction hi with
        | refl => exact hk
        | step _ ih => exact step _ x y ih
      let bound (z : X) := (Finset.range k).sup (fun i => p i z)
      let n := max k (max (bound x) (bound y))
      have small (z : X) (hz : bound z ≤ n) (i : ℕ) (hi : i < k) :
          p i z / 2^n = 0 := by
        have le : p i z ≤ bound z := Finset.le_sup (f := fun j => p j z)
          (Finset.mem_range.mpr hi)
        exact Nat.div_eq_of_lt (lt_of_le_of_lt (le.trans hz) Nat.lt_two_pow_self)
      refine ⟨n,later n (le_max_left _ _),?_⟩
      intro i
      rcases lt_or_ge i.val k with hi|hi
      · exact (small x ((le_max_left _ _).trans (le_max_right _ _)) i hi).trans
          (small y ((le_max_right _ _).trans (le_max_right _ _)) i hi).symm
      · rw [hconst i x y (later i hi)]
    · rintro ⟨n,hn⟩
      exact ⟨n,hn.1⟩

end PC2D1.FND06.Hypersmooth
