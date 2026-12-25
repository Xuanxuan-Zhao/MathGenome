import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComparisonPages

namespace JointGeometry.ComparisonPages

universe u v

open Function

variable {k : Type u} [Field k] {E F : Pages.{u,v} k} (f : Comparison E F)

private def onCycles (r : ℕ) (p q : ℤ) (x : E.Cycles r p q) : F.Cycles r p q :=
  ⟨f.app r p q x.val, by
    change F.outgoing r p q (f.app r p q x.val) = 0
    rw [f.comm, LinearMap.mem_ker.mp x.property, map_zero]⟩

private theorem next_onCycles (r : ℕ) (p q : ℤ) (x : E.Cycles r p q) :
    F.next r p q (onCycles f r p q x) = f.app (r+1) p q (E.next r p q x) :=
  f.next_comm r p q x _ rfl

private theorem cycles_surjective (r : ℕ) (p q : ℤ)
    (h : Surjective (f.app r p q))
    (hout : Injective (f.app r (p + length r) (q + 1 - length r))) :
    Surjective (onCycles f r p q) := by
  intro y
  obtain ⟨x, hx⟩ := h y.val
  have hcycle : E.outgoing r p q x = 0 := hout <| by
    rw [map_zero, ← f.comm, hx]
    exact LinearMap.mem_ker.mp y.property
  exact ⟨⟨x, hcycle⟩, Subtype.ext hx⟩

private theorem next_surjective_of_cycles (r : ℕ) (p q : ℤ)
    (h : Surjective (onCycles f r p q)) : Surjective (f.app (r+1) p q) := by
  intro z
  obtain ⟨y, rfl⟩ := F.next_surjective r p q z
  obtain ⟨x, rfl⟩ := h y
  exact ⟨E.next r p q x, (next_onCycles f r p q x).symm⟩

private theorem next_injective (r : ℕ) (p q : ℤ)
    (h : Injective (f.app r p q))
    (hin : Surjective (f.app r (p - length r) (q - 1 + length r))) :
    Injective (f.app (r+1) p q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x, rfl⟩ := E.next_surjective r p q z
  obtain ⟨y, hy⟩ := (F.next_eq_zero r p q (onCycles f r p q x)).mp
    ((next_onCycles f r p q x).trans hz)
  obtain ⟨w, rfl⟩ := hin y
  apply (E.next_eq_zero r p q x).mpr
  refine ⟨w, h ?_⟩
  change f.app r p q (E.incoming r p q w) = f.app r p q x.val
  rw [← f.comm]
  exact hy

private theorem cycles_surjective_of_next (r : ℕ) (p q : ℤ)
    (h : Surjective (f.app (r+1) p q))
    (hin : Surjective (f.app r (p - length r) (q - 1 + length r))) :
    Surjective (onCycles f r p q) := by
  intro y
  obtain ⟨z, hz⟩ := h (F.next r p q y)
  obtain ⟨x, rfl⟩ := E.next_surjective r p q z
  let diff := y - onCycles f r p q x
  have hd : F.next r p q diff = 0 := by
    simp [diff, next_onCycles, hz]
  obtain ⟨w, hw⟩ := (F.next_eq_zero r p q diff).mp hd
  obtain ⟨w', rfl⟩ := hin w
  let b : E.Cycles r p q := ⟨E.incoming r p q w', E.boundary_is_cycle r p q w'⟩
  refine ⟨x + b, Subtype.ext ?_⟩
  change f.app r p q (x.val + E.incoming r p q w') = y.val
  rw [map_add, ← f.comm]
  change F.incoming r p q (f.app r _ _ w') = y.val - f.app r p q x.val at hw
  rw [hw, add_sub_cancel]

private theorem map_bijective_outside (r : ℕ) (p q : ℤ) (h : p < 0 ∨ q < 0) :
    Bijective (f.app r p q) := by
  refine ⟨?_, fun y => ⟨0, (F.zeroOutside r p q h).allEq _ y⟩⟩
  intro x y _
  exact (E.zeroOutside r p q h).allEq x y

private theorem outgoing_zero (G : Pages.{u,v} k) (r : ℕ) (p q : ℤ)
    (h : q + 1 - length r < 0) (x : G.term r p q) :
    G.outgoing r p q x = 0 :=
  (G.zeroOutside r _ _ (Or.inr h)).allEq _ _

private theorem app_surjective_of_cycles (r : ℕ) (p q : ℤ)
    (hout : q + 1 - length r < 0)
    (h : Surjective (onCycles f r p q)) : Surjective (f.app r p q) := by
  intro y
  obtain ⟨x, hx⟩ := h ⟨y, outgoing_zero F r p q hout y⟩
  exact ⟨x.val, congrArg Subtype.val hx⟩

/-- The stable-page hypothesis can be checked at one page per bidegree,
once both differentials leave the first quadrant. -/
theorem Comparison.limitIsomorphism_iff :
    f.LimitIsomorphism ↔
      ∀ p q : ℤ, ∃ s : ℕ, p < length s ∧ q + 1 < length s ∧
        Bijective (f.app s p q) := by
  constructor
  · intro h p q
    obtain ⟨s, hs⟩ := h p q
    refine ⟨s + p.toNat + q.toNat + 2, ?_, ?_, hs _ (by omega)⟩ <;>
      unfold length <;> omega
  · intro h p q
    obtain ⟨s, hp, hq, hs⟩ := h p q
    refine ⟨s, fun r hr => ?_⟩
    induction r, hr using Nat.le_induction with
    | base => exact hs
    | succ r hr ih =>
      have hin : p - length r < 0 := by unfold length at *; omega
      have hout : q + 1 - length r < 0 := by unfold length at *; omega
      exact ⟨next_injective f r p q ih.1
          (map_bijective_outside f r _ _ (Or.inl hin)).2,
        next_surjective_of_cycles f r p q (cycles_surjective f r p q ih.2
          (map_bijective_outside f r _ _ (Or.inr hout)).1)⟩

private theorem pageTwo_bijective (T : f.TensorDescription) (p q : ℤ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrow : Bijective (f.app 0 p 0)) (hcol : Bijective (f.app 0 0 q)) :
    Bijective (f.app 0 p q) := by
  let row := LinearEquiv.ofBijective (f.app 0 p 0) hrow
  let col := LinearEquiv.ofBijective (f.app 0 0 q) hcol
  let e := ((T.source p q hp hq).symm.trans
    (TensorProduct.congr row col)).trans (T.target p q hp hq)
  convert e.bijective using 1
  ext x
  obtain ⟨y, rfl⟩ := (T.source p q hp hq).surjective x
  change f.app 0 p q (T.source p q hp hq y) =
    T.target p q hp hq (TensorProduct.congr row col ((T.source p q hp hq).symm
      (T.source p q hp hq y)))
  rw [LinearEquiv.symm_apply_apply]
  exact T.comm p q hp hq y

/-- Forward induction on pages in the columns already controlled at page two. -/
private theorem forward (T : f.TensorDescription) (b : ℤ)
    (hrow : ∀ p, 0 ≤ p → p ≤ b → Bijective (f.app 0 p 0))
    (hcol : ∀ q, 0 ≤ q → Bijective (f.app 0 0 q)) (r : ℕ) :
    (∀ p q : ℤ, p ≤ b - (r : ℤ) - 1 → Bijective (f.app r p q)) ∧
    (∀ p q : ℤ, p ≤ b → Injective (f.app r p q)) := by
  induction r with
  | zero =>
    have h : ∀ p q : ℤ, p ≤ b → Bijective (f.app 0 p q) := by
      intro p q hp
      by_cases hn : p < 0 ∨ q < 0
      · exact map_bijective_outside f 0 p q hn
      · exact pageTwo_bijective f T p q (by omega) (by omega)
          (hrow p (by omega) hp) (hcol q (by omega))
    exact ⟨fun p q hp => h p q (by omega), fun p q hp => (h p q hp).1⟩
  | succ r ih =>
    have hin (p q : ℤ) (hp : p ≤ b) :
        Surjective (f.app r (p - length r) (q - 1 + length r)) :=
      (ih.1 _ _ (by unfold length; omega)).2
    have hinj (p q : ℤ) (hp : p ≤ b) : Injective (f.app (r+1) p q) :=
      next_injective f r p q (ih.2 p q hp) (hin p q hp)
    refine ⟨?_, hinj⟩
    intro p q hp
    refine ⟨hinj p q (by omega), next_surjective_of_cycles f r p q ?_⟩
    exact cycles_surjective f r p q (ih.1 p q (by omega)).2
      (ih.2 _ _ (by unfold length; omega))

/-- Above the page supporting the outgoing differential, lift incoming
boundaries and descend from the stable page to obtain cycle surjectivity. -/
private theorem descend_cycles (hlim : f.LimitIsomorphism) (b : ℤ)
    (hiso : ∀ (s : ℕ) (p q : ℤ), p ≤ b - (s : ℤ) - 1 → Bijective (f.app s p q))
    (r : ℕ) :
    Surjective (onCycles f r (b + 1 - length r) (length r - 1)) := by
  let p := b + 1 - length r
  let q := length r - 1
  obtain ⟨s, hs⟩ := hlim p q
  let n := max s (r+1)
  have hout (j : ℕ) (hj : r < j) : q + 1 - length j < 0 := by
    dsimp [q, length]
    omega
  have ht : Surjective (onCycles f n p q) := by
    apply cycles_surjective f n p q (hs n (le_max_left _ _)).2
    exact (map_bijective_outside f n _ _ (Or.inr (hout n (by dsimp [n]; omega)))).1
  refine Nat.decreasingInduction'
    (P := fun j => Surjective (onCycles f j p q)) ?_ (by dsimp [n]; omega) ht
  intro j _ hj ih
  exact cycles_surjective_of_next f j p q
    (app_surjective_of_cycles f (j+1) p q (hout (j+1) (by omega)) ih)
    (hiso j _ _ (by dsimp [p, length]; omega)).2

private theorem descend_row (hlim : f.LimitIsomorphism) (b : ℤ)
    (hiso : ∀ (s : ℕ) (p q : ℤ), p ≤ b - (s : ℤ) - 1 → Bijective (f.app s p q)) :
    Bijective (f.app 0 (b+1) 0) := by
  let p := b+1
  obtain ⟨s, hs⟩ := hlim p 0
  refine Nat.decreasingInduction'
    (P := fun r => Bijective (f.app r p 0)) ?_ (Nat.zero_le s) (hs s le_rfl)
  intro r _ _ ih
  have hout : (0 : ℤ) + 1 - length r < 0 := by unfold length; omega
  have hin : Bijective (f.app r (p - length r) (0 - 1 + length r)) :=
    hiso r _ _ (by dsimp [p, length]; omega)
  refine ⟨?_, app_surjective_of_cycles f r p 0 hout
    (cycles_surjective_of_next f r p 0 ih.2 hin.2)⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  let c : E.Cycles r p 0 := ⟨x, outgoing_zero E r p 0 hout x⟩
  have hc : onCycles f r p 0 c = 0 := Subtype.ext hx
  have hz : E.next r p 0 c = 0 := ih.1 <| by
    rw [← next_onCycles, hc, map_zero, map_zero]
  obtain ⟨y, hy⟩ := (E.next_eq_zero r p 0 c).mp hz
  have hy' : F.incoming r p 0 (f.app r _ _ y) = 0 := by
    rw [f.comm, hy]
    exact hx
  have hd (G : Pages.{u,v} k) (z : G.term r (p - length r) (0 - 1 + length r)) :
      G.outgoing r (p - length r) (0 - 1 + length r) z = 0 ↔
        G.incoming r p 0 z = 0 := by
    have ha : p - length r + length r = p := by omega
    have hb : (0 : ℤ) - 1 + length r + 1 - length r = 0 := by omega
    unfold Pages.outgoing Pages.incoming
    rw [ha, hb]
  let y' : F.Cycles r (p - length r) (0 - 1 + length r) :=
    ⟨f.app r _ _ y, (hd F _).mpr hy'⟩
  have hcycles : Surjective (onCycles f r (p - length r) (0 - 1 + length r)) := by
    rw [show (0 : ℤ) - 1 + length r = length r - 1 by omega]
    exact descend_cycles f hlim b hiso r
  obtain ⟨z, hz'⟩ := hcycles y'
  have heq : z.val = y := hin.1 (congrArg Subtype.val hz')
  change E.incoming r p 0 y = x at hy
  rw [← hy, ← heq]
  exact (hd E z.val).mp (LinearMap.mem_ker.mp z.property)

/-- The stable comparison and page-two fiber comparison determine the
comparison on the page-two base row. -/
theorem baseRow : Specs.BaseRow.{u,v} := by
  intro k _ E F f T hcol hlim p hp
  have h (b : ℕ) : ∀ a : ℤ, 0 ≤ a → a ≤ (b : ℤ) → Bijective (f.app 0 a 0) := by
    induction b with
    | zero =>
      intro a ha hb
      have : a = 0 := by omega
      subst a
      exact hcol 0 le_rfl
    | succ b ih =>
      intro a ha hb
      by_cases hle : a ≤ (b : ℤ)
      · exact ih a ha hle
      · have : a = (b : ℤ) + 1 := by omega
        subst a
        exact descend_row f hlim b (fun s => (forward f T b ih hcol s).1)
  exact h p.toNat p hp (by omega)

end JointGeometry.ComparisonPages
