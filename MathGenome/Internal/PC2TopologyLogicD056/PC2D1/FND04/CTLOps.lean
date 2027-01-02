import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CTLOps

namespace PC2D1.FND04.CTLOps
open Modal Paths
universe u

private theorem pathIn (F : Frame) (S : Set F.W)
    (step : ∀ x ∈ S, ∃ y, F.R x y ∧ y ∈ S) (x : F.W) (hx : x ∈ S) :
    x ∈ SomePath F (AlwaysOn S) := by
  have h : ∀ a : S, ∃ b : S, F.R a b := by
    intro a
    obtain ⟨y, e, hy⟩ := step a a.property
    exact ⟨⟨y, hy⟩, e⟩
  let p : ℕ → S := Nat.rec ⟨x, hx⟩ (fun _ a => (h a).choose)
  exact ⟨fun i => (p i).val, ⟨rfl, fun i => (h (p i)).choose_spec⟩,
    fun i => (p i).property⟩

private theorem existsPathFrom (F : Frame) (hs : Serial F) (x : F.W) :
    ∃ π, FromState F x π := by
  have h : ∀ a ∈ (Set.univ : Set F.W), ∃ b, F.R a b ∧ b ∈ Set.univ := by
    intro a _
    exact ⟨(hs a).choose, (hs a).choose_spec, trivial⟩
  obtain ⟨π, hp, _⟩ := pathIn F _ h x trivial
  exact ⟨π, hp⟩

private def prepend {W : Type*} (x : W) (π : ℕ → W) : ℕ → W
  | 0 => x
  | i+1 => π i

private theorem prependPath {F : Frame} {x y : F.W} {π : ℕ → F.W}
    (e : F.R x y) (hp : FromState F y π) : FromState F x (prepend x π) := by
  refine ⟨rfl, ?_⟩
  rintro (_ | i)
  · exact show F.R x (π 0) from hp.1.symm ▸ e
  · exact hp.2 i

theorem extendPath :
  ∀ (F : Frame.{u}), Serial F → ∀ (a : ℕ → F.W) (n : ℕ),
    (∀ i, i < n → F.R (a i) (a (i+1))) →
      ∃ π, FromState F (a 0) π ∧ ∀ i, i ≤ n → π i = a i := by
  intro F hs a n
  induction n generalizing a with
  | zero =>
    intro _
    obtain ⟨π, hp⟩ := existsPathFrom F hs (a 0)
    exact ⟨π, hp, fun i hi => Nat.eq_zero_of_le_zero hi ▸ hp.1⟩
  | succ n ih =>
    intro h
    obtain ⟨π, hp, ha⟩ := ih (fun i => a (i+1))
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    refine ⟨prepend (a 0) π, prependPath (h 0 (Nat.zero_lt_succ n)) hp, ?_⟩
    rintro (_ | i) hi
    · rfl
    · exact ha i (Nat.le_of_succ_le_succ hi)

theorem untilNow :
  ∀ (F : Frame.{u}), Serial F → ∀ (P Q : Set F.W),
    Q ⊆ SomePath F (UntilOn P Q) ∩ EveryPath F (UntilOn P Q) := by
  intro F hs P Q x hx
  have h : x ∈ EveryPath F (UntilOn P Q) := by
    intro π hp
    exact ⟨0, hp.1.symm ▸ hx, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  obtain ⟨π, hp⟩ := existsPathFrom F hs x
  exact ⟨⟨π, hp, h π hp⟩, h⟩

theorem exNext :
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W, SomePath F (NextOn P) = pre F P := by
  intro F hs P
  apply Set.ext
  intro x
  constructor
  · rintro ⟨π, ⟨rfl, h⟩, p⟩
    exact ⟨π 1, h 0, p⟩
  · rintro ⟨y, e, p⟩
    obtain ⟨π, hp⟩ := existsPathFrom F hs y
    exact ⟨_, prependPath e hp, show π 0 ∈ P from hp.1.symm ▸ p⟩

theorem allNext :
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W,
    EveryPath F (NextOn P) = {x | ∀ y, F.R x y → y ∈ P} := by
  intro F hs P
  apply Set.ext
  intro x
  constructor
  · intro h y e
    obtain ⟨π, hp⟩ := existsPathFrom F hs y
    rw [← hp.1]
    exact h _ (prependPath e hp)
  · rintro h π ⟨rfl, hp⟩
    exact h _ (hp 0)

theorem exUntil :
  ∀ (F : Frame.{u}), Serial F → ∀ P Q : Set F.W,
    SomePath F (UntilOn P Q) = (untilOp F P Q).lfp := by
  intro F hs P Q
  let f := untilOp F P Q
  apply le_antisymm
  · have close : f f.lfp ≤ f.lfp := f.map_lfp.le
    rintro x ⟨π, ⟨rfl, hp⟩, j, q, p⟩
    change π 0 ∈ f.lfp
    induction j generalizing π with
    | zero => exact close (Or.inl q)
    | succ j ih =>
      have t := ih (fun i => π (i+1)) (fun i => hp (i+1)) q
        (fun k hk => p (k+1) (Nat.succ_lt_succ hk))
      exact close (Or.inr ⟨p 0 (Nat.zero_lt_succ j), π 1, hp 0, t⟩)
  · apply f.lfp_le
    rintro x (q | ⟨p, y, e, π, hp, j, q, ps⟩)
    · exact (untilNow F hs P Q q).1
    · refine ⟨_, prependPath e hp, j+1, q, ?_⟩
      rintro (_ | k) hk
      · exact p
      · exact ps k (Nat.lt_of_succ_lt_succ hk)

theorem exAlways :
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W,
    SomePath F (AlwaysOn P) = (alwaysOp F P).gfp := by
  intro F _ P
  let f := alwaysOp F P
  apply le_antisymm
  · apply f.le_gfp
    rintro x ⟨π, ⟨rfl, hp⟩, p⟩
    exact ⟨p 0, π 1, hp 0, (fun i => π (i+1)), ⟨rfl, fun i => hp (i+1)⟩,
      fun i => p (i+1)⟩
  · have h : f.gfp ≤ f f.gfp := f.map_gfp.ge
    intro x hx
    obtain ⟨π, hp, ps⟩ := pathIn F f.gfp (fun _ ha => (h ha).2) x hx
    exact ⟨π, hp, fun i => (h (ps i)).1⟩

private theorem failUntil {W : Type*} (P Q : Set W) (π : ℕ → W) :
    ¬ UntilOn P Q π ↔ AlwaysOn Qᶜ π ∨ UntilOn Qᶜ (Pᶜ ∩ Qᶜ) π := by
  classical
  constructor
  · intro h
    by_cases hit : ∃ i, π i ∈ Q
    · right
      have bad : ¬ ∀ k, k < Nat.find hit → π k ∈ P :=
        fun p => h ⟨_, Nat.find_spec hit, p⟩
      obtain ⟨k, hk⟩ := not_forall.mp bad
      obtain ⟨lt, np⟩ := not_imp.mp hk
      exact ⟨k, ⟨np, Nat.find_min hit lt⟩, fun _ hi => Nat.find_min hit (hi.trans lt)⟩
    · exact Or.inl (fun i qi => hit ⟨i, qi⟩)
  · rintro (never | ⟨k, ⟨np, nq⟩, before⟩) ⟨j, q, p⟩
    · exact never j q
    · rcases lt_trichotomy j k with hj | rfl | hk
      · exact before j hj q
      · exact nq q
      · exact np (p k hk)

theorem complAllUntil :
  ∀ (F : Frame.{u}), Serial F → ∀ P Q : Set F.W,
    (EveryPath F (UntilOn P Q))ᶜ =
      SomePath F (AlwaysOn Qᶜ) ∪ SomePath F (UntilOn Qᶜ (Pᶜ ∩ Qᶜ)) := by
  intro F _ P Q
  apply Set.ext
  intro x
  constructor
  · intro h
    obtain ⟨π, bad⟩ := not_forall.mp (show ¬ ∀ π, FromState F x π → UntilOn P Q π from h)
    obtain ⟨hp, hu⟩ := not_imp.mp bad
    exact ((failUntil P Q π).mp hu).imp (fun a => ⟨π, hp, a⟩) (fun a => ⟨π, hp, a⟩)
  · rintro (⟨π, hp, a⟩ | ⟨π, hp, a⟩) h
    · exact (failUntil P Q π).mpr (.inl a) (h π hp)
    · exact (failUntil P Q π).mpr (.inr a) (h π hp)

theorem complAllAlways :
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W,
    (EveryPath F (AlwaysOn P))ᶜ = SomePath F (UntilOn Set.univ Pᶜ) := by
  intro F _ P
  apply Set.ext
  intro x
  constructor
  · intro h
    obtain ⟨π, bad⟩ := not_forall.mp (show ¬ ∀ π, FromState F x π → AlwaysOn P π from h)
    obtain ⟨hp, ha⟩ := not_imp.mp bad
    obtain ⟨j, hj⟩ := not_forall.mp ha
    exact ⟨π, hp, j, hj, fun _ _ => trivial⟩
  · rintro ⟨π, hp, j, hj, _⟩ h
    exact hj (h π hp j)

end PC2D1.FND04.CTLOps
