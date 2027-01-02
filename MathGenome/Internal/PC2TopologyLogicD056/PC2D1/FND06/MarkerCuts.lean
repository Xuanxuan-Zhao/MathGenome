import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MarkerCuts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hypersmooth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D02_05
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.MarkerCuts
open Set
open private measurableMany from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D02_05
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private def preferred (k j : ℤ) : Prop :=
  (j ≤ 0 → j ≤ k ∧ k ≤ 0) ∧ (0 < k → k ≤ j)

private def Pick (P : ℤ → Prop) (k : ℤ) : Prop :=
  P k ∧ ∀ j, P j → preferred k j

private theorem pick_exists (P : ℤ → Prop) (h : ∃ j, P j) : ∃ k, Pick P k := by
  by_cases b : ∃ j, P j ∧ j ≤ 0
  · obtain ⟨k,⟨hk,h0⟩,hm⟩ := Int.exists_greatest_of_bdd ⟨0,fun _ hj => hj.2⟩ b
    exact ⟨k,hk,fun j hj => ⟨fun e => ⟨hm j ⟨hj,e⟩,h0⟩,fun e => (e.not_ge h0).elim⟩⟩
  · have pos (j) (hj : P j) : 0 < j := lt_of_not_ge fun e => b ⟨j,hj,e⟩
    obtain ⟨k,hk,hm⟩ := Int.exists_least_of_bdd ⟨0,fun j hj => (pos j hj).le⟩ h
    exact ⟨k,hk,fun j hj => ⟨fun e => ((pos j hj).not_ge e).elim,fun _ => hm j hj⟩⟩

private theorem pick_unique {P : ℤ → Prop} {k j} (h : Pick P k) (g : Pick P j) :
    k = j := by
  have a := h.2 j g.1
  have b := g.2 k h.1
  unfold preferred at *
  omega

private theorem pick_shift {P : ℤ → Prop} {k} (h : Pick P k) (hn : ¬ P 1) :
    Pick (fun j => P (j+1)) (k-1) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro j hj
  have a := h.2 (j+1) hj
  have b : k ≠ 1 := fun e => hn (e ▸ h.1)
  have c : j+1 ≠ 1 := fun e => hn (e ▸ hj)
  unfold preferred at *
  omega

omit [StandardBorelSpace X] in
private theorem measurable_pick (P : X → ℤ → Prop)
    (hm : ∀ k, MeasurableSet {x | P x k}) (k : ℤ) :
    MeasurableSet {x | Pick (P x) k} := by
  have e : {x | Pick (P x) k} =
      {x | P x k} ∩ ⋂ j : ℤ, {x | P x j → preferred k j} := by
    ext x
    simp [Pick]
  rw [e]
  apply (hm k).inter
  apply MeasurableSet.iInter
  intro j
  by_cases h : preferred k j
  · simp [h]
  · simpa [h, Set.compl_ofPred] using (hm j).compl

omit [StandardBorelSpace X] in
private theorem selector (T : Equiv.Perm X) (mt : Measurable T)
    (mi : Measurable (T⁻¹ : Equiv.Perm X)) (A : Set X) (ma : MeasurableSet A)
    (hit : ∀ x, ∃ j : ℤ, (T ^ j) x ∈ A) :
    ∃ f : X → X, Measurable f ∧ (∀ x, ∃ j : ℤ, (T ^ j) x = f x) ∧
      ∀ x, T x ∉ A → f x = f (T x) := by
  have mp (S : Equiv.Perm X) (h : Measurable S) (n : ℕ) : Measurable (S ^ n : Equiv.Perm X) := by
    induction n with
    | zero => rw [pow_zero]; exact measurable_id
    | succ n ih => rw [pow_succ]; exact ih.comp h
  have mz (j : ℤ) : Measurable (T ^ j : Equiv.Perm X) := by
    cases j with
    | ofNat n => exact_mod_cast mp T mt n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact mp _ mi _
  let P (x : X) (j : ℤ) := (T ^ j) x ∈ A
  choose k hk using fun x => pick_exists (P x) (hit x)
  refine ⟨fun x => (T ^ k x) x, ?_, fun x => ⟨k x,rfl⟩, ?_⟩
  · intro s hs
    have e : (fun x => (T ^ k x) x) ⁻¹' s =
        ⋃ j : ℤ, {x | Pick (P x) j} ∩ (T ^ j) ⁻¹' s := by
      ext x
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => ⟨k x,hk x,h⟩,fun ⟨j,hj,h⟩ => by rw [pick_unique (hk x) hj]; exact h⟩
    rw [e]
    exact MeasurableSet.iUnion fun j =>
      (measurable_pick P (fun i => ma.preimage (mz i)) j).inter (hs.preimage (mz j))
  · intro x hn
    have h : ¬ P x 1 := by simpa [P] using hn
    have eq : P (T x) = fun j => P x (j+1) := by
      funext j
      simp [P,zpow_add]
    have g := hk (T x)
    rw [eq] at g
    dsimp only
    rw [pick_unique g (pick_shift (hk x) h)]
    change (T ^ k x) x = (T ^ (k x - 1) * T) x
    rw [← zpow_add_one, sub_add_cancel]

private theorem extendMarkers (E : Setoid X)
    (hb : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hc : ∀ x, {y | E.r x y}.Countable)
    (I : Set X) (mi : MeasurableSet I)
    (hi : ∀ x ∈ I, {y | E.r x y}.Infinite)
    (inv : ∀ x y, E.r x y → x ∈ I → y ∈ I) :
    ∃ A : ℕ → Set X, Antitone A ∧ (∀ n, MeasurableSet (A n)) ∧
      (∀ n x, ∃ y ∈ A n, E.r x y) ∧ ∀ x ∈ I, ∃ n, x ∉ A n := by
  let _ := mi.standardBorel
  let R := fun x y : I => E.r x.val y.val
  have he : Equivalence R :=
    ⟨fun x => E.refl _, fun h => E.symm h, fun h g => E.trans h g⟩
  have mb : MeasurableSet {p : I × I | R p.1 p.2} :=
    hb.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))
  have mc (x : I) : {y | R x y}.Countable :=
    (hc x.val).preimage (f := (Subtype.val : I → X)) Subtype.val_injective
  have inf (x : I) : {y | R x y}.Infinite := by
    apply Set.Infinite.of_image (Subtype.val : I → X)
    exact (hi x.val x.property).mono fun y h => ⟨⟨y,inv _ _ h x.property⟩,h,rfl⟩
  obtain ⟨B,d,m,hit,empty⟩ := D02_05.disappearingMarkers R he mb mc inf
  refine ⟨fun n => (Subtype.val '' B n) ∪ Iᶜ,
    fun _ _ h => union_subset_union (image_mono (d h)) (Subset.refl _),
    fun n => ((MeasurableEmbedding.subtype_coe mi).measurableSet_image.mpr (m n)).union mi.compl,
    ?_,?_⟩
  · intro n x
    by_cases h : x ∈ I
    · obtain ⟨y,hy,ey⟩ := hit n ⟨x,h⟩
      exact ⟨y.val,Or.inl ⟨y,hy,rfl⟩,ey⟩
    · exact ⟨x,Or.inr h,E.refl x⟩
  · intro x hx
    by_contra! h
    have v : (⟨x,hx⟩ : I) ∈ ⋂ n, B n := by
      apply mem_iInter.mpr
      intro n
      obtain ⟨y,hy,ey⟩ := (h n).resolve_right (fun z => z hx)
      exact (Subtype.ext ey : y = ⟨x,hx⟩) ▸ hy
    rw [empty] at v
    exact v

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem orbit_induction (T : Equiv.Perm X) (I : Set X)
    (inv : ∀ x ∈ I, ∀ j : ℤ, (T ^ j) x ∈ I)
    (R : Setoid X) (step : ∀ x ∈ I, R.r x (T x)) (x : X) (hx : x ∈ I)
    (k : ℤ) : R.r x ((T ^ k) x) := by
  have edge (i : ℤ) : R.r ((T ^ i) x) ((T ^ (i+1)) x) := by
    rw [add_comm i, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact step _ (inv x hx i)
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact R.refl x
  | succ i ih => exact R.trans ih (edge _)
  | pred i ih =>
    have h := edge (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact R.trans ih (R.symm h)

omit [StandardBorelSpace X] in
/-- Put the finite orbits back into each finite approximation. -/
private theorem glue (E D : Setoid X) (I : Set X)
    (hb : MeasurableSet {p : X × X | E.r p.1 p.2})
    (mi : MeasurableSet I) (fin : ∀ x ∉ I, {y | E.r x y}.Finite)
    (inv : ∀ x y, E.r x y → x ∈ I → y ∈ I)
    (cover : ∀ x y, E.r x y → x ∈ I → D.r x y)
    (F : ℕ → Setoid X) (mono : Monotone F)
    (mb : ∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2})
    (mf : ∀ n x, {y | (F n).r x y}.Finite)
    (hu : ∀ x y, D.r x y ↔ ∃ n, (F n).r x y) :
    ∃ G : ℕ → Setoid X, Monotone G ∧
      (∀ n, MeasurableSet {p : X × X | (G n).r p.1 p.2}) ∧
      (∀ n x, {y | (G n).r x y}.Finite) ∧ ∀ x y, E.r x y ↔ ∃ n, (G n).r x y := by
  let G (n : ℕ) : Setoid X := {
    r := fun x y => E.r x y ∧ (x ∈ I → (F n).r x y)
    iseqv := ⟨fun x => ⟨E.refl _,fun _ => (F n).refl x⟩,
      fun h => ⟨E.symm h.1,fun hy => (F n).symm (h.2 (inv _ _ (E.symm h.1) hy))⟩,
      fun h g => ⟨E.trans h.1 g.1,fun hx =>
        (F n).trans (h.2 hx) (g.2 (inv _ _ h.1 hx))⟩⟩ }
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro n m h
    exact Setoid.le_def.mpr fun a => ⟨a.1,fun b => Setoid.le_def.mp (mono h) (a.2 b)⟩
  · intro n
    have e : {p : X × X | (G n).r p.1 p.2} =
        {p : X × X | E.r p.1 p.2} ∩ ((Prod.fst ⁻¹' I)ᶜ ∪ {p | (F n).r p.1 p.2}) := by
      ext p
      change (E.r p.1 p.2 ∧ (p.1 ∈ I → (F n).r p.1 p.2)) ↔
        E.r p.1 p.2 ∧ (p.1 ∉ I ∨ (F n).r p.1 p.2)
      rw [imp_iff_not_or]
    rw [e]
    exact hb.inter ((mi.preimage measurable_fst).compl.union (mb n))
  · intro n x
    by_cases h : x ∈ I
    · exact (mf n x).subset fun y a => a.2 h
    · exact (fin x h).subset fun y a => a.1
  · intro x y
    constructor
    · intro h
      by_cases a : x ∈ I
      · obtain ⟨n,b⟩ := (hu x y).mp (cover x y h a)
        exact ⟨n,h,fun _ => b⟩
      · exact ⟨0,h,fun b => (a b).elim⟩
    · rintro ⟨n,h⟩
      exact h.1

theorem hyperfinite_of_automorphism : Expected.hyperfinite_of_automorphism.{u} := by
  intro X m std E hb hc T mt mit orb
  let I := {x | {y | E.r x y}.Infinite}
  have mi : MeasurableSet I := by
    have h := measurableMany E.r E.iseqv hb hc univ MeasurableSet.univ
    change MeasurableSet {x | ({y | E.r x y} ∩ univ).Infinite} at h
    simpa only [inter_univ] using h
  have inv (x y) (h : E.r x y) (hx : x ∈ I) : y ∈ I :=
    Set.Infinite.mono (s := {z | E.r x z}) (fun z a => E.trans (E.symm h) a) hx
  have powI (x) (hx : x ∈ I) (j : ℤ) : (T ^ j) x ∈ I :=
    inv x _ ((orb x _).mpr ⟨j,rfl⟩) hx
  obtain ⟨A,down,ma,hit,vanish⟩ := extendMarkers E hb hc I mi (fun _ h => h) inv
  have hits (n) (x) : ∃ j : ℤ, (T ^ j) x ∈ A n := by
    obtain ⟨y,hy,ey⟩ := hit n x
    obtain ⟨j,rfl⟩ := (orb x y).mp ey
    exact ⟨j,hy⟩
  choose f mf rep edge using fun n => selector T mt mit (A n) (ma n) (hits n)
  -- Each tail is a complete invariant for a smooth stage. Unbounded
  -- intervals at the ends of a marked orbit are allowed at this step.
  let tail (n : ℕ) (x : X) (i : ℕ) := f (n+i) x
  have mtail (n) : Measurable (tail n) := measurable_pi_iff.mpr fun i => mf (n+i)
  let R (n) := Setoid.ker (tail n)
  have mono : Monotone R := by
    intro n m h
    apply Setoid.le_def.mpr
    intro x y a
    change tail n x = tail n y at a
    change tail m x = tail m y
    funext i
    have b := congrFun a (m+i-n)
    simp only [tail, Nat.add_sub_cancel' (show n ≤ m+i by omega)] at b
    exact b
  have mb (n) : MeasurableSet {p : X × X | (R n).r p.1 p.2} :=
    measurableSet_eq_fun ((mtail n).comp measurable_fst) ((mtail n).comp measurable_snd)
  let D : Setoid X := {
    r := fun x y => ∃ n, (R n).r x y
    iseqv := by
      refine ⟨fun x => ⟨0,(R 0).refl x⟩, ?_, ?_⟩
      · rintro x y ⟨n,h⟩
        exact ⟨n,(R n).symm h⟩
      · rintro x y z ⟨n,h⟩ ⟨j,g⟩
        exact ⟨max n j,(R _).trans (Setoid.le_def.mp (mono (le_max_left _ _)) h)
          (Setoid.le_def.mp (mono (le_max_right _ _)) g)⟩ }
  have bd : MeasurableSet {p : X × X | D.r p.1 p.2} := by
    change MeasurableSet {p : X × X | ∃ n, (R n).r p.1 p.2}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion mb
  have cd (x) : {y | D.r x y}.Countable := by
    apply (hc x).mono
    rintro y ⟨n,h⟩
    have e : f (n+0) x = f (n+0) y := congrFun (show tail n x = tail n y from h) 0
    have a := (orb x _).mpr (rep (n+0) x)
    rw [e] at a
    exact E.trans a (E.symm ((orb y _).mpr (rep (n+0) y)))
  have smooth (n) : C04_01.Smooth (R n) :=
    C04_01.smooth_of_invariant _ (tail n) (mtail n) (fun _ _ => Iff.rfl)
  have step (x) (hx : x ∈ I) : D.r x (T x) := by
    have hy : T x ∈ I := by simpa using powI x hx 1
    obtain ⟨n,hn⟩ := vanish _ hy
    refine ⟨n,show tail n x = tail n (T x) from ?_⟩
    exact funext fun i => edge (n+i) x (fun h => hn (down (Nat.le_add_right n i) h))
  have cover (x y) (h : E.r x y) (hx : x ∈ I) : D.r x y := by
    obtain ⟨k,rfl⟩ := (orb x y).mp h
    exact orbit_induction T I powI D step x hx k
  obtain ⟨F,d,b,c,v⟩ := Hypersmooth.hyperfinite_of_hypersmooth D bd cd
    ⟨R,mono,mb,smooth,fun _ _ => Iff.rfl⟩
  exact glue E D I hb mi (fun _ h => not_not.mp h) inv cover F d b c v

end PC2D1.FND06.MarkerCuts
