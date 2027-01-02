import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteColors
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_03

namespace PC2D1.FND06.FiniteColors
open Spaces Set TopologicalSpace
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  {G : Set (X × X)} {d : ℕ}

private theorem hits (hg : MeasurableSet G) (hf : ∀ x, (sectionAt G x).Finite)
    {S : Set X} (hs : MeasurableSet S) :
    MeasurableSet {x | ∃ y, (x,y) ∈ G ∧ y ∈ S} := by
  exact (C05_03.uniformization (G ∩ Prod.snd ⁻¹' S) (hg.inter (hs.preimage measurable_snd))
    (fun x => (hf x).countable.mono (fun _ h => h.1))).1

private theorem labels (hg : MeasurableSet G) (hl : ∀ x, (x,x) ∉ G)
    (hf : ∀ x, (sectionAt G x).Finite) :
    ∃ l : X → ℕ, Measurable l ∧ ∀ x y, (x,y) ∈ G → l x ≠ l y := by
  classical
  let := upgradeStandardBorel X
  obtain ⟨B,hB⟩ := ((countable_countableBasis X).insert (∅ : Set X)).exists_eq_range
    (insert_nonempty _ _)
  have mb (n) : MeasurableSet (B n) := by
    have hm : B n ∈ insert ∅ (countableBasis X) := hB.symm ▸ mem_range_self n
    rcases hm with he | hm
    · rw [he]
      exact MeasurableSet.empty
    · exact (isOpen_of_mem_countableBasis hm).measurableSet
  let P (x : X) (n : ℕ) := x ∈ B n ∧ ¬ ∃ y, (x,y) ∈ G ∧ y ∈ B n
  have cover (x : X) : ∃ n, P x n := by
    obtain ⟨s,hs,hx,hsub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ (sectionAt G x)ᶜ from hl x) (hf x).isClosed.isOpen_compl
    have hr : s ∈ range B := hB ▸ mem_insert_of_mem _ hs
    obtain ⟨n,rfl⟩ := hr
    exact ⟨n,hx,fun ⟨_,hy,hm⟩ => hsub hm hy⟩
  refine ⟨fun x => Nat.find (cover x), measurable_find cover (fun n =>
    (mb n).inter (hits hg hf (mb n)).compl), ?_⟩
  intro x y hxy he
  change Nat.find (cover x) = Nat.find (cover y) at he
  have hy : y ∈ B (Nat.find (cover y)) := (Nat.find_spec (cover y)).1
  exact (Nat.find_spec (cover x)).2 ⟨y,hxy,he.symm ▸ hy⟩

private theorem recolor (hg : MeasurableSet G)
    (hd : ∀ x, (sectionAt G x).Finite ∧ (sectionAt G x).ncard ≤ d)
    (c : X → Fin (d+1)) (hc : Measurable c) :
    ∃ f : X → Fin (d+1), Measurable f ∧ ∀ x y, (x,y) ∈ G → f x ≠ c y := by
  classical
  let a : ℕ → Fin (d+1) := Fin.ofNat (d+1)
  have avail (x : X) : ∃ n, ¬ ∃ y, (x,y) ∈ G ∧ c y = a n := by
    by_contra! h
    have he : c '' sectionAt G x = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨y,hy,he⟩ := h i.val
      exact ⟨y,hy,he.trans (Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩
    have hn : (c '' sectionAt G x).ncard ≤ d :=
      (ncard_image_le (hd x).1).trans (hd x).2
    rw [he,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at hn
    omega
  have hm : Measurable fun x => Nat.find (avail x) := measurable_find avail fun n =>
    (hits hg (fun x => (hd x).1) (hc (measurableSet_singleton (a n)))).compl
  exact ⟨_, (measurable_of_countable a).comp hm, fun x y hxy he =>
    Nat.find_spec (avail x) ⟨y,hxy,he.symm⟩⟩

theorem coloring (G : Set (X × X)) (d : ℕ) (hg : MeasurableSet G)
    (hl : ∀ x, (x,x) ∉ G) (hs : ∀ x y, (x,y) ∈ G → (y,x) ∈ G)
    (hd : ∀ x, (sectionAt G x).Finite ∧ (sectionAt G x).ncard ≤ d) :
    ∃ c : X → Fin (d + 1), Measurable c ∧ ∀ x y, (x,y) ∈ G → c x ≠ c y := by
  classical
  obtain ⟨l,ml,sep⟩ := labels hg hl (fun x => (hd x).1)
  let C := {c : X → Fin (d+1) // Measurable c}
  choose f mf avoid using fun c : C => recolor hg hd c.val c.property
  -- Before its layer is reached, a vertex carries a provisional color.
  -- At that layer we avoid even the provisional colors of all neighbors.
  let step (n : ℕ) (c : C) : C :=
    ⟨fun x => if l x = n then f c x else c.val x,
      Measurable.ite (ml (measurableSet_singleton n)) (mf c) c.property⟩
  let stage : ℕ → C := Nat.rec (motive := fun _ => C)
    ⟨fun _ => 0, measurable_const⟩ step
  have succ (n : ℕ) (x : X) : (stage (n+1)).val x =
      if l x = n then f (stage n) x else (stage n).val x := rfl
  let c (x : X) := (stage (l x + 1)).val x
  have stable (x : X) (n : ℕ) (hn : l x + 1 ≤ n) : (stage n).val x = c x := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [succ, if_neg (by omega), ih]
  have proper (x y : X) (h : (x,y) ∈ G) (lt : l y < l x) : c x ≠ c y := by
    have hx : c x = f (stage (l x)) x := by
      unfold c
      rw [succ, if_pos rfl]
    rw [hx, ← stable y (l x) lt]
    exact avoid _ x y h
  have joint : Measurable (fun p : X × ℕ => (stage (p.2+1)).val p.1) :=
    measurable_from_prod_countable_left fun n => (stage (n+1)).property
  refine ⟨c, joint.comp (measurable_id.prodMk ml), fun x y h => ?_⟩
  rcases lt_or_gt_of_ne (sep x y h) with lt | gt
  · exact (proper y x (hs x y h) lt).symm
  · exact proper x y h gt

end PC2D1.FND06.FiniteColors
