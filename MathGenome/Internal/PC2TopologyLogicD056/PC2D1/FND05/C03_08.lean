import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.C03_08
open SequenceTrees BinaryTrees Oracle
open scoped Topology
noncomputable section

private structure Stem where
  x : Cantor
  n : ℕ

private def Stem.zone (s : Stem) : Set Cantor := PiNat.cylinder s.x s.n

private theorem restrictZone (s : Stem) (a : Cantor) (h : a ∈ s.zone)
    (m : ℕ) (hm : s.n ≤ m) : (Stem.mk a m).zone ⊆ s.zone :=
  fun _ hb i hi => (hb i (hi.trans_le hm)).trans (h i hi)

private theorem bit_eq (a : Cantor) (i : ℕ) : bit (asSet a) i = a i := by
  exact congrFun (BinaryTrees.bits_asSet a) i

private def avoids (e : ℕ) (a b : Cantor) :=
  ¬ computes e (asSet a) (Oracle.characteristic (asSet b))

private theorem diagonal (s t : Stem) (e : ℕ) :
    ∃ u v : Stem, u.zone ⊆ s.zone ∧ v.zone ⊆ t.zone ∧
      ∀ a ∈ u.zone, ∀ b ∈ v.zone, avoids e a b := by
  by_cases h : ∃ a ∈ s.zone, ∃ y, y ∈ phi e (asSet a) t.n
  · obtain ⟨a,ha,y,hy⟩ := h
    obtain ⟨z,hz,_⟩ := (Part.mem_map_iff _).mp hy
    have hu : use z.log ∈ runUse e (full (asSet a)) t.n :=
      (Part.mem_map_iff _).mpr ⟨z,hz,rfl⟩
    let d := decide (y = 0)
    refine ⟨⟨a,max s.n (use z.log)⟩, ⟨Function.update t.x t.n d,t.n+1⟩,
      restrictZone s a ha _ (le_max_left ..),
      restrictZone t _ (PiNat.update_mem_cylinder _ _ _) _ (Nat.le_succ _), ?_⟩
    intro p hp q hq hc
    have he : y ∈ phi e (asSet p) t.n :=
      (C03_01.stability e _ (full (asSet p)) t.n y _ hy hu (by
        intro i hi
        simp only [full, bit_eq, hp i (hi.trans_le (le_max_right s.n _))])).1
    have eq := Part.mem_unique he (hc t.n)
    rw [Oracle.characteristic, bit_eq, hq t.n (Nat.lt_succ_self _)] at eq
    by_cases h0 : y = 0 <;> simp [d,h0] at eq
  · exact ⟨s,t,Set.Subset.rfl,Set.Subset.rfl,fun a ha b _ hc =>
      h ⟨a,ha,_,hc t.n⟩⟩

private theorem separate (s t : Stem) (e : ℕ) :
    ∃ u v : Stem, u.zone ⊆ s.zone ∧ v.zone ⊆ t.zone ∧
      ∀ a ∈ u.zone, ∀ b ∈ v.zone, a ≠ b ∧ avoids e a b := by
  obtain ⟨u,v,hu,hv,h⟩ := diagonal s t e
  let k := max u.n v.n
  have ext (w : Stem) (hw : w.n ≤ k) (b : Bool) :
      (Stem.mk (Function.update w.x k b) (k+1)).zone ⊆ w.zone :=
    restrictZone w _ (PiNat.cylinder_anti _ hw (PiNat.update_mem_cylinder _ _ _))
      _ (Nat.le_succ_of_le hw)
  have h₁ := ext u (le_max_left ..) false
  have h₂ := ext v (le_max_right ..) true
  refine ⟨_,_,h₁.trans hu,h₂.trans hv, fun a ha b hb => ⟨?_,h a (h₁ ha) b (h₂ hb)⟩⟩
  rintro rfl
  have eq := (ha k (Nat.lt_succ_self k)).symm.trans (hb k (Nat.lt_succ_self k))
  simp at eq

private theorem refineAll {I : Type} (f : I → Stem) (S : Finset (I × I × ℕ)) :
    ∃ g : I → Stem, (∀ i, (g i).zone ⊆ (f i).zone) ∧
      ∀ i j e, (i,j,e) ∈ S → i ≠ j →
        ∀ a ∈ (g i).zone, ∀ b ∈ (g j).zone, a ≠ b ∧ avoids e a b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f,fun _ => Set.Subset.rfl,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨i,j,e⟩ := p
    obtain ⟨g,hg,H⟩ := ih
    by_cases hij : i = j
    · subst j
      refine ⟨g,hg,fun k l d hm hkl => H k l d ?_ hkl⟩
      rcases Finset.mem_insert.mp hm with h|h
      · cases h
        exact (hkl rfl).elim
      · exact h
    obtain ⟨u,v,hu,hv,h⟩ := separate (g i) (g j) e
    let G := fun k => if k = i then u else if k = j then v else g k
    have sub (k) : (G k).zone ⊆ (g k).zone := by
      by_cases hk : k = i
      · subst k; simpa [G] using hu
      by_cases hl : k = j
      · subst k; simpa [G,Ne.symm hij] using hv
      simp [G,hk,hl]
    refine ⟨G,fun k => (sub k).trans (hg k), ?_⟩
    intro k l d hm hkl
    rcases Finset.mem_insert.mp hm with he|he
    · cases he
      simpa [G,Ne.symm hij] using h
    · exact fun a ha b hb => H k l d he hkl a (sub k ha) b (sub l hb)

private abbrev Index (n : ℕ) := Fin n → Bool
private abbrev Level (n : ℕ) := Index n → Stem
private def parent {n : ℕ} (i : Index (n+1)) : Index n := fun k => i k.castSucc

private def Step (n : ℕ) (f : Level n) (g : Level (n+1)) : Prop :=
  (∀ i, (g i).zone ⊆ (f (parent i)).zone) ∧ (∀ i, n < (g i).n) ∧
  ∀ i j, i ≠ j → ∀ e ≤ n, ∀ a ∈ (g i).zone, ∀ b ∈ (g j).zone, a ≠ b ∧ avoids e a b

private theorem nextLevel (n : ℕ) (f : Level n) : ∃ g, Step n f g := by
  classical
  obtain ⟨g,sub,H⟩ := refineAll (fun i : Index (n+1) => f (parent i))
    (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (n+1))
  let G : Level (n+1) := fun i => ⟨(g i).x,max (g i).n (n+1)⟩
  have hg (i) : (G i).zone ⊆ (g i).zone := PiNat.cylinder_anti _ (le_max_left ..)
  exact ⟨G, fun i => (hg i).trans (sub i), fun i => Nat.lt_of_succ_le (le_max_right (g i).n (n+1)),
    fun i j hij e he a ha b hb =>
      H i j e (by simp [Nat.lt_succ_of_le he]) hij a (hg i ha) b (hg j hb)⟩

private def levels : (n : ℕ) → Level n
  | 0 => fun _ => ⟨fun _ => false,0⟩
  | n+1 => (nextLevel n (levels n)).choose

private theorem step (n : ℕ) : Step n (levels n) (levels (n+1)) := by
  rw [levels]
  exact (nextLevel n _).choose_spec

private def idx (x : Cantor) (n : ℕ) : Index n := fun i => x i.val
private def stemAt (x : Cantor) (n : ℕ) := levels n (idx x n)

private theorem nested (x : Cantor) : Antitone (fun n => (stemAt x n).zone) :=
  antitone_nat_of_succ_le fun n => (step n).1 (idx x (n+1))

private def path (x : Cantor) : Cantor := fun k => (stemAt x (k+1)).x k

private theorem path_mem (x : Cantor) (n : ℕ) : path x ∈ (stemAt x n).zone := by
  intro k hk
  let m := max n (k+1)
  have hm : (stemAt x m).x ∈ (stemAt x m).zone := PiNat.self_mem_cylinder _ _
  have h₁ := nested x (show n ≤ m from le_max_left ..) hm
  have h₂ := nested x (show k+1 ≤ m from le_max_right ..) hm
  exact (h₂ k ((step k).2.1 (idx x (k+1)))).symm.trans (h₁ k hk)

private theorem distinct {x y : Cantor} (h : x ≠ y) (e : ℕ) :
    path x ≠ path y ∧ avoids e (path x) (path y) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  let n := max k e
  have hn : idx x (n+1) ≠ idx y (n+1) := fun he =>
    hk (congrFun he ⟨k,Nat.lt_succ_of_le (le_max_left k e)⟩)
  exact (step n).2.2 _ _ hn e (le_max_right ..) _ (path_mem x _) _ (path_mem y _)

private theorem continuous_path : Continuous path := by
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Filter.EventuallyEq.continuousAt (y := path x k)
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x (k+1)).mem_nhds
    (PiNat.self_mem_cylinder x (k+1))] with y hy
  have he : idx y (k+1) = idx x (k+1) := funext fun i => hy i.val i.isLt
  simp only [path,stemAt,he]

private theorem perfect_range : Perfect (Set.range path) := by
  refine ⟨(isCompact_range continuous_path).isClosed,preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩ U hU
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (continuous_path.continuousAt.preimage_mem_nhds hU)
  obtain ⟨_,⟨z,n,rfl⟩,hz,hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx ho
  rw [← PiNat.mem_cylinder_iff_eq.mp hz] at hs
  let y := Function.update x n (!x n)
  have hy : y ≠ x := by
    intro he
    have eq := congrFun he n
    simp [y] at eq
  exact ⟨path y,⟨hV (hs (PiNat.update_mem_cylinder x n (!x n))),y,rfl⟩,(distinct hy 0).1⟩

theorem perfectAntichain : Expected.perfectAntichain := by
  refine ⟨Set.range path,Set.range_nonempty _,perfect_range,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  have hxy : x ≠ y := fun he => h (congrArg path he)
  constructor
  · rintro ⟨e,he⟩
    exact (distinct hxy.symm e).2 he
  · rintro ⟨e,he⟩
    exact (distinct hxy e).2 he

end
end PC2D1.FND05.C03_08
