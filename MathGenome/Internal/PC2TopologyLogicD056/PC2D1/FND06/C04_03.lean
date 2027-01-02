import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_03

namespace PC2D1.FND06.C04_03
open PC2D1.FND05.SequenceTrees Set Filter
universe u

namespace Realization
abbrev tailEq := C04_03.tailEq
abbrev E0 := C04_03.E0
abbrev Hyperfinite := @C04_03.Hyperfinite.{u}
end Realization

theorem E0_iff (x y : Cantor) : E0.r x y ↔ Set.Finite {i | x i ≠ y i} := by
  constructor
  · rintro ⟨n,h⟩
    exact (finite_Iio n).subset fun i hi => lt_of_not_ge fun hn => hi (h i hn)
  · intro h
    obtain ⟨n,hn⟩ := h.bddAbove
    exact ⟨n+1, fun i hi => by
      by_contra ne
      exact (Nat.not_le_of_lt hi) (hn ne)⟩

theorem tail_finite (n : ℕ) (x : Cantor) : Set.Finite {y | (tailEq n).r x y} := by
  let extend : (Fin n → Bool) → Cantor := fun s i => if h : i < n then s ⟨i,h⟩ else x i
  apply (finite_range extend).subset
  intro y hy
  refine ⟨fun j => y j.val, ?_⟩
  funext i
  by_cases hi : i < n
  · simp [extend, hi]
  · simpa [extend, hi] using hy i (le_of_not_gt hi)

theorem countable_class (x : Cantor) : Set.Countable {y | E0.r x y} := by
  apply (countable_iUnion fun n => (tail_finite n x).countable).mono
  exact fun _ h => mem_iUnion.mpr h

theorem tail_closed (n : ℕ) : IsClosed {p : Cantor × Cantor | (tailEq n).r p.1 p.2} := by
  change IsClosed {p : Cantor × Cantor | ∀ i ≥ n, p.1 i = p.2 i}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)

theorem graph_fsigma : ∃ F : ℕ → Set (Cantor × Cantor), (∀ n, IsClosed (F n)) ∧
    {p : Cantor × Cantor | E0.r p.1 p.2} = ⋃ n, F n := by
  refine ⟨_, tail_closed, ?_⟩
  ext p
  rw [mem_iUnion]
  rfl

theorem hyperfinite_E0 : Hyperfinite E0 :=
  ⟨tailEq, fun n => (tail_closed n).measurableSet, tail_finite,
   fun _ _ h _ _ k i hi => k i (h.trans hi), fun _ _ => Iff.rfl⟩

private def flip (b : Bool) : Bool ≃ₜ Bool where
  toFun a := if b then !a else a
  invFun a := if b then !a else a
  left_inv a := by cases b <;> simp
  right_inv a := by cases b <;> simp
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private def flips (b : Cantor) : Cantor ≃ₜ Cantor :=
  Homeomorph.piCongrRight (Y₁ := fun _ : ℕ => Bool) (Y₂ := fun _ => Bool) fun i => flip (b i)

private theorem flip_into {V : Set Cantor} (hv : IsOpen V) (hne : V.Nonempty) (x : Cantor) :
    ∃ f : Cantor ≃ₜ Cantor, f x ∈ V ∧ ∀ z, E0.r z (f z) := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨_, ⟨w,n,rfl⟩, _, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hy hv
  refine ⟨flips (fun i => if i < n then x i != w i else false), hsub ?_, ?_⟩
  · intro i hi
    change (if (if i < n then x i != w i else false) then !(x i) else x i) = w i
    cases hx : x i <;> cases hw : w i <;> simp [hi]
  · intro z
    refine ⟨n, fun i hi => ?_⟩
    change z i = (if (if i < n then x i != w i else false) then !(z i) else z i)
    simp [not_lt.mpr hi]

private theorem open_part {A : Set Cantor} (ha : MeasurableSet A) (hn : ¬ IsMeagre A) :
    ∃ U : Set Cantor, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ A) := by
  obtain ⟨U,hu,hm⟩ := (CategoryInProduct.baireProperty A).mp ha.baireMeasurableSet
  refine ⟨U,hu,?_,hm.mono fun _ h => mem_symmDiff.mpr (.inr h)⟩
  by_contra he
  exact hn (hm.mono fun x hx => mem_symmDiff.mpr (.inl ⟨hx, fun h => he ⟨x,h⟩⟩))

theorem invariant_dichotomy {A : Set Cantor} (ha : MeasurableSet A)
    (hinv : ∀ x y, E0.r x y → (x ∈ A ↔ y ∈ A)) :
    IsMeagre A ∨ IsMeagre Aᶜ := by
  by_cases h : IsMeagre A
  · exact Or.inl h
  right
  by_contra hc
  obtain ⟨U,hu,⟨x,hx⟩,hm⟩ := open_part ha h
  obtain ⟨V,hv,hne,hk⟩ := open_part ha.compl hc
  obtain ⟨f,hf,he⟩ := flip_into hv hne x
  apply not_isMeagre_of_isOpen (hu.inter (hv.preimage f.continuous)) ⟨x,hx,hf⟩
  apply (hm.union (hk.preimage_of_isOpenMap f.continuous f.isOpenMap)).mono
  rintro z ⟨hz,hfz⟩
  by_cases hz' : z ∈ A
  · exact Or.inr ⟨hfz, fun hn => hn ((hinv z (f z) (he z)).mp hz')⟩
  · exact Or.inl ⟨hz,hz'⟩

theorem singleton_meagre (x : Cantor) : IsMeagre ({x} : Set Cantor) := by
  apply residual_of_dense_open isClosed_singleton.isOpen_compl
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨y,hy⟩
  obtain ⟨_, ⟨w,n,rfl⟩, hw, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hy hu
  let z := Function.update y n (!(x n))
  refine ⟨z, hsub ?_, ?_⟩
  · intro i hi
    simpa [z, hi.ne] using hw i hi
  · intro he
    have he' : z = x := he
    simpa [z] using congrFun he' n

theorem class_meagre (x : Cantor) : IsMeagre {y | E0.r x y} := by
  apply (isMeagre_biUnion (countable_class x) (f := fun y => {y})
    (fun y _ => singleton_meagre y)).mono
  exact fun y hy => mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, rfl⟩⟩

theorem not_smooth : ¬ C04_01.Smooth E0 := by
  intro hs
  obtain ⟨A, ha, hsep⟩ := (C04_01.smooth_iff E0).mp hs
  have side (n : ℕ) : ∃ S : Set Cantor, S ∈ residual Cantor ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∈ A n ↔ y ∈ A n := by
    rcases invariant_dichotomy (ha n) (fun x y h => (hsep x y).mp h n) with h|h
    · exact ⟨(A n)ᶜ, h, fun _ hx _ hy => iff_of_false hx hy⟩
    · exact ⟨A n, by simpa [IsMeagre] using h, fun _ hx _ hy => iff_of_true hx hy⟩
  choose S hS hconst using side
  have hr : (⋂ n, S n) ∈ residual Cantor := countable_iInter_mem.mpr hS
  obtain ⟨x,hx⟩ := (dense_of_mem_residual hr).nonempty
  apply not_isMeagre_of_mem_residual hr
  exact (class_meagre x).mono fun y hy => (hsep x y).mpr fun n =>
    hconst n x (mem_iInter.mp hx n) y (mem_iInter.mp hy n)

end PC2D1.FND06.C04_03
