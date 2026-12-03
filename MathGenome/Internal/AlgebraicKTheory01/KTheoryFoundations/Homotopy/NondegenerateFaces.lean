import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.NondegenerateFaces

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace KTheoryFoundations.Topology

/-- The rank of a nondegenerate simplex is its dimension. -/
theorem nondegenerateFace_dimension_isRank (X : SSet.{u}) :
    IsCategoryRank (fun a : NondegenerateFace X => a.shape.len) := by
  constructor
  · intro a b f
    let := f.mono_inclusion
    exact SimplexCategory.len_le_of_mono f.inclusion
  · rintro ⟨a, x, hx⟩ ⟨b, y, hy⟩ f hab
    change a.len = b.len at hab
    obtain rfl : a = b := SimplexCategory.ext hab
    let := f.mono_inclusion
    have hf : f.inclusion = 𝟙 a := SimplexCategory.eq_id_of_mono f.inclusion
    have hxy : y = x := by simpa [hf] using f.label_eq
    subst y
    exact ⟨rfl, NondegenerateFace.Hom.ext hf⟩

variable {C : Type u} [Category.{u} C] {rank : C → ℕ}

private theorem rank_monotone (h : IsCategoryRank rank) {n : ℕ}
    (x : ComposableArrows C n) : Monotone (fun j => rank (x.obj j)) :=
  fun _ _ hjk => h.le_of_hom (x.map (homOfLE hjk))

/-- If two consecutive vertices have the same rank, deleting the first of them
and then repeating the surviving vertex recovers the entire flag. -/
private theorem nerve_degenerate_of_eq_rank (h : IsCategoryRank rank) {n : ℕ}
    (x : (nerve C) _⦋n + 1⦌) (i : Fin (n + 1))
    (hi : rank (x.obj i.castSucc) = rank (x.obj i.succ)) :
    x ∈ (nerve C).degenerate (n + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  refine ⟨i, (nerve C).δ i.castSucc x, ?_⟩
  let y : ComposableArrows C (n + 1) := (nerve C).σ i ((nerve C).δ i.castSucc x)
  change y = x
  symm
  change ComposableArrows C (n + 1) at x
  let t (j : Fin (n + 2)) := i.castSucc.succAbove (i.predAbove j)
  have hle (j : Fin (n + 2)) : j ≤ t j := by
    by_cases hj : j = i.castSucc
    · subst j
      simpa [t] using i.castSucc_le_succ
    · simp [t, Fin.succAbove_predAbove hj]
  have hr (j : Fin (n + 2)) : rank (x.obj j) = rank (x.obj (t j)) := by
    by_cases hj : j = i.castSucc
    · subst j
      simpa [t] using hi
    · simp [t, Fin.succAbove_predAbove hj]
  have hArrow (j : Fin (n + 2)) :
      ∃ e : x.obj j = y.obj j, x.map (homOfLE (hle j)) = eqToHom e :=
    h.eqToHom_of_eq (x.map (homOfLE (hle j))) (hr j)
  choose e he using hArrow
  refine CategoryTheory.Functor.ext e ?_
  intro j k g
  have htk : t j ≤ t k :=
    leOfHom ((SimplexCategory.toCat.map
      (SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc)).toFunctor.map g)
  have hmap : y.map g = x.map (homOfLE htk) := rfl
  apply (cancel_mono (eqToHom (e k))).mp
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← he k, ← he j, hmap]
  change x.map g ≫ x.map (homOfLE (hle k)) =
    x.map (homOfLE (hle j)) ≫ x.map (homOfLE htk)
  rw [← x.map_comp, ← x.map_comp]
  exact congrArg (fun f : j ⟶ t k => x.map f) (Subsingleton.elim _ _)

/-- Nondegenerate flags in a ranked category are precisely those whose vertex
ranks strictly increase. -/
theorem nerve_nonDegenerate_iff_strictMono_rank (h : IsCategoryRank rank) {n : ℕ}
    (x : (nerve C) _⦋n⦌) :
    x ∈ (nerve C).nonDegenerate n ↔ StrictMono (fun j => rank (x.obj j)) := by
  cases n with
  | zero => simp [SSet.nonDegenerate_zero, Subsingleton.strictMono]
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ]
    constructor
    · intro hx i
      have hle := rank_monotone h x i.castSucc_le_succ
      exact lt_of_le_of_ne hle (fun he =>
        hx (nerve_degenerate_of_eq_rank h x i he))
    · intro hx
      rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
      simp only [Set.mem_iUnion, Set.mem_range, not_exists]
      intro i y hy
      have hlt := hx i
      rw [← hy] at hlt
      change rank (y.obj (i.predAbove i.castSucc)) <
        rank (y.obj (i.predAbove i.succ)) at hlt
      simp at hlt

theorem nerve_restriction_nonDegenerate (h : IsCategoryRank rank)
    {m n : SimplexCategory} (f : m ⟶ n) [Mono f] (x : (nerve C).obj (op n))
    (hx : x ∈ (nerve C).nonDegenerate n.len) :
    (nerve C).map f.op x ∈ (nerve C).nonDegenerate m.len := by
  rw [nerve_nonDegenerate_iff_strictMono_rank h] at hx ⊢
  exact hx.comp (f.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.mp inferInstance))

/-- A face operator between nondegenerate flags is uniquely determined by the
vertex ranks of the source and target flags. -/
private theorem nondegenerateFace_nerve_isThin (h : IsCategoryRank rank) :
    Quiver.IsThin (NondegenerateFace (nerve C)) := by
  intro a b
  constructor
  intro f g
  apply NondegenerateFace.Hom.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  have hstrict := (nerve_nonDegenerate_iff_strictMono_rank h b.label).mp b.nondegenerate
  apply hstrict.injective
  have hr (k : a ⟶ b) :
      rank (b.label.obj (k.inclusion.toOrderHom j)) = rank (a.label.obj j) :=
    congrArg (fun x : ComposableArrows C a.shape.len => rank (x.obj j)) k.label_eq
  exact (hr f).trans (hr g).symm

/-- The second face nerve is the nerve of a poset of flags. -/
theorem nerve_nondegenerateFace_iso_poset_nerve (h : IsCategoryRank rank) :
    ∃ (P : Type u) (order : PartialOrder P),
      letI : PartialOrder P := order
      Nonempty (nerve P ≅ nerve (NondegenerateFace (nerve C))) := by
  let A := NondegenerateFace (nerve C)
  let _ : Quiver.IsThin A := nondegenerateFace_nerve_isThin h
  let dimensionRank := nondegenerateFace_dimension_isRank (nerve C)
  let P := ULift.{u} A
  let order : PartialOrder P :=
    { le := fun a b => Nonempty (a.down ⟶ b.down)
      le_refl := fun a => ⟨𝟙 a.down⟩
      le_trans := fun _ _ _ ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩
      le_antisymm := fun _ _ ⟨f⟩ ⟨g⟩ =>
        ULift.ext (dimensionRank.eqToHom_of_eq f
          (le_antisymm (dimensionRank.le_of_hom f) (dimensionRank.le_of_hom g))).choose }
  let _ : PartialOrder P := order
  let F : P ⥤ A :=
    { obj := ULift.down
      map := fun f => (leOfHom f).some
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  let G : A ⥤ P :=
    { obj := ULift.up
      map := fun f => homOfLE ⟨f⟩
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨P, order, ⟨⟨nerveMap F, nerveMap G, ?_, ?_⟩⟩⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    rfl
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    rfl

end KTheoryFoundations.Topology
