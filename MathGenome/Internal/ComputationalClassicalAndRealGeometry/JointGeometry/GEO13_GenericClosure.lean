import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DimensionRules
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_GenericClosure

namespace JointGeometry.GEO13

open Set Filter Topology
open Specs.JointGeometry.GEO13_Definability
open Specs.JointGeometry.GEO13_GenericClosure

open private dCongr dPull dAnd dNot dImp dEx dAll dBox nhds_openBox
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private graph_coordinates from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RegularFibers
open private compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep

universe u v w i

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F} {m n : ℕ}

private local instance genericClosureTopology : TopologicalSpace F := Preorder.topology F
private local instance genericClosureOrderTopology : OrderTopology F := ⟨rfl⟩

private theorem definable_coordinate_closure {S : Set (Fin n → F)} (hS : Definable E S) :
    Definable E (closure S) := by
  let T := {z : Fin 0 ⊕ Fin n → F | z ∘ Sum.inr ∈ S}
  have hT : Definable E T := dPull (P := fun z => z ∈ S) hS Sum.inr
  have h : Definable E {z : Fin 0 ⊕ Fin n → F | z ∘ Sum.inr ∈ closure S} := by
    apply dCongr (definable_closure_family E hT)
    intro z
    have hf : fiber T (z ∘ Sum.inl) = S := by
      ext y
      change Sum.elim (z ∘ Sum.inl) y ∘ Sum.inr ∈ S ↔ y ∈ S
      rw [Sum.elim_comp_inr]
    rw [hf]
  exact dCongr (dPull (P := fun z => z ∘ Sum.inr ∈ closure S) h
    (Sum.elim Fin.elim0 id)) fun _ => Iff.rfl

/-- Closure in the product order topology preserves definability. -/
theorem definable_closure {ι : Type i} [Finite ι] {S : Set (ι → F)}
    (hS : Definable E S) : Definable E (closure S) := by
  let fintype := Fintype.ofFinite ι
  let e := @Fintype.equivFin ι fintype
  let H := Homeomorph.piCongrLeft (Y := fun _ => F) e
  have hs : Definable E (H.symm ⁻¹' S) :=
    dPull (P := fun z => z ∈ S) hS e
  have hh : Definable E (H ⁻¹' closure (H.symm ⁻¹' S)) := by
    apply dCongr (dPull (P := fun z => z ∈ closure (H.symm ⁻¹' S))
      (definable_coordinate_closure hs) e.symm)
    intro z
    have he : H z = z ∘ e.symm := by
      funext j
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [show H z (e k) = z k from
        Homeomorph.piCongrLeft_apply_apply (Y := fun _ => F) e z k]
      simp
    change H z ∈ _ ↔ (z ∘ e.symm) ∈ _
    rw [he]
  rwa [H.preimage_closure, ← preimage_comp, H.symm_comp_self, preimage_id] at hh

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem closure_fiber_subset (A : Set (Fin m ⊕ Fin n → F)) (x : Fin m → F) :
    closure (fiber A x) ⊆ fiber (closure A) x := by
  have hc : Continuous (Sum.elim x : (Fin n → F) → Fin m ⊕ Fin n → F) :=
    continuous_pi fun j => match j with
      | .inl _ => continuous_const
      | .inr i => continuous_apply i
  exact closure_minimal (fun _ hy => subset_closure hy) (isClosed_closure.preimage hc)

private theorem definable_fiber_exception {A : Set (Fin m ⊕ Fin n → F)}
    (hA : Definable E A) :
    Definable E {x | closure (fiber A x) ≠ fiber (closure A) x} := by
  apply dCongr (dEx (dAnd (definable_closure hA)
    (dNot (definable_closure_family E hA))))
  intro x
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  change _ ↔ ∃ y, y ∈ fiber (closure A) x ∧ y ∉ closure (fiber A x)
  constructor
  · intro h
    by_contra! hn
    exact h (subset_antisymm (closure_fiber_subset A x) hn)
  · rintro ⟨y, hy, hn⟩ he
    exact hn (he ▸ hy)

private def endpointIndex (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  finSumFinEquiv

private def chosenBox (p : Fin (n + n) → F) : Set (Fin n → F) :=
  openBox (p ∘ endpointIndex n ∘ Sum.inl) (p ∘ endpointIndex n ∘ Sum.inr)

private def separatingBoxes (A : Set (Fin m ⊕ Fin n → F)) :
    Set (Fin m ⊕ Fin (n + n) → F) :=
  {z | (∀ y ∈ chosenBox (z ∘ Sum.inr), y ∉ fiber A (z ∘ Sum.inl)) ∧
    ∃ y ∈ chosenBox (z ∘ Sum.inr), y ∈ fiber (closure A) (z ∘ Sum.inl)}

private theorem definable_separatingBoxes {A : Set (Fin m ⊕ Fin n → F)}
    (hA : Definable E A) : Definable E (separatingBoxes A) := by
  let lower : Fin n → (Fin m ⊕ Fin (n + n)) ⊕ Fin n :=
    fun j => .inl (.inr (endpointIndex n (.inl j)))
  let upper : Fin n → (Fin m ⊕ Fin (n + n)) ⊕ Fin n :=
    fun j => .inl (.inr (endpointIndex n (.inr j)))
  let select : Fin m ⊕ Fin n → (Fin m ⊕ Fin (n + n)) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hb := dBox (E := E) lower upper Sum.inr
  have ha := dPull (P := fun z => z ∈ A) hA select
  have hc := dPull (P := fun z => z ∈ closure A) (definable_closure hA) select
  apply dCongr (dAnd (dAll (dImp hb (dNot ha))) (dEx (dAnd hb hc)))
  intro z
  have hs (y : Fin n → F) : Sum.elim z y ∘ select = Sum.elim (z ∘ Sum.inl) y := by
    funext j
    cases j <;> rfl
  simp only [hs]
  rfl

omit [IsRealClosed F] in
private theorem separatingBoxes_nonempty {A : Set (Fin m ⊕ Fin n → F)}
    {x : Fin m → F} (hx : closure (fiber A x) ≠ fiber (closure A) x) :
    ∃ p : Fin (n + n) → F, Sum.elim x p ∈ separatingBoxes A := by
  have h : ¬ fiber (closure A) x ⊆ closure (fiber A x) :=
    fun hs => hx (subset_antisymm (closure_fiber_subset A x) hs)
  obtain ⟨y, hy, hn⟩ := not_subset.mp h
  obtain ⟨z, hz, hsub⟩ := (nhds_openBox y).mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hn)
  refine ⟨z ∘ (endpointIndex n).symm, ?_⟩
  have he : (z ∘ (endpointIndex n).symm) ∘ endpointIndex n = z :=
    funext fun j => by simp
  simpa only [separatingBoxes, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr,
    chosenBox, ← Function.comp_assoc, he] using
    (show (∀ t ∈ openBox (z ∘ Sum.inl) (z ∘ Sum.inr), t ∉ fiber A x) ∧
        ∃ t ∈ openBox (z ∘ Sum.inl) (z ∘ Sum.inr), t ∈ fiber (closure A) x from
      ⟨fun t ht ha => hsub ht (subset_closure ha), ⟨y, hz, hy⟩⟩)

private theorem no_interior_of_separatingBoxes (ho : IsOMinimal E)
    {A : Set (Fin m ⊕ Fin n → F)} {B : Set (Fin m → F)}
    (hB : Definable E B) {g : B → Fin (n + n) → F} (hg : DefinableMap E g)
    (hbox : ∀ x, Sum.elim x.val (g x) ∈ separatingBoxes A) :
    ¬ (interior B).Nonempty := by
  intro hInt
  obtain ⟨d, _, hcompat, hcont⟩ :=
    piecewise_continuity E ho m {B} (finite_singleton B) (by simpa using hB) (n + n) (fun _ => B)
      (fun j x => g x j) (fun _ => hB) (graph_coordinates hg)
  obtain ⟨x, hx, c, hdim, hxc⟩ :=
    (full_cells_dense d).inter_open_nonempty (interior B) isOpen_interior hInt
  let C := c.val.carrier
  have hC : IsOpen C := (cell_interior d c).2.1 hdim
  have hCB : C ⊆ B := compatible_cell_subset hcompat
    (Or.inl (mem_singleton B)) c hxc (interior_subset hx)
  let lift : C → B := fun p => ⟨p.val, hCB p.property⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hcg (j : Fin (n + n)) : Continuous (fun p : C => g (lift p) j) :=
    (hcont j c c.property).comp_continuous hLift (fun p => p.property)
  let W : Set (C × (Fin n → F)) := {p | p.2 ∈ chosenBox (g (lift p.1))}
  have hW : IsOpen W := by
    rw [show W = ⋂ j : Fin n,
        ({p : C × (Fin n → F) | g (lift p.1) (endpointIndex n (.inl j)) < p.2 j} ∩
          {p | p.2 j < g (lift p.1) (endpointIndex n (.inr j))}) from
      Set.ext fun p => by simp [W, chosenBox, Specs.JointGeometry.GEO13_OMin.openBox]]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt ((hcg _).comp continuous_fst) ((continuous_apply j).comp continuous_snd)).inter
        (isOpen_lt ((continuous_apply j).comp continuous_snd) ((hcg _).comp continuous_fst))
  let H : (Fin m ⊕ Fin n → F) ≃ₜ (Fin m → F) × (Fin n → F) :=
    Homeomorph.sumArrowHomeomorphProdArrow
  let emb : C × (Fin n → F) → (Fin m → F) × (Fin n → F) :=
    Prod.map Subtype.val id
  let U := H ⁻¹' (emb '' W)
  have hU : IsOpen U :=
    ((hC.isOpenMap_subtype_val.prodMap IsOpenMap.id) W hW).preimage H.continuous
  let x₀ : C := ⟨x, hxc⟩
  obtain ⟨y, hybox, hycl⟩ := (hbox (lift x₀)).2
  have hxy : Sum.elim x y ∈ U := ⟨(x₀, y), hybox, rfl⟩
  obtain ⟨z, hzU, hzA⟩ := mem_closure_iff.mp hycl U hU hxy
  obtain ⟨⟨p, q⟩, hpq, he⟩ := hzU
  have hz : Sum.elim p.val q = z := H.injective he
  apply (hbox (lift p)).1 q hpq
  change Sum.elim p.val q ∈ A
  rwa [hz]

theorem generic_fiber_closure : genericFiberClosureStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n A hA
  let B := {x | closure (fiber A x) ≠ fiber (closure A) x}
  have hB : Definable E B := definable_fiber_exception hA
  refine ⟨hB, ?_⟩
  have hi : ¬ (interior B).Nonempty := by
    classical
    obtain ⟨g, hg, hbox⟩ := definable_choice E ho hB (definable_separatingBoxes hA)
      (fun _ hx => separatingBoxes_nonempty hx)
    exact no_interior_of_separatingBoxes ho hB hg hbox
  exact lt_of_le_of_ne (intrinsic_dimension_le_ambient E ho B)
    (fun he => hi ((intrinsic_dimension_full_iff_interior E ho hB).mp he))

end JointGeometry.GEO13
