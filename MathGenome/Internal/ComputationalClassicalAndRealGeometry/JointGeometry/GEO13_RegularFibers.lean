import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RegularFibers
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set Filter Topology
open Specs.JointGeometry.GEO13_RegularFibers
open Specs.JointGeometry.GEO13_Definability
universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {n : ℕ} {E : Expansion.{u,v,w} F}

private local instance regularFiberTopology : TopologicalSpace F := Preorder.topology F
private local instance regularFiberOrderTopology : OrderTopology F := ⟨rfl⟩

open private nhds_openBox dCongr dPull dAnd dNot dImp dEx dAll dLt dLe dBox dFiniteAll
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dOr from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice

omit [IsRealClosed F] in
private theorem open_box (l r : Fin n → F) : IsOpen (openBox l r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (nhds_openBox x).mem_iff.mpr ⟨Sum.elim l r, hx, fun _ h => h⟩

omit [IsRealClosed F] in
private theorem box_inside {U : Set (Fin n → F)} {x : Fin n → F}
    (hU : U ∈ 𝓝 x) :
    ∃ l r, x ∈ openBox l r ∧ openBox l r ⊆ U := by
  obtain ⟨z, hz, hs⟩ := (nhds_openBox x).mem_iff.mp hU
  exact ⟨_, _, hz, hs⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem restrict_window {A : Set (Fin n ⊕ Fin 1 → F)}
    {U T : Set (Fin n → F)} {V : Set F}
    (h : NormalWindow A U V) (ht : T ⊆ U) : NormalWindow A T V := by
  rcases h with h | ⟨f, hf, he⟩
  · exact Or.inl fun y hy => h y (ht hy)
  · exact Or.inr ⟨fun y => f ⟨y.val, ht y.property⟩,
      hf.comp (continuous_subtype_val.subtype_mk _), fun y => he ⟨y.val, ht y.property⟩⟩

omit [IsRealClosed F] in
private theorem normal_of_open {A : Set (Fin n ⊕ Fin 1 → F)}
    {U : Set (Fin n → F)} {x : Fin n → F} {a b t : F}
    (hU : IsOpen U) (hx : x ∈ U) (ht : t ∈ Ioo a b)
    (h : NormalWindow A U (Ioo a b)) : NormalFiberPoint A x t := by
  obtain ⟨l, r, hlr, hsub⟩ := box_inside (hU.mem_nhds hx)
  exact ⟨l, r, a, b, hlr, ht, restrict_window h hsub⟩

omit [IsRealClosed F] in
private theorem regular_open {A : Set (Fin n ⊕ Fin 1 → F)} :
    IsOpen {x | RegularFiber A x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨l, r, hx, k, f, hc, hinj, he⟩
  exact mem_of_superset ((open_box l r).mem_nhds hx)
    (fun y hy => ⟨l, r, hy, k, f, hc, hinj, he⟩)

omit [IsRealClosed F] in
private theorem regular_normal {A : Set (Fin n ⊕ Fin 1 → F)} {x : Fin n → F}
    (hx : RegularFiber A x) (t : F) : NormalFiberPoint A x t := by
  classical
  obtain ⟨l, r, hx, k, f, hc, hinj, he⟩ := hx
  let x₀ : openBox l r := ⟨x, hx⟩
  let s := insert t (range (fun i => f i x₀))
  have hs : s.Finite := (finite_range _).insert _
  obtain ⟨W, hW, hd⟩ := hs.t2_separation
  obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hW t).2.mem_nhds (hW t).1)
  let V : Fin k → Set F := fun i =>
    if f i x₀ = t then Ioo a b else W (f i x₀)
  have hV (i : Fin k) : IsOpen (V i) ∧ f i x₀ ∈ V i := by
    by_cases hi : f i x₀ = t
    · simp [V, hi, isOpen_Ioo, ht]
    · simp [V, hi, (hW _).1, (hW _).2]
  let B : Set (openBox l r) := ⋂ i, f i ⁻¹' V i
  have hB : IsOpen B := isOpen_iInter_of_finite fun i => (hV i).1.preimage (hc i)
  have hxB : x₀ ∈ B := mem_iInter.mpr fun i => (hV i).2
  let U := Subtype.val '' B
  have hU : IsOpen U := (open_box l r).isOpenMap_subtype_val _ hB
  have hxU : x ∈ U := ⟨x₀, hxB, rfl⟩
  have hsub : U ⊆ openBox l r := fun _ ⟨y, _, hy⟩ => hy ▸ y.property
  let lift : U → openBox l r := fun y => ⟨y.val, hsub y.property⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hyV (y : U) (i : Fin k) : f i (lift y) ∈ V i := by
    obtain ⟨z, hz, hzy⟩ := y.property
    have e : lift y = z := Subtype.ext hzy.symm
    rw [e]
    exact mem_iInter.mp hz i
  have avoid (y : U) (i : Fin k) (hi : f i x₀ ≠ t) : f i (lift y) ∉ Ioo a b := by
    have hh : Disjoint (W (f i x₀)) (W t) :=
      hd (by simp [s]) (by simp [s]) hi
    have hv : f i (lift y) ∈ W (f i x₀) := by simpa [V, hi] using hyV y i
    exact fun h => Set.disjoint_left.mp hh hv (hab h)
  apply normal_of_open hU hxU ht
  by_cases hex : ∃ i, f i x₀ = t
  · obtain ⟨i, hi⟩ := hex
    refine Or.inr ⟨f i ∘ lift, (hc i).comp hLift, ?_⟩
    intro y
    ext z
    change (z ∈ scalarFiber A y.val ∧ z ∈ Ioo a b) ↔ z = f i (lift y)
    rw [show scalarFiber A y.val = _ from he (lift y)]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      have hj' : f j x₀ = t := Classical.byContradiction fun h => avoid y j h hj
      rw [hinj x₀ (hj'.trans hi.symm)]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, by simpa [V, hi] using hyV y i⟩
  · refine Or.inl fun y hy => eq_empty_iff_forall_notMem.mpr ?_
    rintro z ⟨hz, hz'⟩
    have hzR : z ∈ range (fun i => f i (lift ⟨y, hy⟩)) := by
      rw [← he (lift ⟨y, hy⟩)]
      exact hz
    obtain ⟨i, rfl⟩ := hzR
    exact avoid ⟨y, hy⟩ i (fun h => hex ⟨i, h⟩) hz'


open private scalar_const scalar_coord scalar_lt scalar_le from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
private local instance regularFiberStructure : E.language.Structure F := E.interpretation

private theorem definable_closure_sum {R : Set (Fin n ⊕ Fin 1 → F)}
    (hR : Definable E R) : Definable E (closure R) := by
  let e : (Fin n ⊕ Fin 1) ≃ Fin (n + 1) := finSumFinEquiv
  let H := Homeomorph.piCongrLeft (Y := fun _ => F) e
  have hs : Definable E (H.symm ⁻¹' R) :=
    dPull (P := fun z => z ∈ R) hR e
  have hparam : Definable E {z : Fin 0 ⊕ Fin (n+1) → F | z ∘ Sum.inr ∈ H.symm ⁻¹' R} :=
    dPull (P := fun z => z ∈ H.symm ⁻¹' R) hs Sum.inr
  have hcl := definable_closure_family E hparam
  have hcl' : Definable E {z : Fin 0 ⊕ Fin (n+1) → F |
      z ∘ Sum.inr ∈ closure (H.symm ⁻¹' R)} := by
    apply dCongr hcl
    intro z
    have hset : fiber {z : Fin 0 ⊕ Fin (n+1) → F | z ∘ Sum.inr ∈ H.symm ⁻¹' R}
        (z ∘ Sum.inl) = H.symm ⁻¹' R := by
      ext y
      change (Sum.elim (z ∘ Sum.inl) y) ∘ Sum.inr ∈ H.symm ⁻¹' R ↔ _
      rw [Sum.elim_comp_inr]
    rw [hset]
  have h := dPull (P := fun z => z ∘ Sum.inr ∈ closure (H.symm ⁻¹' R)) hcl'
    (Sum.elim Fin.elim0 e.symm)
  have hh : Definable E (H ⁻¹' closure (H.symm ⁻¹' R)) := by
    apply dCongr h
    intro z
    have eqH : H z = z ∘ e.symm := by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp [H, Homeomorph.piCongrLeft_apply_apply]
    simp [eqH, Function.comp_def]
  rwa [H.preimage_closure, ← preimage_comp, H.symm_comp_self, preimage_id] at hh

private theorem interval_coordinates {ι : Type*} (i : ι) (a b : F) :
    Definable E {z : ι → F | z i ∈ Ioo a b} :=
  dAnd (scalar_lt (scalar_const a) (scalar_coord i))
    (scalar_lt (scalar_coord i) (scalar_const b))

omit [IsRealClosed F] in
private theorem normal_through {A : Set (Fin n ⊕ Fin 1 → F)} {x : Fin n → F} {t : F}
    (ht : t ∈ scalarFiber A x) (hn : NormalFiberPoint A x t)
    {W : Set F} (hW : IsOpen W) (htW : t ∈ W) :
    ∃ (U : Set (Fin n → F)) (a b : F), IsOpen U ∧ x ∈ U ∧
      t ∈ Ioo a b ∧ Ioo a b ⊆ W ∧
      ∃ f : U → F, Continuous f ∧ ∀ y : U, scalarFiber A y.val ∩ Ioo a b = {f y} := by
  obtain ⟨l, r, c, d, hx, hcd, hem | ⟨g, hg, he⟩⟩ := hn
  · exact False.elim (show t ∈ (∅ : Set F) from hem x hx ▸ ⟨ht, hcd⟩)
  let x₀ : openBox l r := ⟨x, hx⟩
  have hgt : g x₀ = t := (mem_singleton_iff.mp (he x₀ ▸ ⟨ht, hcd⟩)).symm
  obtain ⟨a, b, ht', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hW.inter isOpen_Ioo).mem_nhds ⟨htW, hcd⟩)
  let U := Subtype.val '' (g ⁻¹' Ioo a b)
  have hsub : U ⊆ openBox l r := fun _ ⟨z, _, hz⟩ => hz ▸ z.property
  let lift : U → openBox l r := fun y => ⟨y.val, hsub y.property⟩
  refine ⟨U, a, b, (open_box l r).isOpenMap_subtype_val _ (isOpen_Ioo.preimage hg),
    ⟨x₀, by simpa [hgt] using ht', rfl⟩, ht', fun z hz => (hab hz).1,
    g ∘ lift, hg.comp (continuous_subtype_val.subtype_mk _), ?_⟩
  intro y
  obtain ⟨z, hz, hzy⟩ := y.property
  have eqz : lift y = z := Subtype.ext hzy.symm
  have hfV : g (lift y) ∈ Ioo a b := by rwa [eqz]
  have hfA : g (lift y) ∈ scalarFiber A y.val := by
    have hmem : g (lift y) ∈ scalarFiber A (lift y).val ∩ Ioo c d := by rw [he]; simp
    exact hmem.1
  ext t'
  change (t' ∈ scalarFiber A y.val ∧ t' ∈ Ioo a b) ↔ t' = g (lift y)
  constructor
  · rintro ⟨hA, hV⟩
    apply (mem_singleton_iff (a := t') (b := g (lift y))).mp
    rw [← he]
    exact ⟨hA, (hab hV).2⟩
  · rintro rfl
    exact ⟨hfA, hfV⟩

private theorem normal_regular {A : Set (Fin n ⊕ Fin 1 → F)} (hA : Definable E A)
    (ho : IsOMinimal E) {x : Fin n → F} (hfin : (scalarFiber A x).Finite)
    (hbound : ∀ y, scalarFiber A y ⊆ Ioo (-1) 1)
    (hn : ∀ t ∈ Icc (-1) 1, NormalFiberPoint A x t) : RegularFiber A x := by
  classical
  let s := scalarFiber A x
  let _ : Fintype s := hfin.fintype
  obtain ⟨W, hW, hd⟩ := hfin.t2_separation
  choose U a b hU hxU htV hVW f hf he using fun i : s =>
    normal_through i.property (hn i (Ioo_subset_Icc_self (hbound x i.property)))
      (hW i).2 (hW i).1
  let R : Set (Fin n ⊕ Fin 1 → F) :=
    A ∩ {z | ∀ i : s, z (.inr 0) ∉ Ioo (a i) (b i)}
  have hR : Definable E R := dAnd hA
    (dFiniteAll fun i : s => dNot (interval_coordinates (Sum.inr 0 : Fin n ⊕ Fin 1) (a i) (b i)))
  have hRclosed : ∀ z ∈ closure R, z (.inr 0) ∈ Icc (-1 : F) 1 := by
    apply closure_minimal _ (isClosed_Icc.preimage (continuous_apply (Sum.inr 0 : Fin n ⊕ Fin 1)))
    intro z hz
    apply Ioo_subset_Icc_self
    apply hbound (z ∘ Sum.inl)
    change Sum.elim (z ∘ Sum.inl) (fun _ => z (.inr 0)) ∈ A
    have hfun : (fun _ : Fin 1 => z (.inr 0)) = z ∘ Sum.inr :=
      funext fun j => by rw [Fin.eq_zero j]; rfl
    rw [hfun, Sum.elim_comp_inl_inr]
    exact hz.1
  let Q : Set (Fin n → F) := {y | ∃ z : Fin 1 → F, Sum.elim y z ∈ closure R}
  have hQ : IsClosed Q := closed_projection E ho (definable_closure_sum hR) isClosed_closure
    ⟨1, fun z hz j => by rw [Fin.eq_zero j]; exact abs_le.mpr (hRclosed z hz)⟩
  have hnx : x ∉ Q := by
    rintro ⟨z, hz⟩
    let t := z 0
    have ht : t ∈ Icc (-1 : F) 1 := hRclosed _ hz
    have hz' : Sum.elim x (fun _ : Fin 1 => t) ∈ closure R := by
      have eqz : (fun _ : Fin 1 => t) = z := funext fun j => by rw [Fin.eq_zero j]
      rwa [eqz]
    have no_near {O : Set (Fin n → F)} {V : Set F} (hO : IsOpen O) (hV : IsOpen V)
        (hxO : x ∈ O) (htV' : t ∈ V)
        (hempty : ∀ y ∈ O, ∀ u ∈ V, u ∉ scalarFiber A y ∨
          ∃ i : s, u ∈ Ioo (a i) (b i)) : False := by
      let B : Set (Fin n ⊕ Fin 1 → F) := {z | z ∘ Sum.inl ∈ O ∧ z (.inr 0) ∈ V}
      have hB : IsOpen B := (hO.preimage (continuous_pi fun i =>
        continuous_apply (Sum.inl i : Fin n ⊕ Fin 1))).inter
        (hV.preimage (continuous_apply (Sum.inr 0 : Fin n ⊕ Fin 1)))
      obtain ⟨p, hp, hpR⟩ := mem_closure_iff_nhds.mp hz' B
        (hB.mem_nhds ⟨hxO, htV'⟩)
      rcases hempty (p ∘ Sum.inl) hp.1 (p (.inr 0)) hp.2 with hno | ⟨i, hi⟩
      · apply hno
        change Sum.elim (p ∘ Sum.inl) (fun _ => p (.inr 0)) ∈ A
        have hfun : (fun _ : Fin 1 => p (.inr 0)) = p ∘ Sum.inr :=
          funext fun j => by rw [Fin.eq_zero j]; rfl
        rw [hfun, Sum.elim_comp_inl_inr]
        exact hpR.1
      · exact hpR.2 i hi
    by_cases hts : t ∈ s
    · exact no_near isOpen_univ isOpen_Ioo trivial (htV ⟨t, hts⟩)
        (fun _ _ _ hu => Or.inr ⟨⟨t, hts⟩, hu⟩)
    · obtain ⟨l, r, c, d, hx, ht', hem | ⟨g, hg, hg'⟩⟩ := hn t ht
      · exact no_near (open_box l r) isOpen_Ioo hx ht' (fun y hy u hu => Or.inl
          fun h => (show u ∈ (∅ : Set F) from hem y hy ▸ ⟨h, hu⟩).elim)
      · have htx : (scalarFiber A x ∩ Ioo c d).Nonempty := by rw [hg' ⟨x, hx⟩]; simp
        -- A graph in the window need not pass through its center if the center
        -- is outside the fiber. Separate the center from the graph value.
        let x₀ : openBox l r := ⟨x, hx⟩
        have hgmem : g x₀ ∈ scalarFiber A x ∩ Ioo c d := by rw [hg' x₀]; simp
        have hne : t ≠ g x₀ := fun e => hts (e ▸ hgmem.1)
        obtain ⟨V, G, hVo, hGo, htV', hgG, hdis⟩ := t2_separation hne
        let O := Subtype.val '' (g ⁻¹' G)
        have hO : IsOpen O := (open_box l r).isOpenMap_subtype_val _ (hGo.preimage hg)
        exact no_near hO (hVo.inter isOpen_Ioo) ⟨x₀, hgG, rfl⟩ ⟨htV', ht'⟩
          (fun y ⟨y₀, hy₀, ey⟩ u hu => Or.inl fun h => by
            have hu' : u ∈ scalarFiber A y₀.val ∩ Ioo c d := ⟨ey ▸ h, hu.2⟩
            rw [hg' y₀, mem_singleton_iff] at hu'
            exact Set.disjoint_left.mp hdis hu.1 (hu' ▸ hy₀))
  obtain ⟨l, r, hx, hbox⟩ := box_inside
    (inter_mem (hQ.isOpen_compl.mem_nhds hnx)
      ((isOpen_iInter_of_finite hU).mem_nhds (mem_iInter.mpr hxU)))
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let branch (i : s) (y : openBox l r) : U i :=
    ⟨y.val, mem_iInter.mp (hbox y.property).2 i⟩
  have branch_mem (i : s) (y : openBox l r) :
      f i (branch i y) ∈ scalarFiber A y.val ∩ Ioo (a i) (b i) := by
    change f i (branch i y) ∈ scalarFiber A (branch i y).val ∩ Ioo (a i) (b i)
    rw [he i (branch i y)]
    exact mem_singleton _
  refine ⟨l, r, hx, Fintype.card s, fun i y => f (e.symm i) (branch (e.symm i) y),
    fun i => (hf _).comp (continuous_subtype_val.subtype_mk _), ?_, ?_⟩
  · intro y i j hij
    apply e.symm.injective
    by_contra hne
    change f (e.symm i) (branch (e.symm i) y) = f (e.symm j) (branch (e.symm j) y) at hij
    have hi := hVW (e.symm i) (branch_mem (e.symm i) y).2
    have hj := hVW (e.symm j) (branch_mem (e.symm j) y).2
    rw [← hij] at hj
    exact Set.disjoint_left.mp (hd (e.symm i).property (e.symm j).property
      (fun h => hne (Subtype.ext h))) hi hj
  · intro y
    ext t
    constructor
    · intro ht
      have h : ∃ i : s, t ∈ Ioo (a i) (b i) := by
        by_contra hh
        apply (hbox y.property).1
        refine ⟨fun _ => t, subset_closure (show Sum.elim y.val (fun _ => t) ∈ R from
          ⟨ht, fun i hi => hh ⟨i, hi⟩⟩)⟩
      obtain ⟨i, hi⟩ := h
      have ht' : t ∈ scalarFiber A (branch i y).val ∩ Ioo (a i) (b i) := ⟨ht, hi⟩
      rw [he i (branch i y), mem_singleton_iff] at ht'
      refine ⟨e i, ?_⟩
      change f (e.symm (e i)) (branch (e.symm (e i)) y) = t
      rwa [e.symm_apply_apply, eq_comm]
    · rintro ⟨i, rfl⟩
      exact (branch_mem (e.symm i) y).1

theorem regular_fiber_iff_normal : regularFiberStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n A hA hfin hbound x
  exact ⟨fun hx t _ => regular_normal hx t,
    normal_regular hA ho (hfin x) hbound⟩

open private dExistsScalar dScalarFiberApply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice

private abbrev DefPred {ι : Type*} (E : Expansion F) (P : (ι → F) → Prop) :=
  Definable E {x | P x}

private theorem dForallScalar {ι : Type*} {P : (ι → F) → F → Prop}
    (h : DefPred E (fun z : ι ⊕ Fin 1 → F => P (z ∘ Sum.inl) (z (.inr 0)))) :
    DefPred E (fun z => ∀ t, P z t) := by
  apply dCongr (dAll h)
  intro z
  change (∀ t, P z t) ↔ (∀ y : Fin 1 → F, P ((Sum.elim z y) ∘ Sum.inl) (y 0))
  rw [show (∀ y : Fin 1 → F, P ((Sum.elim z y) ∘ Sum.inl) (y 0)) ↔
      (∀ y : Fin 1 → F, P z (y 0)) by simp only [Sum.elim_comp_inl]]
  exact ⟨fun h y => h (y 0), fun h t => h (fun _ => t)⟩

private theorem dEqCoord {ι : Type*} (i j : ι) :
    DefPred E (fun z => z i = z j) :=
  dCongr (dAnd (dLe i j) (dLe j i)) fun _ => le_antisymm_iff

private theorem dFiberAt {ι : Type*} {A : Set (Fin n ⊕ Fin 1 → F)}
    (hA : Definable E A) (i : Fin n → ι) (j : ι) :
    DefPred E (fun z => z j ∈ scalarFiber A (z ∘ i)) :=
  dScalarFiberApply hA i j

private abbrev WindowParameters (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin 2

private def winBase (p : WindowParameters n → F) : Set (Fin n → F) :=
  openBox (p ∘ Sum.inl ∘ Sum.inl) (p ∘ Sum.inl ∘ Sum.inr)

private def winHeights (p : WindowParameters n → F) : Set F :=
  Ioo (p (.inr 0)) (p (.inr 1))

private def windowRelation (A : Set (Fin n ⊕ Fin 1 → F)) (p : WindowParameters n → F) :
    Set (Fin n ⊕ Fin 1 → F) :=
  {z | z ∘ Sum.inl ∈ winBase p ∧ z (.inr 0) ∈ scalarFiber A (z ∘ Sum.inl) ∧
    z (.inr 0) ∈ winHeights p}

private theorem dWindowRel {ι : Type*} {A : Set (Fin n ⊕ Fin 1 → F)} (hA : Definable E A)
    (p : WindowParameters n → ι) (y : Fin n → ι) (t : ι) :
    DefPred E (fun z => Sum.elim (z ∘ y) (fun _ => z t) ∈ windowRelation A (z ∘ p)) :=
  dAnd (dBox (p ∘ Sum.inl ∘ Sum.inl) (p ∘ Sum.inl ∘ Sum.inr) y)
    (dAnd (dFiberAt hA y t) (dAnd (dLt (p (.inr 0)) t) (dLt t (p (.inr 1)))))

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem window_eq_graph {A : Set (Fin n ⊕ Fin 1 → F)}
    {p : WindowParameters n → F} {f : winBase p → F}
    (he : ∀ y : winBase p, scalarFiber A y.val ∩ winHeights p = {f y}) :
    windowRelation A p = graph (fun y : winBase p => fun _ : Fin 1 => f y) := by
  ext z
  constructor
  · rintro ⟨hz, hza, hzv⟩
    let y : winBase p := ⟨z ∘ Sum.inl, hz⟩
    have ht : z (.inr 0) = f y := by
      apply mem_singleton_iff.mp
      rw [← he]
      exact ⟨hza, hzv⟩
    refine ⟨y, rfl, funext fun j => ?_⟩
    rw [Fin.eq_zero j]
    exact ht
  · rintro ⟨y, hy, hz⟩
    have hf : f y ∈ scalarFiber A y.val ∩ winHeights p := by rw [he]; simp
    have ht : z (.inr 0) = f y := congrFun hz 0
    exact ⟨hy ▸ y.property, hy.symm ▸ ht.symm ▸ hf.1, ht.symm ▸ hf.2⟩

private theorem normal_window_criterion {A : Set (Fin n ⊕ Fin 1 → F)}
    (p : WindowParameters n → F) :
    NormalWindow A (winBase p) (winHeights p) ↔
      (∀ y : Fin n ⊕ Fin 1 → F, y ∉ windowRelation A p) ∨
      ((∀ y ∈ winBase p, ∃! t : F, Sum.elim y (fun _ => t) ∈ windowRelation A p) ∧
       ∀ y ∈ windowRelation A p,
         graphLimit (windowRelation A p) (y ∘ Sum.inl) (y ∘ Sum.inr)) := by
  classical
  constructor
  · rintro (hem | ⟨f, hf, he⟩)
    · exact Or.inl fun y ⟨hy, hya, hyv⟩ =>
        (show y (.inr 0) ∈ (∅ : Set F) from hem _ hy ▸ ⟨hya, hyv⟩).elim
    · right
      refine ⟨?_, ?_⟩
      · intro y hy
        have aux (t : F) : Sum.elim y (fun _ => t) ∈ windowRelation A p ↔
            t ∈ scalarFiber A y ∩ winHeights p := ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
        simp only [aux, he ⟨y, hy⟩, mem_singleton_iff, existsUnique_eq]
      · intro z hz
        rw [window_eq_graph he] at hz ⊢
        obtain ⟨y, hy, hz⟩ := hz
        rw [hy, hz]
        exact (graphLimit_continuousAt_iff (fun y : winBase p => fun _ : Fin 1 => f y) y).2
          (continuous_pi (fun _ => hf)).continuousAt
  · rintro (hem | ⟨htot, hcont⟩)
    · exact Or.inl fun y hy => eq_empty_iff_forall_notMem.mpr fun t ht =>
        hem (Sum.elim y (fun _ => t)) ⟨hy, ht⟩
    · right
      let f : winBase p → F := fun y => (htot y y.property).choose
      have hf (y : winBase p) := (htot y y.property).choose_spec
      have he (y : winBase p) : scalarFiber A y.val ∩ winHeights p = {f y} := by
        ext t
        exact ⟨fun h => (hf y).2 t ⟨y.property, h⟩, fun h => by
          rw [mem_singleton_iff.mp h]; exact (hf y).1.2⟩
      refine ⟨f, continuous_iff_continuousAt.mpr fun y => ?_, he⟩
      have h := hcont _ (hf y).1
      change graphLimit (windowRelation A p) y.val (fun _ => f y) at h
      have h' : graphLimit (graph (fun y : winBase p => fun _ : Fin 1 => f y))
          y.val (fun _ => f y) := (congrArg (fun R => graphLimit R y.val (fun _ => f y))
            (window_eq_graph he)).mp h
      have g := (graphLimit_continuousAt_iff (fun y : winBase p => fun _ : Fin 1 => f y) y).1 h'
      exact (continuous_apply (0 : Fin 1)).continuousAt.comp g

private theorem definable_normal_window {A : Set (Fin n ⊕ Fin 1 → F)} (hA : Definable E A) :
    DefPred E (fun p : WindowParameters n → F => NormalWindow A (winBase p) (winHeights p)) := by
  let J := Fin n ⊕ Fin 1
  have dR : DefPred E (fun z : WindowParameters n ⊕ J → F =>
      z ∘ Sum.inr ∈ windowRelation A (z ∘ Sum.inl)) := by
    apply dCongr (dWindowRel hA Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr (Sum.inr 0)))
    intro z
    have he : (fun _ : Fin 1 => z (Sum.inr (Sum.inr 0))) = z ∘ Sum.inr ∘ Sum.inr :=
      funext fun j => by rw [Fin.eq_zero j]; rfl
    change _ ↔ Sum.elim (z ∘ Sum.inr ∘ Sum.inl) _ ∈ _
    rw [he]
    exact congrArg (fun q => q ∈ windowRelation A (z ∘ Sum.inl))
      (Sum.elim_comp_inl_inr (z ∘ Sum.inr)).symm |>.to_iff
  have emptyD := dAll (dNot dR)
  let I := WindowParameters n ⊕ Fin n
  let test (z : I → F) (t : F) :=
    Sum.elim (z ∘ Sum.inr) (fun _ => t) ∈ windowRelation A (z ∘ Sum.inl)
  have totalD : DefPred E (fun p : WindowParameters n → F =>
      ∀ y : Fin n → F, y ∈ winBase p → ∃! t, test (Sum.elim p y) t) := by
    have inner : DefPred E (fun z : I → F => ∃! t, test z t) := by
      apply dCongr (dExistsScalar (P := fun z : I → F => fun t =>
        test z t ∧ ∀ t', test z t' → t' = t) ?_) (fun _ => Iff.rfl)
      apply dAnd
      · exact dWindowRel hA (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) (Sum.inr 0)
      · apply dForallScalar (P := fun z : I ⊕ Fin 1 → F => fun t' =>
          test (z ∘ Sum.inl) t' → t' = z (Sum.inr 0))
        exact dImp (dWindowRel hA (Sum.inl ∘ Sum.inl ∘ Sum.inl)
          (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inr 0))
          (dEqCoord (Sum.inr 0) (Sum.inl (Sum.inr 0)))
    apply dCongr (dAll (dImp (dBox (fun i : Fin n => Sum.inl (Sum.inl (Sum.inl i)))
      (fun i => Sum.inl (Sum.inl (Sum.inr i))) Sum.inr) inner))
    intro p
    rfl
  have dl := definable_limit_family E dR
  have contD := dAll (dImp dR dl)
  have hall := dOr emptyD (dAnd totalD contD)
  apply dCongr hall
  intro p
  rw [normal_window_criterion]
  -- All extra coordinate blocks are bound by the displayed quantifiers.
  have hfiber (p : WindowParameters n → F) :
      fiber {z : WindowParameters n ⊕ J → F | z ∘ Sum.inr ∈ windowRelation A (z ∘ Sum.inl)} p
        = windowRelation A p := by
    ext y
    change (Sum.elim p y ∘ Sum.inr ∈ windowRelation A (Sum.elim p y ∘ Sum.inl)) ↔ _
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Sum.elim_comp_inr, Sum.elim_comp_inl, hfiber, test]
  rfl

private theorem definable_normal {A : Set (Fin n ⊕ Fin 1 → F)} (hA : Definable E A) :
    DefPred E (fun z : Fin n ⊕ Fin 1 → F =>
      NormalFiberPoint A (z ∘ Sum.inl) (z (.inr 0))) := by
  have h := dEx (ι := Fin n ⊕ Fin 1) (κ := WindowParameters n) (dAnd
    (dBox (fun i : Fin n => Sum.inr (Sum.inl (Sum.inl i)))
      (fun i => Sum.inr (Sum.inl (Sum.inr i))) (Sum.inl ∘ Sum.inl))
    (dAnd (dAnd (dLt (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inr 0)))
      (dLt (Sum.inl (Sum.inr 0)) (Sum.inr (Sum.inr 1))))
      (dPull (definable_normal_window hA) Sum.inr)))
  apply dCongr h
  intro z
  change NormalFiberPoint A (z ∘ Sum.inl) (z (.inr 0)) ↔
    ∃ p : WindowParameters n → F,
      z ∘ Sum.inl ∈ winBase p ∧ z (.inr 0) ∈ winHeights p ∧
      NormalWindow A (winBase p) (winHeights p)
  constructor
  · rintro ⟨l, r, a, b, hx, ht, hw⟩
    exact ⟨Sum.elim (Sum.elim l r) ![a,b], hx, ht, hw⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, _, _, _, hp⟩

private theorem dBoundedHeight {ι : Type*} (i : ι) :
    DefPred E (fun z => z i ∈ Icc (-1 : F) 1) :=
  dAnd (scalar_le (scalar_const (-1)) (scalar_coord i))
    (scalar_le (scalar_coord i) (scalar_const 1))

private theorem definable_regular {A : Set (Fin n ⊕ Fin 1 → F)}
    (hA : Definable E A) (ho : IsOMinimal E) (hfin : ∀ x, (scalarFiber A x).Finite)
    (hbound : ∀ x, scalarFiber A x ⊆ Ioo (-1) 1) :
    Definable E {x | RegularFiber A x} :=
  dCongr (dForallScalar (dImp (dBoundedHeight (Sum.inr 0)) (definable_normal hA)))
    (regular_fiber_iff_normal E ho A hA hfin hbound)

private def badGap (A : Set (Fin n ⊕ Fin 1 → F)) (x : Fin n → F)
    (v : Fin 3 → F) : Prop :=
  v 1 ∈ Icc (-1) 1 ∧ ¬ NormalFiberPoint A x (v 1) ∧
    v 1 ∈ Ioo (v 0) (v 2) ∧
    ∀ t ∈ scalarFiber A x, t ∈ Ioo (v 0) (v 2) → t = v 1

private theorem definable_bad_gap {A : Set (Fin n ⊕ Fin 1 → F)} (hA : Definable E A) :
    DefPred E (fun z : Fin n ⊕ Fin 3 → F => badGap A (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  have hn := dPull (definable_normal hA)
    (Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr (1 : Fin 3)))
  have hn' : DefPred E (fun z : Fin n ⊕ Fin 3 → F =>
      NormalFiberPoint A (z ∘ Sum.inl) (z (Sum.inr 1))) := hn
  refine dAnd (dBoundedHeight (Sum.inr 1)) (dAnd (dNot hn') (dAnd
    (dAnd (dLt (Sum.inr 0) (Sum.inr 1)) (dLt (Sum.inr 1) (Sum.inr 2))) ?_))
  apply dForallScalar (P := fun (z : Fin n ⊕ Fin 3 → F) (t : F) =>
    t ∈ scalarFiber A (z ∘ Sum.inl) → t ∈ Ioo (z (Sum.inr 0)) (z (Sum.inr 2)) →
      t = z (Sum.inr 1))
  exact dImp (dFiberAt hA (Sum.inl ∘ Sum.inl) (Sum.inr 0))
    (dImp (dAnd (dLt (Sum.inl (Sum.inr 0)) (Sum.inr 0))
      (dLt (Sum.inr 0) (Sum.inl (Sum.inr 2)))) (dEqCoord (Sum.inr 0) (Sum.inl (Sum.inr 1))))

omit [IsRealClosed F] in
private theorem bad_gap_exists {A : Set (Fin n ⊕ Fin 1 → F)} {x : Fin n → F}
    (hf : (scalarFiber A x).Finite)
    (h : ∃ t ∈ Icc (-1 : F) 1, ¬ NormalFiberPoint A x t) :
    ∃ v, badGap A x v := by
  obtain ⟨t, ht, hn⟩ := h
  have hc : IsClosed (scalarFiber A x \ {t}) := (hf.subset sdiff_subset).isClosed
  obtain ⟨a, b, ht', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.isOpen_compl.mem_nhds (by simp : t ∈ (scalarFiber A x \ {t})ᶜ))
  refine ⟨![a, t, b], ht, hn, ht', fun s hs hI => ?_⟩
  by_contra hne
  exact hab hI ⟨hs, hne⟩

private theorem graph_coordinates {m : ℕ} {S : Set (Fin n → F)}
    {g : S → Fin m → F} (hg : DefinableMap E g) (i : Fin m) :
    DefinableScalarMap E (fun x => g x i) := by
  have H := dEx (ι := Fin n ⊕ Fin 1) (κ := Fin m)
    (dAnd
      (dPull (P := fun z => z ∈ graph g) hg (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr))
      (dEqCoord (Sum.inr i) (Sum.inl (Sum.inr 0))))
  apply dCongr H
  intro z
  change (∃ x : S, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (fun _ : Fin 1 => g x i)) ↔
    ∃ v : Fin m → F, Sum.elim (z ∘ Sum.inl) v ∈ graph g ∧ v i = z (.inr 0)
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, (congrFun he 0).symm⟩
  · rintro ⟨v, ⟨x, hx, hv⟩, he⟩
    refine ⟨x, hx, funext fun j => ?_⟩
    rw [Fin.eq_zero j, ← show v = g x from hv, he]
    rfl

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem graph_point_mem {m : ℕ} {S : Set (Fin n → F)} (g : S → Fin m → F)
    (x : S) : Sum.elim x.val (g x) ∈ graph g :=
  ⟨x, rfl, rfl⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem marked_cell {d : CylindricalDecomposition F n}
    {marked : Set (Set (Fin n → F))} (hd : Compatible d marked)
    {S : Set (Fin n → F)} (hS : S ∈ marked) (c : d.1)
    {x : Fin n → F} (hxc : x ∈ c.val.carrier) (hxS : x ∈ S) :
    c.val.carrier ⊆ S := by
  obtain ⟨cells, hcells, heq⟩ := hd S hS
  rw [heq] at hxS ⊢
  obtain ⟨c', hc', hxc'⟩ := hxS
  let j : d.1 := ⟨c', hcells hc'⟩
  have h : c = j := (decompositionPartition d x).unique hxc (show x ∈ j.val.carrier from hxc')
  have hv : c.val = c' := congrArg Subtype.val h
  exact fun y hy => ⟨c', hc', hv ▸ hy⟩

omit [IsRealClosed F] in
private theorem normal_from_gap {A : Set (Fin n ⊕ Fin 1 → F)}
    {S : Set (Fin n → F)} (hS : IsOpen S) {x : S} {g : S → Fin 3 → F}
    (hg : ∀ i, Continuous (fun y => g y i))
    (hgap : ∀ y : S, g y 1 ∈ Ioo (g y 0) (g y 2) ∧
      ∀ t ∈ scalarFiber A y.val, t ∈ Ioo (g y 0) (g y 2) → t = g y 1)
    (hmem : (∀ y : S, g y 1 ∈ scalarFiber A y.val) ∨
      (∀ y : S, g y 1 ∉ scalarFiber A y.val)) :
    NormalFiberPoint A x.val (g x 1) := by
  obtain ⟨a, ha₀, ha₁⟩ := exists_between (hgap x).1.1
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (hgap x).1.2
  let V : Set S := {y | g y 0 < a ∧ g y 1 ∈ Ioo a b ∧ b < g y 2}
  have hV : IsOpen V := (isOpen_lt (hg 0) continuous_const).inter
    ((isOpen_Ioo.preimage (hg 1)).inter (isOpen_lt continuous_const (hg 2)))
  let O := Subtype.val '' V
  have hO : IsOpen O := hS.isOpenMap_subtype_val _ hV
  have hxO : x.val ∈ O := ⟨x, ⟨ha₀, ⟨ha₁, hb₁⟩, hb₂⟩, rfl⟩
  let lift : O → S := fun y => ⟨y.val, by obtain ⟨z, _, hz⟩ := y.property; exact hz ▸ z.property⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hlift (y : O) : lift y ∈ V := by
    obtain ⟨z, hz, hzy⟩ := y.property
    exact (show lift y = z from Subtype.ext hzy.symm).symm ▸ hz
  have hsub (y : O) (t : F) (ht : t ∈ scalarFiber A y.val ∩ Ioo a b) :
      t = g (lift y) 1 :=
    (hgap (lift y)).2 t ht.1 ⟨(hlift y).1.trans ht.2.1, ht.2.2.trans (hlift y).2.2⟩
  apply normal_of_open hO hxO ⟨ha₁, hb₁⟩
  rcases hmem with hyes | hno
  · refine Or.inr ⟨fun y => g (lift y) 1, (hg 1).comp hLift, fun y => ?_⟩
    ext t
    exact ⟨hsub y t, fun h => (mem_singleton_iff.mp h).symm ▸ ⟨hyes (lift y), (hlift y).2.1⟩⟩
  · exact Or.inl fun y hy => eq_empty_iff_forall_notMem.mpr fun t ht =>
      hno (lift ⟨y, hy⟩) (hsub ⟨y, hy⟩ t ht ▸ ht.1)

private theorem dense_regular {A : Set (Fin n ⊕ Fin 1 → F)} (hA : Definable E A)
    (ho : IsOMinimal E) (hfin : ∀ x, (scalarFiber A x).Finite)
    (hbound : ∀ x, scalarFiber A x ⊆ Ioo (-1) 1) (hP : P E n) :
    Dense {x | RegularFiber A x} := by
  classical
  let B : Set (Fin n → F) := {x | ¬ RegularFiber A x}
  have hB : Definable E B := dNot (definable_regular hA ho hfin hbound)
  have hex (x : Fin n → F) (hx : x ∈ B) : ∃ v, badGap A x v := by
    apply bad_gap_exists (hfin x)
    by_contra hh
    apply hx
    exact (regular_fiber_iff_normal E ho A hA hfin hbound x).2 (by push Not at hh; exact hh)
  obtain ⟨g, hg, hgap⟩ := definable_choice E ho hB (definable_bad_gap hA) hex
  change ∀ x : B, badGap A x.val (g x) at hgap
  let M : Set (Fin n → F) := {x | ∃ v : Fin 3 → F,
    Sum.elim x v ∈ graph g ∧ v 1 ∈ scalarFiber A x}
  have hM : Definable E M := dEx (dAnd (P := fun z => z ∈ graph g) hg
    (dFiberAt hA Sum.inl (Sum.inr (1 : Fin 3))))
  have m_iff (x : B) : x.val ∈ M ↔ g x 1 ∈ scalarFiber A x.val := by
    constructor
    · rintro ⟨v, ⟨y, hy, hv⟩, ht⟩
      have hxy : x = y := Subtype.ext hy
      change v = g y at hv
      simpa only [hxy, hv] using ht
    · exact fun h => ⟨g x, graph_point_mem g x, h⟩
  obtain ⟨d, _, hcompat, hcont⟩ :=
    hP {M} (finite_singleton _) (by simpa using hM) 3 (fun _ => B)
      (fun i (x : B) => g x i) (fun _ => hB) (graph_coordinates hg)
  apply dense_iff_inter_open.mpr
  intro O hO hOne
  by_contra hnone
  obtain ⟨x, hxO, c, hc, hxc⟩ := (full_cells_dense d).inter_open_nonempty O hO hOne
  have hxB : x ∈ B := fun h => hnone ⟨x, hxO, h⟩
  have hcB : c.val.carrier ⊆ B := marked_cell hcompat (Or.inr ⟨0, rfl⟩) c hxc hxB
  let S := c.val.carrier
  have hS : IsOpen S := (cell_interior d c).2.1 hc
  let lift : S → B := fun y => ⟨y.val, hcB y.property⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hcg (i : Fin 3) : Continuous (fun y : S => g (lift y) i) :=
    (hcont i c c.property).comp_continuous hLift (fun y => y.property)
  let x₀ : S := ⟨x, hxc⟩
  have hxgap := hgap (lift x₀)
  apply hxgap.2.1
  apply normal_from_gap hS (x := x₀) (g := g ∘ lift) hcg
    (fun y => (hgap (lift y)).2.2)
  by_cases hm : x ∈ M
  · have hsub := marked_cell hcompat (Or.inl (mem_singleton M)) c hxc hm
    exact Or.inl fun y => (m_iff (lift y)).1 (hsub y.property)
  · right
    intro y hy
    have hsub := marked_cell hcompat (Or.inl (mem_singleton M)) c y.property ((m_iff (lift y)).2 hy)
    exact hm (hsub hxc)

/-- The scalar fiber in split coordinates agrees with the last-coordinate
fiber used by the cylindrical decomposition interfaces. -/
theorem scalarFiber_snoc {K : Type u} (A : Set (Fin (n + 1) → K)) (x : Fin n → K) :
    scalarFiber {z | z ∘ finSumFinEquiv.symm ∈ A} x = {t | Fin.snoc x t ∈ A} := by
  ext t
  change (Sum.elim x (fun _ : Fin 1 => t) ∘ finSumFinEquiv.symm ∈ A) ↔ Fin.snoc x t ∈ A
  have h : Sum.elim x (fun _ : Fin 1 => t) ∘ finSumFinEquiv.symm = Fin.snoc x t := by
    funext j
    obtain ⟨i | i, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).surjective j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [finSumFinEquiv_apply_left]
      exact (@Fin.snoc_castSucc n (fun _ => K) t x i).symm
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [Fin.eq_zero i, finSumFinEquiv_apply_right]
      exact (@Fin.snoc_last n (fun _ => K) t x).symm
  rw [h]

theorem regular_fiber_locus : regularFiberLocusStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n _ _ hP A hA hfin hbound
  exact ⟨definable_regular hA ho hfin hbound, regular_open,
    dense_regular hA ho hfin hbound hP⟩

end JointGeometry.GEO13
