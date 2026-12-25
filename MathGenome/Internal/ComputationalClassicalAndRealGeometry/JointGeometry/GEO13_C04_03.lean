import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DimensionRules
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C04_03

namespace JointGeometry.GEO13

open Set
open Specs.JointGeometry.GEO13_C04_03
open Specs.JointGeometry.GEO13_CellGeometry (HasBaseLevel slice)

open private dAnd dCongr dPull dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dCoordinateEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
open private compatible_cell_subset definable_cell_carrier one_marked
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep

universe u v w i j

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

theorem definable_dimension_rules : dimensionRulesStatement.{u,v,w} :=
  ⟨intrinsicDimension_empty, intrinsic_dimension_decomposition,
    intrinsic_dimension_bijection, intrinsic_dimension_image, intrinsic_dimension_finite_union⟩

private theorem definable_coordinate_map {ι : Type i} {κ : Type j} [Finite κ]
    (p : κ → ι) {X : Set (ι → F)} (hX : Definable E X) :
    DefinableMap E (fun x : X => x.val ∘ p) := by
  apply dCongr (dAnd (dPull hX Sum.inl)
    (dFiniteAll fun k : κ => dCoordinateEq (E := E) (Sum.inr k) (Sum.inl (p k))))
  intro z
  change (∃ x : X, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = x.val ∘ p) ↔
    z ∘ Sum.inl ∈ X ∧ ∀ k, z (Sum.inr k) = z (Sum.inl (p k))
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨hx.symm ▸ x.property, fun k =>
      (congrFun he k).trans (congrFun hx (p k)).symm⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨_, hx⟩, rfl, funext he⟩

private theorem admits_transfer {ι : Type i} {κ : Type j} [Finite ι]
    {s : Set (ι → F)} {t : Set (κ → F)} (a : s ≃ t)
    (ha : DefinableMap E (fun x => (a x).val)) {k : ℕ}
    (h : AdmitsDefinableInjection E s k) : AdmitsDefinableInjection E t k := by
  obtain ⟨g, hg, hi, hr⟩ := h
  exact ⟨fun x => (a ⟨g x, hr x⟩).val, definable_composition E hg ha hr,
    fun x y hxy => hi (congrArg Subtype.val (a.injective (Subtype.ext hxy))),
    fun x => (a ⟨g x, hr x⟩).property⟩

private theorem dimension_equiv {ι : Type i} {κ : Type j} [Finite ι] [Finite κ]
    {X : Set (ι → F)} {Y : Set (κ → F)} (e : X ≃ Y)
    (he : DefinableMap E (fun x => (e x).val)) :
    intrinsicDimension E X = intrinsicDimension E Y := by
  have hinv : DefinableMap E (fun y => (e.symm y).val) := by
    apply dCongr (dPull he (@Sum.swap ι κ))
    intro z
    change (∃ y : Y, z ∘ Sum.inl = y.val ∧ z ∘ Sum.inr = (e.symm y).val) ↔
      (∃ x : X, z ∘ Sum.inr = x.val ∧ z ∘ Sum.inl = (e x).val)
    constructor
    · rintro ⟨y, hy, hx⟩
      exact ⟨e.symm y, hx, by simpa using hy⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨e x, hy, by simpa using hx⟩
  have h : {k | AdmitsDefinableInjection E X k} = {k | AdmitsDefinableInjection E Y k} :=
    Set.ext fun _ => ⟨admits_transfer e he, admits_transfer e.symm hinv⟩
  unfold intrinsicDimension Specs.JointGeometry.GEO13_Dimension.intrinsicDimension
  rw [h]

private theorem dimension_reindex {ι : Type i} {κ : Type j} [Finite ι] [Finite κ]
    (p : ι ≃ κ) {X : Set (ι → F)} (hX : Definable E X) :
    intrinsicDimension E {z : κ → F | z ∘ p ∈ X} = intrinsicDimension E X := by
  let e : {z : κ → F | z ∘ p ∈ X} ≃ X :=
    { toFun := fun z => ⟨z.val ∘ p, z.property⟩
      invFun := fun x => ⟨x.val ∘ p.symm, by simp [Function.comp_def, x.property]⟩
      left_inv := fun z => Subtype.ext (funext fun k => congrArg z.val (p.apply_symm_apply k))
      right_inv := fun x => Subtype.ext (funext fun k => congrArg x.val (p.symm_apply_apply k)) }
  exact dimension_equiv e (definable_coordinate_map p (dPull hX p))

private theorem base_definable {m n : ℕ} {B : CylindricalDecomposition F m}
    {T : CylindricalDecomposition F (m + n)} (h : HasBaseLevel B n T)
    (hT : IsDefinableDecomposition E T) : IsDefinableDecomposition E B := by
  induction h with
  | zero => exact hT
  | succ _ _ ih => exact ih hT.1

/-- Dimension of a finite union of cells, with the empty supremum interpreted as bottom. -/
private theorem cell_union_dimension (ho : IsOMinimal E) {n : ℕ}
    {D : CylindricalDecomposition F n} (hD : IsDefinableDecomposition E D)
    {α : Type*} [Finite α] (c : α → D.1) :
    intrinsicDimension E (⋃ a, (c a).val.carrier) =
      sSup (range (fun a => ((c a).val.dimension : WithBot ℕ))) := by
  let g := fun a => (c a).val.carrier
  have h := intrinsic_dimension_finite_union E ho (range g) (finite_range g) (by
    rintro _ ⟨a, rfl⟩
    exact definable_cell_carrier hD (c a))
  change intrinsicDimension E (⋃₀ range g) = sSup (intrinsicDimension E '' range g) at h
  rw [sUnion_range, ← Set.range_comp'] at h
  refine h.trans (congrArg (fun f => sSup (range f)) ?_)
  funext a
  exact intrinsic_dimension_cell E ho D hD (c a)

private theorem dimension_sup_eq {α : Type*} [Finite α] (f : α → ℕ) {d : ℕ} :
    sSup (range (fun a => (f a : WithBot ℕ))) = (d : WithBot ℕ) ↔
      (∃ a, f a = d) ∧ ∀ a, f a ≤ d := by
  let g := fun a => (f a : WithBot ℕ)
  have hbound := (finite_range g).bddAbove
  constructor
  · intro h
    have hn : (range g).Nonempty := by
      by_contra hn
      have hempty := not_nonempty_iff_eq_empty.mp hn
      change sSup (range g) = (d : WithBot ℕ) at h
      rw [hempty, csSup_empty] at h
      exact WithBot.bot_ne_coe h
    obtain ⟨a, ha⟩ := hbound.exists_isGreatest_of_nonempty hn
    have hs : sSup (range g) = a := ha.isLUB.csSup_eq hn
    have he : a = (d : WithBot ℕ) := hs.symm.trans h
    obtain ⟨k, hk⟩ := ha.1
    exact ⟨⟨k, WithBot.coe_eq_coe.mp (hk.trans he)⟩, fun l =>
      WithBot.coe_le_coe.mp ((ha.2 (mem_range_self l)).trans_eq he)⟩
  · rintro ⟨⟨a, ha⟩, hbound'⟩
    apply le_antisymm
    · apply csSup_le'
      rintro _ ⟨b, rfl⟩
      exact WithBot.coe_le_coe.mpr (hbound' b)
    · exact le_csSup hbound ⟨a, congrArg (fun k : ℕ => (k : WithBot ℕ)) ha⟩

private theorem slice_dimension (ho : IsOMinimal E) {m n : ℕ}
    {B : CylindricalDecomposition F m} {T : CylindricalDecomposition F (m + n)}
    (hlevel : HasBaseLevel B n T) (hT : IsDefinableDecomposition E T)
    {A : Set (Fin (m + n) → F)} (hA : Compatible T {A}) (b : B.1)
    (p : b.val.carrier) :
    let C := {c : T.1 | (fun z => z ∘ Fin.castAdd n) '' c.val.carrier = b.val.carrier ∧
      c.val.carrier ⊆ A}
    intrinsicDimension E (slice p.val A) =
      sSup (range (fun c : C => ((c.val.val.dimension - b.val.dimension : ℕ) : WithBot ℕ))) := by
  classical
  intro C
  let over := {c : T.1 | (fun z => z ∘ Fin.castAdd n) '' c.val.carrier = b.val.carrier}
  obtain ⟨D, hD, e, he, hnone⟩ := fiber_cells E B T hlevel hT b p
  let f : C → D.1 := fun c => e ⟨c.val, c.property.1⟩
  have hcover : slice p.val A = ⋃ c, (f c).val.carrier := by
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨c, hc, _⟩ := decompositionPartition T (Fin.append p.val y)
      have hc' : c ∈ over := by
        by_contra hn
        have hm : y ∈ slice p.val c.val.carrier := hc
        rw [hnone c hn] at hm
        exact hm
      let ca : C := ⟨c, hc', compatible_cell_subset hA (mem_singleton A) c hc hy⟩
      exact ⟨ca, (he ⟨c, hc'⟩).1.symm ▸ hc⟩
    · rintro ⟨c, hc⟩
      apply c.property.2
      have hcell := (he ⟨c.val, c.property.1⟩).1
      change y ∈ (f c).val.carrier at hc
      change (f c).val.carrier = slice p.val c.val.val.carrier at hcell
      rwa [hcell] at hc
  let : Finite T.1 := (decompositionFinite T).to_subtype
  rw [hcover, cell_union_dimension ho hD f]
  apply congrArg (fun g => sSup (range g))
  funext c
  have hd := (he ⟨c.val, c.property.1⟩).2
  change (f c).val.dimension + b.val.dimension = c.val.val.dimension at hd
  congr 1
  omega

private theorem family_dimension_fin (ho : IsOMinimal E) {m n : ℕ}
    (A : Set (Fin (m + n) → F)) (hA : Definable E A) :
    (∀ d : WithBot ℕ, Definable E {p | intrinsicDimension E (slice p A) = d}) ∧
    ∀ d : ℕ,
      let S := {p | intrinsicDimension E (slice p A) = (d : WithBot ℕ)}
      S.Nonempty →
        intrinsicDimension E (A ∩ {z | z ∘ Fin.castAdd n ∈ S}) =
          intrinsicDimension E S + (d : WithBot ℕ) := by
  classical
  obtain ⟨T, hT, hcompat⟩ := one_marked (cell_decomposition E ho (m + n)) hA
  obtain ⟨B, hlevels⟩ := exists_base_level (m := m) (k := n) T
  have hB := base_definable hlevels hT
  let : Finite B.1 := (decompositionFinite B).to_subtype
  let : Finite T.1 := (decompositionFinite T).to_subtype
  let C := fun b : B.1 =>
    {c : T.1 | (fun z => z ∘ Fin.castAdd n) '' c.val.carrier = b.val.carrier ∧
      c.val.carrier ⊆ A}
  let r := fun b : B.1 => sSup (range (fun c : C b =>
    ((c.val.val.dimension - b.val.dimension : ℕ) : WithBot ℕ)))
  have hr (b : B.1) (p : b.val.carrier) :
      intrinsicDimension E (slice p.val A) = r b :=
    slice_dimension ho hlevels hT hcompat b p
  let Good := fun d : WithBot ℕ => {b : B.1 | r b = d}
  have hS (d : WithBot ℕ) :
      {p | intrinsicDimension E (slice p A) = d} = ⋃ b : Good d, b.val.val.carrier := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hp
      obtain ⟨b, hb, _⟩ := decompositionPartition B p
      exact ⟨⟨b, (hr b ⟨p, hb⟩).symm.trans hp⟩, hb⟩
    · rintro ⟨b, hb⟩
      exact (hr b.val ⟨p, hb⟩).trans b.property
  constructor
  · intro d
    rw [hS d]
    exact (definable_finite_boolean E _ (fun b : Good d => definable_cell_carrier hB b.val)).2
  · intro d S hne
    let G := Good (d : WithBot ℕ)
    let P := (b : G) × C b.val
    let proj : (Fin (m + n) → F) → (Fin m → F) := fun z => z ∘ Fin.castAdd n
    have hS' : S = ⋃ b : G, b.val.val.carrier := hS d
    have htotal : A ∩ {z | proj z ∈ S} = ⋃ q : P, q.2.val.val.carrier := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hz, hp⟩
        obtain ⟨b, hb⟩ := mem_iUnion.mp (hS' ▸ hp)
        obtain ⟨c, hc, _⟩ := decompositionPartition T z
        have hc' : proj '' c.val.carrier = b.val.val.carrier := by
          by_contra hn
          obtain ⟨D, hD, e, he, hnone⟩ := fiber_cells E B T hlevels hT b.val ⟨proj z, hb⟩
          have hy : z ∘ Fin.natAdd m ∈ slice (proj z) c.val.carrier := by
            change Fin.append (fun i => z (Fin.castAdd n i))
              (fun i => z (Fin.natAdd m i)) ∈ c.val.carrier
            rw [Fin.append_castAdd_natAdd]
            exact hc
          rw [hnone c hn] at hy
          exact hy
        exact ⟨⟨b, ⟨c, hc', compatible_cell_subset hcompat (mem_singleton A) c hc hz⟩⟩, hc⟩
      · rintro ⟨q, hq⟩
        have hp : proj z ∈ q.1.val.val.carrier := q.2.property.1 ▸ mem_image_of_mem proj hq
        exact ⟨q.2.property.2 hq, hS'.symm ▸ mem_iUnion.mpr ⟨q.1, hp⟩⟩
    obtain ⟨k, _, hk⟩ := intrinsic_dimension_attained E ho hne
    change intrinsicDimension E S = (k : WithBot ℕ) at hk
    have hbase := (cell_union_dimension ho hB (fun b : G => b.val)).symm.trans
      ((congrArg (intrinsicDimension E) hS').symm.trans hk)
    obtain ⟨⟨bmax, hbmax⟩, hb_le⟩ := (dimension_sup_eq _).mp hbase
    have hfib (b : G) :
        (∃ c : C b.val, c.val.val.dimension - b.val.val.dimension = d) ∧
        ∀ c : C b.val, c.val.val.dimension - b.val.val.dimension ≤ d :=
      (dimension_sup_eq _).mp b.property
    have hstep (b : G) (c : C b.val) :
        c.val.val.dimension - b.val.val.dimension + b.val.val.dimension = c.val.val.dimension := by
      obtain ⟨p, hp⟩ := decompositionCellNonempty B b.val
      obtain ⟨D, hD, e, he, _⟩ := fiber_cells E B T hlevels hT b.val ⟨p, hp⟩
      have heq : (e ⟨c.val, c.property.1⟩).val.dimension + b.val.val.dimension =
          c.val.val.dimension := (he ⟨c.val, c.property.1⟩).2
      omega
    obtain ⟨cmax, hcmax⟩ := (hfib bmax).1
    rw [htotal, cell_union_dimension ho hT (fun q : P => q.2.val), hk]
    change _ = ((k + d : ℕ) : WithBot ℕ)
    apply (dimension_sup_eq _).mpr
    refine ⟨⟨⟨bmax, cmax⟩, ?_⟩, ?_⟩
    · have hs := hstep bmax cmax
      change cmax.val.val.dimension = k + d
      omega
    · intro q
      have hs := hstep q.1 q.2
      have hb := hb_le q.1
      have hc := (hfib q.1).2 q.2
      change q.2.val.val.dimension ≤ k + d
      omega

theorem family_dimension_formula : familyDimensionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n A hA
  let p : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let A' := {z : Fin (m + n) → F | z ∘ p ∈ A}
  have hA' : Definable E A' := dPull hA p
  have hf (x : Fin m → F) : slice x A' = familyFiber A x := by
    ext y
    change (Fin.append x y ∘ p ∈ A) ↔ Sum.elim x y ∈ A
    rw [show Fin.append x y ∘ p = Sum.elim x y from Fin.append_comp_sumElim]
  obtain ⟨hdef, hdim⟩ := family_dimension_fin ho A' hA'
  refine ⟨fun d => by simpa only [hf] using hdef d, ?_⟩
  intro d S hs
  have hr : {z : Fin (m + n) → F | z ∘ p ∈ restrictFamily A S} =
      A' ∩ {z | z ∘ Fin.castAdd n ∈ S} := rfl
  have hd : Definable E (restrictFamily A S) := dAnd hA
    (dPull (by simpa only [hf] using hdef (d : WithBot ℕ)) Sum.inl)
  change intrinsicDimension E (restrictFamily A S) = intrinsicDimension E S + (d : WithBot ℕ)
  rw [← dimension_reindex p hd, hr]
  simpa only [hf] using hdim d (by simpa only [hf] using hs)

theorem map_dimension_formula : mapDimensionStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n X f hf
  let A : Set ((Fin m ⊕ Fin n) → F) :=
    {z | ∃ a : X, z ∘ Sum.inr = a.val ∧ z ∘ Sum.inl = f a}
  have hA : Definable E A := dPull hf Sum.swap
  have hfiber (y : Fin m → F) : familyFiber A y = mapFiber f y := by
    ext x
    change (∃ a : X, x = a.val ∧ y = f a) ↔ (∃ a : X, a.val = x ∧ f a = y)
    simp only [eq_comm (a := x), eq_comm (a := y)]
  obtain ⟨hdef, hdim⟩ := family_dimension_formula E ho A hA
  refine ⟨fun d => by simpa only [hfiber] using hdef d, ?_⟩
  intro d S hS
  let R := restrictFamily A S
  let Y := {x | ∃ a : X, a.val = x ∧ f a ∈ S}
  have hR : Definable E R := dAnd hA
    (dPull (by simpa only [hfiber] using hdef (d : WithBot ℕ)) Sum.inl)
  let g : R → Y := fun z =>
    ⟨z.val ∘ Sum.inr, by
      obtain ⟨a, ha, hf'⟩ := z.property.1
      exact ⟨a, ha.symm, hf' ▸ z.property.2⟩⟩
  have hbij : Function.Bijective g := by
    constructor
    · intro z z' hh
      obtain ⟨a, ha, hf'⟩ := z.property.1
      obtain ⟨a', ha', hf''⟩ := z'.property.1
      have hright : z.val ∘ Sum.inr = z'.val ∘ Sum.inr := congrArg Subtype.val hh
      have haa : a = a' := Subtype.ext (ha.symm.trans (hright.trans ha'))
      apply Subtype.ext
      funext i
      cases i with
      | inl i => exact congrFun (hf'.trans ((congrArg f haa).trans hf''.symm)) i
      | inr i => exact congrFun hright i
    · rintro ⟨x, a, ha, hs⟩
      refine ⟨⟨Sum.elim (f a) a.val, ⟨⟨a, rfl, rfl⟩, hs⟩⟩, Subtype.ext ha⟩
  let e : R ≃ Y := Equiv.ofBijective g hbij
  have he : DefinableMap E (fun z => (e z).val) :=
    definable_coordinate_map Sum.inr hR
  change intrinsicDimension E Y = intrinsicDimension E S + (d : WithBot ℕ)
  rw [← dimension_equiv e he]
  simpa only [hfiber] using hdim d (by simpa only [hfiber] using hS)

end JointGeometry.GEO13
