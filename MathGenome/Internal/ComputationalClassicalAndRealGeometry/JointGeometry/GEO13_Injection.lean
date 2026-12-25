import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Injection

namespace JointGeometry.GEO13

open Set Topology
open Specs.JointGeometry.GEO13_Injection

open private dCongr dPull nhds_openBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private isOpen_fixed_box from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
open private scalar_coord scalar_const definable_restrict_map continuous_snoc
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private compatible_cell_subset one_marked definable_cell_carrier definable_chart_preimage
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩
private local instance : E.language.Structure F := E.interpretation

private abbrev Power (F : Type u) (n : ℕ) := ↥(univ : Set (Fin n → F))

private theorem definable_range {n m : ℕ} {s : Set (Fin n → F)} {f : s → Fin m → F}
    (hf : DefinableMap E f) : Definable E (range f) := by
  have h := (definable_projection E (dPull hf (@Sum.swap (Fin n) (Fin m)))).1
  apply dCongr h
  intro y
  change (∃ x : s, f x = y) ↔ ∃ z : Fin n → F, ∃ x : s, z = x.val ∧ y = f x
  exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x, rfl, hx.symm⟩,
    fun ⟨_, x, _, hx⟩ => ⟨x, hx.symm⟩⟩

private theorem definable_component {n m : ℕ} {s : Set (Fin n → F)} {f : s → Fin m → F}
    (hf : DefinableMap E f) (i : Fin m) : DefinableScalarMap E (fun x => f x i) := by
  have hcoord : DefinableMap E (fun x : Power F m => fun _ : Fin 1 => x.val i) :=
    definable_restrict_map Set.definable_univ (fun _ => scalar_coord i)
  exact definable_composition E hf hcoord (fun _ => mem_univ _)

private def zeroExtend {r m : ℕ} (x : Fin r → F) (i : Fin m) : F :=
  if hi : i.val < r then x ⟨i.val, hi⟩ else 0

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem zeroExtend_injective {r m : ℕ} (hr : r ≤ m) :
    Function.Injective (zeroExtend (F := F) (r := r) (m := m)) := by
  intro x y h
  funext i
  simpa [zeroExtend, i.isLt] using congrFun h (Fin.castLE hr i)

private theorem definable_zeroExtend {r m : ℕ} :
    DefinableMap E (fun x : Power F r => zeroExtend (m := m) x.val) := by
  apply definable_restrict_map Set.definable_univ
  intro i
  by_cases hi : i.val < r
  · simpa [zeroExtend, hi] using (scalar_coord (E := E) (⟨i.val, hi⟩ : Fin r))
  · simpa [zeroExtend, hi] using (scalar_const (E := E) (ι := Fin r) 0)

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem continuous_zeroExtend {r m : ℕ} :
    Continuous (zeroExtend (F := F) (r := r) (m := m)) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < r
  · simpa [zeroExtend, hi] using
      (continuous_apply (⟨i.val, hi⟩ : Fin r) : Continuous (fun x : Fin r → F => x ⟨i.val, hi⟩))
  · simpa [zeroExtend, hi] using (continuous_const : Continuous (fun _ : Fin r → F => (0 : F)))

omit [IsRealClosed F] in
private theorem exists_pos_mem_open {U : Set F} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ t ∈ U, 0 < t := by
  obtain ⟨_, b, h0b, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds h0)
  obtain ⟨t, ht, htb⟩ := exists_between h0b.2
  exact ⟨t, hsub ⟨h0b.1.trans ht, htb⟩, ht⟩

omit [IsRealClosed F] in
private theorem zero_coordinate_interior_empty {n : ℕ} (i : Fin n) :
    interior {x : Fin n → F | x i = 0} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  let line (t : F) : Fin n → F := fun j => x j + t
  have hc : Continuous line := continuous_pi fun _ => continuous_const.add continuous_id
  have hx0 := interior_subset hx
  change x i = 0 at hx0
  have h0 : (0 : F) ∈ line ⁻¹' interior {x : Fin n → F | x i = 0} := by
    have he : line 0 = x := by funext j; simp [line]
    change line 0 ∈ interior _
    rwa [he]
  obtain ⟨t, ht, htpos⟩ := exists_pos_mem_open (isOpen_interior.preimage hc) h0
  have ht' : line t ∈ interior {x : Fin n → F | x i = 0} := ht
  have he := interior_subset ht'
  change x i + t = 0 at he
  exact htpos.ne' (by simpa [hx0] using he)

private def InteriorPreserving (E : Expansion.{u,v,w} F) (n : ℕ) : Prop :=
  ∀ {s : Set (Fin n → F)} {f : s → Fin n → F},
    Definable E s → DefinableMap E f → Function.Injective f →
      (interior s).Nonempty → (interior (range f)).Nonempty

private theorem no_continuous_injection_succ {m : ℕ} (ih : InteriorPreserving E m)
    {f : Power F (m + 1) → Fin m → F} (hf : DefinableMap E f) (hc : Continuous f)
    (hinj : Function.Injective f) : False := by
  let face (x : Power F m) : Power F (m + 1) := ⟨Fin.snoc x.val 0, mem_univ _⟩
  have hface : DefinableMap E (fun x => (face x).val) := by
    refine definable_restrict_map Set.definable_univ (f := fun x => Fin.snoc x 0) ?_
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [face] using (scalar_const (E := E) (ι := Fin m) 0)
    · simpa [face] using (scalar_coord (E := E) j)
  -- The image of the zero slice has interior by induction.
  let g (x : Power F m) := f (face x)
  have hg : DefinableMap E g := definable_composition E hface hf (fun _ => mem_univ _)
  have hginj : Function.Injective g := by
    intro x y h
    have he := congrArg Subtype.val (hinj h)
    apply Subtype.ext
    funext i
    simpa [face] using congrFun he i.castSucc
  obtain ⟨y, hy⟩ := ih Set.definable_univ hg hginj (by simp)
  obtain ⟨x, hxy⟩ := interior_subset hy
  -- Vary the last coordinate through a preimage of an interior point.
  let line (t : F) : Power F (m + 1) := ⟨Fin.snoc x.val t, mem_univ _⟩
  have hl : Continuous line := (continuous_snoc continuous_const continuous_id).subtype_mk _
  have h0 : (0 : F) ∈ (f ∘ line) ⁻¹' interior (range g) := by
    change g x ∈ interior (range g)
    rwa [hxy]
  obtain ⟨t, ht, hpos⟩ := exists_pos_mem_open
    (isOpen_interior.preimage (hc.comp hl)) h0
  obtain ⟨z, hz⟩ := interior_subset ht
  have he : face z = line t := hinj hz
  have ht0 : (0 : F) = t := by
    simpa [face, line] using congrFun (congrArg Subtype.val he) (Fin.last m)
  exact hpos.ne' ht0.symm

private theorem no_continuous_injection_lower {n r : ℕ} (hr : r < n)
    (ih : ∀ m < n, InteriorPreserving E m)
    {f : Power F n → Fin r → F} (hf : DefinableMap E f) (hc : Continuous f)
    (hinj : Function.Injective f) : False := by
  cases n with
  | zero => omega
  | succ m =>
    have hrm : r ≤ m := by omega
    have hm : m < m + 1 := by omega
    exact no_continuous_injection_succ (ih m hm)
      (definable_composition E hf definable_zeroExtend (fun _ => mem_univ _))
      (continuous_zeroExtend.comp hc) ((zeroExtend_injective hrm).comp hinj)

private theorem injection_interior_at (ho : IsOMinimal E) (n : ℕ) :
    InteriorPreserving E n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s f hs hf hinj hsint
    by_contra hri
    obtain ⟨d, hd, hcompat⟩ := one_marked (cell_decomposition E ho n) (definable_range hf)
    let pre (c : d.1) : Set (Fin n → F) := {x | ∃ y : s, x = y.val ∧ f y ∈ c.val.carrier}
    -- One source decomposition refines all the pulled-back cells and makes
    -- every component of the injection continuous on its cells.
    have : Finite d.1 := (decompositionFinite d).to_subtype
    obtain ⟨b, hb, hbc, hcont⟩ := piecewise_continuity E ho n (range pre)
      (finite_range pre)
      (by rintro _ ⟨c, rfl⟩; exact definable_chart_preimage hf (definable_cell_carrier hd c))
      n (fun _ => s) (fun i x => f x i) (fun _ => hs) (definable_component hf)
    obtain ⟨a, ha, c, hdim, hac⟩ := (full_cells_dense b).inter_open_nonempty
      (interior s) isOpen_interior hsint
    let x : s := ⟨a, interior_subset ha⟩
    obtain ⟨e, he, _⟩ := decompositionPartition d (f x)
    have hpre : c.val.carrier ⊆ pre e := compatible_cell_subset hbc
      (Or.inl ⟨e, rfl⟩) c hac ⟨x, rfl, he⟩
    have hsub : c.val.carrier ⊆ s := by
      intro z hz
      obtain ⟨y, rfl, _⟩ := hpre hz
      exact y.property
    let incl : c.val.carrier → s := fun z => ⟨z.val, hsub z.property⟩
    have hincl : DefinableMap E (fun z => (incl z).val) :=
      definable_restrict_map (definable_cell_carrier hb c) scalar_coord
    have hmap : Continuous (f ∘ incl) := by
      apply continuous_pi
      intro i
      have hi := hcont i c.val c.property
      exact hi.comp_continuous (continuous_subtype_val.subtype_mk _) (fun z => z.property)
    have htarget (z : c.val.carrier) : f (incl z) ∈ e.val.carrier := by
      obtain ⟨y, hy, hfy⟩ := hpre z.property
      have heq : incl z = y := Subtype.ext hy
      rwa [heq]
    have herange := compatible_cell_subset hcompat (mem_singleton _) e he (mem_range_self x)
    have her : e.val.dimension < n := by
      obtain ⟨hle, hopen, _⟩ := cell_interior d e
      by_contra h
      have ho' := hopen (by omega)
      exact hri ⟨f x, interior_maximal herange ho' he⟩
    -- Transport the restriction to a map between the two coordinate powers.
    obtain ⟨es, _, hesinv⟩ := cell_power E b hb c
    obtain ⟨et, het, _⟩ := cell_power E d hd e
    have hjdef := definable_composition E
      (definable_composition E hesinv
        (definable_composition E hincl hf (fun z => (incl z).property))
        (fun y => (es.symm y).property)) het (fun y => htarget (es.symm y))
    have hinclinj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun z : s => z.val) h)
    have hjinj : Function.Injective
        (fun y => (et ⟨f (incl (es.symm y)), htarget (es.symm y)⟩).val) :=
      fun _ _ h => es.symm.injective (hinclinj (hinj
        (congrArg Subtype.val (et.injective (Subtype.ext h)))))
    have hjcont : Continuous (fun y => (et ⟨f (incl (es.symm y)), htarget (es.symm y)⟩).val) :=
      continuous_subtype_val.comp (et.continuous.comp
        ((hmap.comp es.symm.continuous).subtype_mk _))
    exact no_continuous_injection_lower (her.trans_eq hdim.symm)
      (fun m hm => ih m (hm.trans_eq hdim)) hjdef hjcont hjinj

/-- Nonempty interior in the product order topology is equivalent to
containing a nonempty open coordinate box. -/
theorem interior_nonempty_iff_contains_open_box {n : ℕ} {s : Set (Fin n → F)} :
    (interior s).Nonempty ↔
      ∃ a b : Fin n → F, (openBox a b).Nonempty ∧ openBox a b ⊆ s := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, hsub⟩ := (nhds_openBox x).mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    exact ⟨z ∘ Sum.inl, z ∘ Sum.inr, ⟨x, hz⟩, hsub⟩
  · rintro ⟨a, b, ⟨x, hx⟩, hsub⟩
    exact ⟨x, interior_maximal hsub (isOpen_fixed_box a b) hx⟩

/-- A definable injection preserves nonempty interior in equal ambient dimensions. -/
theorem injection_interior : injectionInteriorStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n
  exact injection_interior_at ho n

/-- A definable injection cannot map a full coordinate power into a smaller one. -/
theorem no_injection_lower_dimension : noInjectionLowerDimensionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n r hr f hf hinj
  let g (x : Power F n) : Fin n → F := zeroExtend (f x)
  have hg : DefinableMap E g :=
    definable_composition E hf definable_zeroExtend (fun _ => mem_univ _)
  have hgi : Function.Injective g := (zeroExtend_injective hr.le).comp hinj
  obtain ⟨x, hx⟩ := injection_interior_at ho n Set.definable_univ hg hgi (by simp)
  let i : Fin n := ⟨r, hr⟩
  have hsub : range g ⊆ {y | y i = 0} := by
    rintro _ ⟨z, rfl⟩
    simp [g, i, zeroExtend]
  have h := interior_mono hsub hx
  rw [zero_coordinate_interior_empty] at h
  exact h

end JointGeometry.GEO13
