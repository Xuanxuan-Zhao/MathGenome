import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FiniteModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FamilyContinuity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C05_03
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_C05_03

open Set FirstOrder
open Specs.JointGeometry.GEO13_OMin
open Specs.JointGeometry.GEO13_Definability
open Specs.JointGeometry.GEO13_Dimension
open Specs.JointGeometry.GEO13_FamilyContinuity
open Specs.JointGeometry.GEO13_FiniteModels
open Specs.JointGeometry.GEO13_Complexes
open Specs.JointGeometry.GEO13_C05_03
open JointGeometry.GEO13 (simultaneous_family_continuity definable_closure_family)
open JointGeometry.GEO13_FiniteModels (finite_models)

open private dCongr dPull dAnd dEx dFiniteAll dLe from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private partition_refinement from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FamilyContinuity
open private parameterFormula definable_formulaSection from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FiniteModels
open private squash stretch squash_mem stretch_squash scalar_squash scalar_coord
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry

noncomputable section
universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F} {m n k : ℕ}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private theorem definable_coord_eq {ι : Type*} (a b : ι) :
    Definable E {z : ι → F | z a = z b} :=
  dCongr (dAnd (dLe (E := E) a b) (dLe (E := E) b a)) (fun _ => le_antisymm_iff)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem mem_graph_iff {ι κ : Type*} {S : Set (ι → F)} (f : S → κ → F)
    (x : ι → F) (y : κ → F) :
    Sum.elim x y ∈ graph f ↔ ∃ hx : x ∈ S, f ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨a, ha, hy⟩
    change x = a.val at ha
    subst x
    exact ⟨a.property, hy.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl, rfl⟩

private theorem definable_section {ι κ : Type*} {R : Set (ι ⊕ κ → F)}
    (hR : Definable E R) (a : ι → F) : Definable E (fiber R a) := by
  let := E.interpretation
  obtain ⟨φ, hφ⟩ := parameterFormula E hR
  let ψ := φ.relabel (Equiv.sumAssoc F ι κ).symm
  have h := definable_formulaSection E ψ (Sum.elim id a)
  apply dCongr h
  intro x
  simp only [mem_ofPred_eq, hφ, ψ, Language.Formula.realize_relabel]
  have he : Sum.elim id (Sum.elim a x) =
      Sum.elim (Sum.elim id a) x ∘ (Equiv.sumAssoc F ι κ).symm := by
    funext j
    rcases j with j | (j | j) <;> rfl
  rw [he]

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem continuous_join {ι κ : Type*} {A : Type*} [TopologicalSpace A]
    {f : A → ι → F} {g : A → κ → F} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => Sum.elim (f a) (g a)) := by
  apply continuous_pi
  rintro (i | j)
  · exact (continuous_apply i).comp hf
  · exact (continuous_apply j).comp hg

/-- A fixed model with a definable relation giving compatible homeomorphisms on the fibers. -/
private structure FiberCharts (E : Expansion.{u,v,w} F)
    (X : Set (Fin m ⊕ Fin n → F)) (Y : Fin k → Set (Fin m ⊕ Fin n → F))
    (B : Set (Fin m → F)) where
  model : Set (Fin n → F)
  marks : Fin k → Set (Fin n → F)
  model_def : Definable E model
  marks_def : ∀ i, Definable E (marks i) ∧ marks i ⊆ model
  chart : ∀ b : B, model ≃ₜ fiber X b.val
  compatible : ∀ i b x, x.val ∈ marks i ↔ (chart b x).val ∈ fiber (Y i) b.val
  relation_def : Definable E {z : (Fin m ⊕ Fin n) ⊕ Fin n → F |
    ∃ (b : B) (x : model), z = Sum.elim (Sum.elim b.val x.val) (chart b x).val}

private theorem refine_fiber_charts {X : Set (Fin m ⊕ Fin n → F)}
    {Y : Fin k → Set (Fin m ⊕ Fin n → F)} {B : Set (Fin m → F)}
    (hB : Definable E B) (ho : IsOMinimal E) (H : FiberCharts E X Y B) :
    ∃ Q, IsDefinablePartition E B Q ∧
      ∀ C ∈ Q, HasCompatibleCharts (n := n) X (fun z => z.val ∘ Sum.inl) Y C
        (Definable E) (fun {_} g => DefinableMap E g) := by
  let D := cylinder B H.model
  let T := restrictFamily X B
  let db (z : D) : B := ⟨z.val ∘ Sum.inl, z.property.1⟩
  let dx (z : D) : H.model := ⟨z.val ∘ Sum.inr, z.property.2⟩
  let tb (z : T) : B := ⟨z.val ∘ Sum.inl, z.property.2⟩
  let ty (z : T) : fiber X (tb z).val := ⟨z.val ∘ Sum.inr, by
    simpa [fiber, tb] using z.property.1⟩
  let f (z : D) : Fin n → F := (H.chart (db z) (dx z)).val
  let g (z : T) : Fin n → F := ((H.chart (tb z)).symm (ty z)).val
  have hf : DefinableMap E f := by
    apply dCongr H.relation_def
    intro z
    rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from (Sum.elim_comp_inl_inr z).symm]
    change _ ∈ graph f ↔ _
    rw [mem_graph_iff]
    constructor
    · rintro ⟨hz, he⟩
      refine ⟨db ⟨_, hz⟩, dx ⟨_, hz⟩, ?_⟩
      rw [← he]
      simp [f, db, dx]
    · rintro ⟨b, x, hz⟩
      have h₁ := congrArg (fun q => q ∘ Sum.inl) hz
      have h₂ := congrArg (fun q => q ∘ Sum.inr) hz
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h₁ h₂
      rw [h₁, h₂]
      exact ⟨⟨b.property, x.property⟩, rfl⟩
  have hg : DefinableMap E g := by
    let swap : (Fin m ⊕ Fin n) ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ Fin n :=
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
    apply dCongr (dPull H.relation_def swap)
    intro z
    change z ∈ graph g ↔ _
    constructor
    · rintro ⟨a, ha, hb⟩
      refine ⟨tb a, (H.chart (tb a)).symm (ty a), ?_⟩
      ext (i | i)
      · cases i with
        | inl i => exact congrFun ha (Sum.inl i)
        | inr i => exact congrFun hb i
      · rw [Homeomorph.apply_symm_apply]
        exact congrFun ha (Sum.inr i)
    · rintro ⟨b, x, hz⟩
      let a : T := ⟨Sum.elim b.val (H.chart b x).val, (H.chart b x).property, b.property⟩
      refine ⟨a, ?_, ?_⟩
      · funext j
        rcases j with i | i
        · exact congrFun hz (Sum.inl (Sum.inl i))
        · exact congrFun hz (Sum.inr i)
      · funext i
        have h := congrFun hz (Sum.inl (Sum.inr i))
        change z (Sum.inr i) = x.val i at h
        change z (Sum.inr i) = ((H.chart b).symm (H.chart b x)).val i
        simpa using h
  have hfiber (b : Fin m → F) (hb : b ∈ B) :
      ContinuousOn f {z : D | z.val ∘ Sum.inl = b} := by
    have h := (H.chart ⟨b, hb⟩).continuous.subtype_val.comp
      (show Continuous dx from
        (continuous_pi (f := fun z : D => z.val ∘ Sum.inr) fun i =>
          (continuous_apply (Sum.inr i)).comp continuous_subtype_val).subtype_mk _)
    apply h.continuousOn.congr
    intro z hz
    have e : db z = ⟨b, hb⟩ := Subtype.ext hz
    exact congrArg (fun a : B => (H.chart a (dx z)).val) e
  have hgfiber (b : Fin m → F) (hb : b ∈ B) :
      ContinuousOn g {z : T | z.val ∘ Sum.inl = b} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let arg (z : {z : T | z.val ∘ Sum.inl = b}) : fiber X b :=
      ⟨z.val.val ∘ Sum.inr, by
        have he : z.val.val ∘ Sum.inl = b := z.property
        have hy : z.val.val ∘ Sum.inr ∈ fiber X (z.val.val ∘ Sum.inl) := (ty z.val).property
        rwa [he] at hy⟩
    have ha : Continuous arg :=
      (continuous_pi (f := fun z : {z : T | z.val ∘ Sum.inl = b} => z.val.val ∘ Sum.inr)
        fun i => (continuous_apply (Sum.inr i)).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    apply ((H.chart ⟨b, hb⟩).symm.continuous.subtype_val.comp ha).congr
    intro z
    change ((H.chart ⟨b, hb⟩).symm (arg z)).val = g z.val
    have e : tb z.val = ⟨b, hb⟩ := Subtype.ext z.property
    cases z with
    | mk z hz =>
      have : ∀ (b' : B) (y : fiber X b'.val) (h : b' = ⟨b, hb⟩),
          ((H.chart ⟨b, hb⟩).symm ⟨y.val, h ▸ y.property⟩).val =
            ((H.chart b').symm y).val := by
        rintro b' y rfl
        rfl
      exact this (tb z) (ty z) e
  obtain ⟨Q, hQ, hc⟩ := simultaneous_family_continuity E ho hB hf hg hfiber hgfiber
  refine ⟨Q, hQ, fun C hC => ?_⟩
  have hCB := (hQ.2.1 C hC).2.1
  let lift (z : cylinder C H.model) : D := ⟨z.val, hCB z.property.1, z.property.2⟩
  let lower (z : {z : X | z.val ∘ Sum.inl ∈ C}) : T :=
    ⟨z.val.val, z.val.property, hCB z.property⟩
  have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hlower : Continuous lower :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have fc := (hc C hC).1.comp_continuous hlift (fun z => z.property.1)
  have gc := (hc C hC).2.comp_continuous hlower (fun z => z.property)
  let h : cylinder C H.model ≃ₜ {z : X | z.val ∘ Sum.inl ∈ C} :=
    { toFun := fun z => ⟨⟨Sum.elim (z.val ∘ Sum.inl) (f (lift z)),
        (H.chart (db (lift z)) (dx (lift z))).property⟩, z.property.1⟩
      invFun := fun z => ⟨Sum.elim (z.val.val ∘ Sum.inl) (g (lower z)),
        z.property, ((H.chart (tb (lower z))).symm (ty (lower z))).property⟩
      left_inv := by
        intro z
        apply Subtype.ext
        simp only [f, g, lift, lower, db, dx, tb, ty, Sum.elim_comp_inl, Sum.elim_comp_inr]
        change Sum.elim (z.val ∘ Sum.inl)
          ((H.chart (db (lift z))).symm (H.chart (db (lift z)) (dx (lift z)))).val = z.val
        rw [Homeomorph.symm_apply_apply]
        exact Sum.elim_comp_inl_inr z.val
      right_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        simp only [f, g, lift, lower, db, dx, tb, ty, Sum.elim_comp_inl, Sum.elim_comp_inr]
        change Sum.elim (z.val.val ∘ Sum.inl)
          (H.chart (tb (lower z)) ((H.chart (tb (lower z))).symm (ty (lower z)))).val = z.val.val
        rw [Homeomorph.apply_symm_apply]
        exact Sum.elim_comp_inl_inr z.val.val
      continuous_toFun := ((continuous_join (continuous_pi fun i =>
        (continuous_apply (Sum.inl i)).comp continuous_subtype_val) fc).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_join (continuous_pi fun i =>
        (continuous_apply (Sum.inl i)).comp (continuous_subtype_val.comp continuous_subtype_val))
          gc).subtype_mk _ }
  refine ⟨H.model, H.marks, H.model_def, H.marks_def, h, ?_, fun _ => rfl, ?_⟩
  · let ρ : (Fin m ⊕ Fin n) ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) :=
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
    let π : Fin m → (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) := Sum.inl ∘ Sum.inl
    have hCd := (hQ.2.1 C hC).2.2
    apply dCongr (dAnd (dPull hf ρ) (dAnd (dPull hCd π)
      (dFiniteAll fun i : Fin m => definable_coord_eq (π i) (Sum.inr (Sum.inl i)))))
    intro z
    change (∃ a : cylinder C H.model, z ∘ Sum.inl = a.val ∧ z ∘ Sum.inr = (h a).val.val) ↔ _
    constructor
    · rintro ⟨a, ha, hz⟩
      exact ⟨⟨lift a, ha, funext fun i => congrFun hz (Sum.inr i)⟩,
        (congrArg (fun s => s ∘ Sum.inl) ha).symm ▸ a.property.1,
        fun i => (congrFun ha (Sum.inl i)).trans (congrFun hz (Sum.inl i)).symm⟩
    · rintro ⟨⟨a, ha, hz⟩, hbase, he⟩
      let a' : cylinder C H.model := ⟨a.val,
        (congrArg (fun s => s ∘ Sum.inl) ha) ▸ hbase, a.property.2⟩
      refine ⟨a', ha, ?_⟩
      funext j
      rcases j with i | i
      · exact (he i).symm.trans (congrFun ha (Sum.inl i))
      · exact congrFun hz i
  · intro i z
    exact H.compatible i (db (lift z)) (dx (lift z))

private theorem first_applicable_partition {I : Type} [Finite I] [LinearOrder I]
    (A : I → Set (Fin m → F)) (cover : ∀ b, ∃ i, b ∈ A i)
    (B : I → Set (Fin m → F))
    (hB : ∀ i, B i = {b | b ∈ A i ∧ ∀ j < i, b ∉ A j})
    (hd : ∀ i, Definable E (B i)) :
    IsDefinablePartition E univ (range B ∩ {s | s.Nonempty}) := by
  refine ⟨(finite_range B).subset inter_subset_left, ?_, ?_⟩
  · rintro _ ⟨⟨i, rfl⟩, hne⟩
    exact ⟨hne, subset_univ _, hd i⟩
  · intro b _
    have : WellFoundedLT I := Finite.to_wellFoundedLT
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | b ∈ A i} (cover b)
    have hb : b ∈ B i := by
      rw [hB]
      exact ⟨hi, fun j hj ha => hmin j ha hj⟩
    refine ⟨B i, ⟨⟨mem_range_self i, ⟨b, hb⟩⟩, hb⟩, ?_⟩
    rintro _ ⟨⟨⟨j, rfl⟩, _⟩, hj⟩
    have hij : j = i := by
      rw [hB] at hj
      rcases lt_trichotomy j i with hjl | he | hjg
      · exact (hmin j hj.1 hjl).elim
      · exact he
      · exact (hj.2 i hjg hi).elim
    rw [hij]

private theorem template_charts {X : Set (Fin m ⊕ Fin n → F)}
    {Y : Fin k → Set (Fin m ⊕ Fin n → F)} (hY : ∀ i, Definable E (Y i))
    {B : Set (Fin m → F)} (hb : B.Nonempty) (T : ModelTemplate E m n k)
    (p : B → Fin T.parameters → F) (hp : DefinableMap E p)
    (hw : ∀ b, T.Witness X Y b.val (p b)) : Nonempty (FiberCharts E X Y B) := by
  classical
  let := E.interpretation
  choose h hg hm using hw
  let P := T.complex.realization
  let R : Set ((Fin m ⊕ Fin n) ⊕ Fin n → F) :=
    {z | ∃ (b : B) (x : P), z = Sum.elim (Sum.elim b.val x.val) (h b x).val}
  have hR : Definable E R := by
    let α := (Fin m ⊕ Fin n) ⊕ Fin n
    let ρ : ((Fin m ⊕ Fin T.parameters) ⊕ (Fin n ⊕ Fin n)) → α ⊕ Fin T.parameters :=
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)
        (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
    let σ : Fin m ⊕ Fin T.parameters → α ⊕ Fin T.parameters :=
      Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
    have hd : Definable E {z | (T.formula.relabel ρ).Realize z} := by
      exact (Set.empty_definable_iff.mpr ⟨_, rfl⟩).mono (empty_subset _)
    apply dCongr (dEx (dAnd (dPull hp σ) hd))
    intro z
    change z ∈ R ↔ ∃ w : Fin T.parameters → F,
      (Sum.elim z w ∘ σ) ∈ graph p ∧
        (T.formula.relabel ρ).Realize (Sum.elim z w)
    have hσ (w : Fin T.parameters → F) : Sum.elim z w ∘ σ =
        Sum.elim (z ∘ Sum.inl ∘ Sum.inl) w := by
      funext a
      cases a <;> rfl
    have hρ (w : Fin T.parameters → F) :
        Sum.elim z w ∘ ρ = Sum.elim (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) w)
          (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) := by
      funext a
      rcases a with (j | j) | (j | j) <;> rfl
    simp only [hσ, mem_graph_iff, Language.Formula.realize_relabel, hρ]
    constructor
    · rintro ⟨b, x, rfl⟩
      refine ⟨p b, ⟨b.property, rfl⟩, ?_⟩
      change Sum.elim x.val (h b x).val ∈
        {z | T.formula.Realize (Sum.elim (Sum.elim b.val (p b)) z)}
      rw [hg b, mem_graph_iff]
      exact ⟨x.property, rfl⟩
    · rintro ⟨w, ⟨hb, rfl⟩, hw⟩
      let b : B := ⟨z ∘ Sum.inl ∘ Sum.inl, hb⟩
      change Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr) ∈
        {q | T.formula.Realize (Sum.elim (Sum.elim b.val (p b)) q)} at hw
      rw [hg b, mem_graph_iff] at hw
      obtain ⟨hx, he⟩ := hw
      refine ⟨b, ⟨z ∘ Sum.inl ∘ Sum.inr, hx⟩, ?_⟩
      funext a
      rcases a with (j | j) | j
      · rfl
      · rfl
      · exact (congrFun he j).symm
  obtain ⟨b₀, hb₀⟩ := hb
  let b : B := ⟨b₀, hb₀⟩
  have hG : DefinableMap E (fun x : P => (h b x).val) := by
    change Definable E (graph (fun x : P => (h b x).val))
    rw [← hg b]
    exact definable_formulaSection E T.formula (Sum.elim b.val (p b))
  have hP : Definable E P := by
    apply dCongr (dEx hG)
    intro x
    change x ∈ P ↔ ∃ y, Sum.elim x y ∈ graph (fun a : P => (h b a).val)
    simp only [mem_graph_iff]
    exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  have hchar (i : Fin k) (b : B) (x : P) :
      x.val ∈ openFaceUnion (T.faces i) ↔ (h b x).val ∈ fiber (Y i) b.val := by
    rw [← hm b i]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨x', hx', he⟩
      have he' : x' = x := (h b).injective (Subtype.ext he)
      simpa [he'] using hx'
  let M (i : Fin k) := P ∩ openFaceUnion (T.faces i)
  have hM (i : Fin k) : Definable E (M i) := by
    apply dCongr (dEx (dAnd hG (dPull (definable_section (hY i) b.val) Sum.inr)))
    intro x
    change x ∈ M i ↔ ∃ y, Sum.elim x y ∈ graph (fun a : P => (h b a).val) ∧ y ∈ fiber (Y i) b.val
    simp only [mem_graph_iff]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨_, ⟨hx, rfl⟩, (hchar i b ⟨x, hx⟩).mp hx'⟩
    · rintro ⟨y, ⟨hx, rfl⟩, hy⟩
      exact ⟨hx, (hchar i b ⟨x, hx⟩).mpr hy⟩
  exact ⟨⟨P, M, hP, fun i => ⟨hM i, inter_subset_left⟩, h,
    fun i b x => (and_iff_right x.property).trans (hchar i b x), hR⟩⟩

private theorem closed_family_charts (ho : IsOMinimal E)
    (X : Set (Fin m ⊕ Fin n → F)) (Y : Fin k → Set (Fin m ⊕ Fin n → F))
    (hX : Definable E X) (hY : ∀ i, Definable E (Y i) ∧ Y i ⊆ X)
    (hc : ∀ b, IsClosed (fiber X b) ∧ ∀ x ∈ fiber X b, ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1) :
    ∃ parts, IsDefinablePartition E univ parts ∧
      ∀ B ∈ parts, Nonempty (FiberCharts E X Y B) := by
  classical
  obtain ⟨L, hcover, hget⟩ := finite_models E ho X Y hX hY hc
  let A (i : Fin L.length) := {b | ∃ p, (L.get i).Witness X Y b p}
  let B (i : Fin L.length) := {b | b ∈ A i ∧ ∀ j < i, b ∉ A j}
  refine ⟨_, first_applicable_partition A hcover B (fun _ => rfl)
    (fun i => (hget i).1), ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hb⟩
  obtain ⟨p, hp, hw⟩ := (hget i).2
  exact template_charts (fun i => (hY i).1) hb (L.get i) p hp hw

open private compactify compactification restrictChart from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Triangulation

private def compactFamily (S : Set (Fin m ⊕ Fin n → F)) :
    Set (Fin m ⊕ Fin n → F) :=
  {z | z ∘ Sum.inr ∈ compactify '' fiber S (z ∘ Sum.inl)}

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem fiber_compactFamily (S : Set (Fin m ⊕ Fin n → F)) (b : Fin m → F) :
    fiber (compactFamily S) b = compactify '' fiber S b := rfl

private theorem compactFamily_definable {S : Set (Fin m ⊕ Fin n → F)}
    (hS : Definable E S) : Definable E (compactFamily S) := by
  let := E.interpretation
  let ρ : Fin m ⊕ Fin n → (Fin m ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hd (i : Fin n) : Definable E
      {z : (Fin m ⊕ Fin n) ⊕ Fin n → F | squash (z (Sum.inr i)) = z (Sum.inl (Sum.inr i))} :=
    (scalar_squash (scalar_coord (Sum.inr i))).ofPred_eq (scalar_coord _)
  apply dCongr (dEx (dAnd (dPull hS ρ) (dFiniteAll hd)))
  intro z
  change z ∘ Sum.inr ∈ compactify '' fiber S (z ∘ Sum.inl) ↔
    ∃ y : Fin n → F, Sum.elim z y ∘ ρ ∈ S ∧ ∀ i, squash (y i) = z (Sum.inr i)
  have hρ (y : Fin n → F) : Sum.elim z y ∘ ρ = Sum.elim (z ∘ Sum.inl) y := by
    funext i
    cases i <;> rfl
  simp only [hρ, ← funext_iff]
  rfl

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem compactFamily_mono {S T : Set (Fin m ⊕ Fin n → F)}
    (h : S ⊆ T) : compactFamily S ⊆ compactFamily T :=
  fun z hz => image_mono (s := fiber S (z ∘ Sum.inl))
    (t := fiber T (z ∘ Sum.inl)) (fun _ hw => h hw) hz

private def undo_compactification {X : Set (Fin m ⊕ Fin n → F)}
    {Y : Fin k → Set (Fin m ⊕ Fin n → F)} {Z : Set (Fin m ⊕ Fin n → F)}
    {B : Set (Fin m → F)} (hZ : compactFamily X ⊆ Z)
    (H : FiberCharts E Z (Fin.cons (compactFamily X) (fun i => compactFamily (Y i))) B) :
    FiberCharts E X Y B := by
  let := E.interpretation
  let P := H.marks 0
  let M (i : Fin k) := P ∩ H.marks i.succ
  let C (b : B) := compactification (fiber X b.val)
  have hp (b : B) : compactify '' fiber X b.val ⊆ fiber Z b.val :=
    fun _ hy => hZ (show _ ∈ compactFamily X from hy)
  let e (b : B) : P ≃ₜ compactify '' fiber X b.val :=
    restrictChart (H.chart b) (H.marks_def 0).2 (hp b) (by
      intro x
      exact H.compatible 0 b x)
  let h (b : B) : P ≃ₜ fiber X b.val := (e b).trans (C b).symm
  have hval (b : B) (x : P) :
      compactify (h b x).val = (H.chart b ⟨x.val, (H.marks_def 0).2 x.property⟩).val :=
    congrArg Subtype.val ((C b).apply_symm_apply (e b x))
  have hinj : Function.Injective (compactify : (Fin n → F) → Fin n → F) := by
    intro x y hxy
    funext i
    exact (stretch_squash (x i)).symm.trans
      ((congrArg stretch (congrFun hxy i)).trans (stretch_squash (y i)))
  refine ⟨P, M, (H.marks_def 0).1,
    fun i => ⟨dAnd (H.marks_def 0).1 (H.marks_def i.succ).1, inter_subset_left⟩, h, ?_, ?_⟩
  · intro i b x
    change (x.val ∈ P ∧ x.val ∈ H.marks i.succ) ↔ _
    rw [and_iff_right x.property, H.compatible i.succ b
      ⟨x.val, (H.marks_def 0).2 x.property⟩]
    change (H.chart b ⟨x.val, (H.marks_def 0).2 x.property⟩).val ∈
      compactify '' fiber (Y i) b.val ↔ _
    rw [← hval]
    exact ⟨fun ⟨y, hy, he⟩ => hinj he ▸ hy, fun hy => mem_image_of_mem _ hy⟩
  · let f (z : (Fin m ⊕ Fin n) ⊕ Fin n → F) :=
      Sum.elim (z ∘ Sum.inl) (compactify (z ∘ Sum.inr))
    have hfd : (Set.univ : Set F).DefinableMap E.language f := fun j => by
        rcases j with j | j
        · exact scalar_coord (Sum.inl j)
        · exact scalar_squash (scalar_coord (Sum.inr j))
    have hd := Set.Definable.preimage_map hfd H.relation_def
    apply dCongr (dAnd hd (dPull (H.marks_def 0).1 (Sum.inl ∘ Sum.inr)))
    intro z
    change _ ↔ (∃ (b : B) (x : H.model),
      f z = Sum.elim (Sum.elim b.val x.val) (H.chart b x).val) ∧ z ∘ Sum.inl ∘ Sum.inr ∈ P
    constructor
    · rintro ⟨b, x, rfl⟩
      exact ⟨⟨b, ⟨x.val, (H.marks_def 0).2 x.property⟩, by simp [f, hval]⟩, x.property⟩
    · rintro ⟨⟨b, x, hz⟩, hx⟩
      have he₁ := congrArg (fun z => z ∘ Sum.inl) hz
      have he₂ := congrArg (fun z => z ∘ Sum.inr) hz
      change z ∘ Sum.inl = Sum.elim b.val x.val at he₁
      change compactify (z ∘ Sum.inr) = (H.chart b x).val at he₂
      have hx' : x.val ∈ P := by
        change (z ∘ Sum.inl) ∘ Sum.inr ∈ P at hx
        simpa [he₁] using hx
      refine ⟨b, ⟨x.val, hx'⟩, ?_⟩
      rw [← Sum.elim_comp_inl_inr z, he₁, hinj (he₂.trans (hval b ⟨x.val, hx'⟩).symm)]

/-- Compatible Hardt triviality for arbitrary definable families. -/
theorem compatible_hardt : familyStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n k X Y hX hY
  let Z : Set (Fin m ⊕ Fin n → F) :=
    {z | z ∘ Sum.inr ∈ closure (fiber (compactFamily X) (z ∘ Sum.inl))}
  let W : Fin (k + 1) → Set (Fin m ⊕ Fin n → F) := Fin.cons (compactFamily X) (fun i => compactFamily (Y i))
  have hZd : Definable E Z := definable_closure_family E (compactFamily_definable hX)
  have hZ : compactFamily X ⊆ Z := fun _ hz => subset_closure hz
  have hW (i : Fin (k + 1)) : Definable E (W i) ∧ W i ⊆ Z := Fin.cases
    ⟨compactFamily_definable hX, hZ⟩
    (fun i => ⟨compactFamily_definable (hY i).1, (compactFamily_mono (hY i).2).trans hZ⟩) i
  have hz (b : Fin m → F) : fiber Z b = closure (fiber (compactFamily X) b) := rfl
  have hc (b : Fin m → F) : IsClosed (fiber Z b) ∧
      ∀ x ∈ fiber Z b, ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1 := by
    rw [hz]
    refine ⟨isClosed_closure, ?_⟩
    intro x hx j
    apply closure_minimal (s := fiber (compactFamily X) b)
      (t := {x | x j ∈ Icc (-(1 : F)) 1}) _ (isClosed_Icc.preimage (continuous_apply j)) hx
    rw [fiber_compactFamily]
    rintro _ ⟨y, _, rfl⟩
    exact ⟨(neg_nonpos.mpr zero_le_one).trans (squash_mem (y j)).1.le, (squash_mem (y j)).2.le⟩
  obtain ⟨P, hP, hcharts⟩ := closed_family_charts ho Z W hZd hW hc
  choose Q hQ htriv using fun B : P =>
    refine_fiber_charts (hP.2.1 B B.property).2.2 ho
      (undo_compactification hZ (hcharts B B.property).some)
  refine ⟨_, partition_refinement hP hQ, ?_⟩
  intro C hC
  obtain ⟨B, hBC⟩ := mem_iUnion.mp hC
  exact htriv B C hBC

/-- Apply the family form to the graph, with the target coordinates first. -/
theorem compatible_hardt_map : mapStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n k X T f Y _hX hT hf hTval hY hcont
  let := E.interpretation
  let G : Set (Fin m ⊕ Fin n → F) := {z | z ∘ Sum.swap ∈ graph f}
  let A (i : Fin k) := G ∩ {z | z ∘ Sum.inr ∈ Y i}
  have hdG : Definable E G := dPull hf Sum.swap
  have hdA (i : Fin k) : Definable E (A i) ∧ A i ⊆ G :=
    ⟨dAnd hdG (dPull (hY i).1 Sum.inr), inter_subset_left⟩
  have hgmem (z : Fin m ⊕ Fin n → F) :
      z ∈ G ↔ ∃ h : z ∘ Sum.inr ∈ X, f ⟨z ∘ Sum.inr, h⟩ = z ∘ Sum.inl := by
    change z ∘ Sum.swap ∈ graph f ↔ _
    rw [show z ∘ Sum.swap = Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl) from by
      funext j
      cases j <;> rfl, mem_graph_iff]
  let g : X ≃ₜ G :=
    { toFun := fun x => ⟨Sum.elim (f x) x.val, (hgmem _).mpr ⟨x.property, rfl⟩⟩
      invFun := fun z => ⟨z.val ∘ Sum.inr, (hgmem _).mp z.property |>.choose⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro z
        apply Subtype.ext
        change Sum.elim (f ⟨z.val ∘ Sum.inr, _⟩) (z.val ∘ Sum.inr) = z.val
        rw [((hgmem _).mp z.property).choose_spec, Sum.elim_comp_inl_inr]
      continuous_toFun := (continuous_join hcont continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi (f := fun z : G => z.val ∘ Sum.inr) fun i =>
        (continuous_apply (Sum.inr i)).comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨parts, hparts, hcharts⟩ := compatible_hardt E ho G A hdG hdA
  let Q := (fun B => B ∩ T) '' parts ∩ {C | C.Nonempty}
  have hQ : IsDefinablePartition E T Q := by
    refine ⟨(hparts.1.image _).subset inter_subset_left, ?_, ?_⟩
    · rintro C ⟨⟨B, hB, rfl⟩, hne⟩
      exact ⟨hne, inter_subset_right, dAnd (hparts.2.1 B hB).2.2 hT⟩
    · intro b hb
      obtain ⟨B, hB, hu⟩ := hparts.2.2 b (mem_univ _)
      refine ⟨B ∩ T, ⟨⟨⟨B, hB.1, rfl⟩, ⟨b, hB.2, hb⟩⟩, hB.2, hb⟩, ?_⟩
      rintro C ⟨⟨⟨B', hB', rfl⟩, _⟩, hb', _⟩
      rw [hu B' ⟨hB', hb'⟩]
  refine ⟨Q, hQ, ?_⟩
  rintro C ⟨⟨B, hB, rfl⟩, _⟩
  obtain ⟨P, marks, hP, hmarks, h, hdef, hbase, hm⟩ := hcharts B hB
  have hd : cylinder (B ∩ T) P = cylinder B P := by
    apply Subset.antisymm
    · rintro z ⟨⟨hz, _⟩, hz'⟩
      exact ⟨hz, hz'⟩
    · intro z hz
      have ht := hTval (g.symm (h ⟨z, hz⟩).val)
      have he : f (g.symm (h ⟨z, hz⟩).val) = z ∘ Sum.inl :=
        (congrArg (fun z : G => z.val ∘ Sum.inl)
          (g.apply_symm_apply (h ⟨z, hz⟩).val)).trans (hbase ⟨z, hz⟩)
      exact ⟨⟨hz.1, he ▸ ht⟩, hz.2⟩
  let gj : {x : X | f x ∈ B ∩ T} ≃ₜ {z : G | z.val ∘ Sum.inl ∈ B} :=
    g.subtype (fun x => and_iff_left (hTval x))
  let j := (Homeomorph.setCongr hd |>.trans h).trans gj.symm
  refine ⟨P, marks, hP, hmarks, j, ?_, ?_, ?_⟩
  · let ρ : ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) → (Fin m ⊕ Fin n) ⊕ Fin n :=
      Sum.elim Sum.inl (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
    apply dCongr (dPull hdef ρ)
    intro z
    change (∃ a : cylinder (B ∩ T) P, z ∘ Sum.inl = a.val ∧ z ∘ Sum.inr = (j a).val.val) ↔
      ∃ a : cylinder B P, (z ∘ ρ) ∘ Sum.inl = a.val ∧ (z ∘ ρ) ∘ Sum.inr = (h a).val.val
    have he₁ : (z ∘ ρ) ∘ Sum.inl = z ∘ Sum.inl := rfl
    have he₂ : (z ∘ ρ) ∘ Sum.inr = Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    rw [he₁, he₂]
    have right_eq (a : cylinder B P) :
        (h a).val.val = Sum.elim (a.val ∘ Sum.inl) ((h a).val.val ∘ Sum.inr) := by
      rw [← hbase a, Sum.elim_comp_inl_inr]
    constructor
    · rintro ⟨a, ha, hz⟩
      let a' := Homeomorph.setCongr hd a
      refine ⟨a', ha, ?_⟩
      rw [right_eq a']
      exact congrArg₂ Sum.elim (congrArg (fun x => x ∘ Sum.inl) ha) hz
    · rintro ⟨a, ha, hz⟩
      refine ⟨(Homeomorph.setCongr hd).symm a, ha, ?_⟩
      have he := congrArg (fun x => x ∘ Sum.inr) hz
      exact he
  · intro a
    have he := congrArg (fun z : G => z.val ∘ Sum.inl)
      (g.apply_symm_apply (h (Homeomorph.setCongr hd a)).val)
    exact he.trans (hbase (Homeomorph.setCongr hd a))
  · intro i a
    exact (hm i (Homeomorph.setCongr hd a)).trans
      (and_iff_right (h (Homeomorph.setCongr hd a)).val.property)

open JointGeometry.GEO13_Pure (definableIffSemialgebraic definableMapIffSemialgebraicMap pureIsOMinimal)
open private definable_reindex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure

private theorem pure_family_iff (S : Set (Fin m ⊕ Fin n → F)) :
    Definable (pureExpansion F) S ↔ SemialgebraicFamily S :=
  (definable_reindex finSumFinEquiv S).trans (definableIffSemialgebraic _)

private theorem pure_chart {D : Set (Fin m ⊕ Fin n → F)} {f : D → Fin k → F}
    (hf : DefinableMap (pureExpansion F) f) : SemialgebraicChart f := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let D' := {z : Fin (m + n) → F | z ∘ e ∈ D}
  let g (z : D') := f ⟨z.val ∘ e, z.property⟩
  apply (definableMapIffSemialgebraicMap g).mp
  apply dCongr (dPull hf (Sum.map e id))
  intro z
  change (∃ a : D', z ∘ Sum.inl = a.val ∧ z ∘ Sum.inr = g a) ↔
    ∃ a : D, (z ∘ Sum.inl) ∘ e = a.val ∧ z ∘ Sum.inr = f a
  constructor
  · rintro ⟨a, ha, hz⟩
    exact ⟨⟨a.val ∘ e, a.property⟩, congrArg (fun x => x ∘ e) ha, hz⟩
  · rintro ⟨a, ha, hz⟩
    have he : (z ∘ Sum.inl) ∘ e ∈ D := ha.symm ▸ a.property
    exact ⟨⟨z ∘ Sum.inl, he⟩, rfl, by simpa [g, ha] using hz⟩

private theorem reindex_output {ι κ τ : Type*} {D : Set (ι → F)} {f : D → κ → F}
    (e : τ ≃ κ) (hf : DefinableMap E f) : DefinableMap E (fun z => f z ∘ e) := by
  apply dCongr (dPull hf (Sum.map id e.symm))
  intro z
  change (∃ a : D, z ∘ Sum.inl = a.val ∧ z ∘ Sum.inr = f a ∘ e) ↔
    ∃ a : D, z ∘ Sum.inl = a.val ∧ (z ∘ Sum.inr) ∘ e.symm = f a
  constructor <;> rintro ⟨a, ha, hz⟩ <;> refine ⟨a, ha, ?_⟩
  · simp [hz, Function.comp_assoc]
  · rw [← hz]
    simp [Function.comp_assoc]

/-- Semialgebraic Hardt triviality for families, by specialization to the pure field. -/
theorem semialgebraic_hardt : semialgebraicFamilyStatement.{u} := by
  intro F _ _ _ _ m n k X Y hX hY
  obtain ⟨parts, hparts, hcharts⟩ :=
    compatible_hardt (pureExpansion F) (pureIsOMinimal F) X Y
      ((pure_family_iff X).mpr hX) (fun i => ⟨(pure_family_iff _).mpr (hY i).1, (hY i).2⟩)
  refine ⟨parts, hparts.1, ?_, fun b => hparts.2.2 b (mem_univ _), ?_⟩
  · intro B hB
    obtain ⟨hne, _, hd⟩ := hparts.2.1 B hB
    exact ⟨hne, (definableIffSemialgebraic B).mp hd⟩
  · intro B hB
    obtain ⟨P, M, hP, hM, h, hh, hb, hm⟩ := hcharts B hB
    exact ⟨P, M, (definableIffSemialgebraic P).mp hP,
      fun i => ⟨(definableIffSemialgebraic _).mp (hM i).1, (hM i).2⟩,
      h, pure_chart (reindex_output finSumFinEquiv.symm hh), hb, hm⟩

/-- Semialgebraic Hardt triviality for continuous maps over their specified target. -/
theorem semialgebraic_hardt_map : semialgebraicMapStatement.{u} := by
  intro F _ _ _ _ m n k X T f Y hX hT hf hTval hY hcont
  obtain ⟨parts, hparts, hcharts⟩ :=
    compatible_hardt_map (pureExpansion F) (pureIsOMinimal F) X T f Y
      ((definableIffSemialgebraic X).mpr hX) ((definableIffSemialgebraic T).mpr hT)
      ((definableMapIffSemialgebraicMap f).mpr hf) hTval
      (fun i => ⟨(definableIffSemialgebraic _).mpr (hY i).1, (hY i).2⟩) hcont
  refine ⟨parts, hparts.1, ?_, hparts.2.2, ?_⟩
  · intro B hB
    obtain ⟨hne, hsub, hd⟩ := hparts.2.1 B hB
    exact ⟨hne, hsub, (definableIffSemialgebraic B).mp hd⟩
  · intro B hB
    obtain ⟨P, M, hP, hM, h, hh, hb, hm⟩ := hcharts B hB
    exact ⟨P, M, (definableIffSemialgebraic P).mp hP,
      fun i => ⟨(definableIffSemialgebraic _).mp (hM i).1, (hM i).2⟩,
      h, pure_chart hh, hb, hm⟩

end
end JointGeometry.GEO13_C05_03
