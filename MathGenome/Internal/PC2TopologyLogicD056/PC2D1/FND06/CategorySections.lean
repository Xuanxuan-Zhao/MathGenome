import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CategorySections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.CategorySections
open Spaces Analytic C02_01 Set TopologicalSpace Filter PC2D1.FND05.SequenceTrees
open scoped Topology
open private followBranch from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hull
open private refine_cyl from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_03
open private complement_test from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CategoryKernel
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [PolishSpace X] [PolishSpace Y]

private abbrev Basic (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] :=
  ↥(countableBasis Y)
private abbrev Code (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] :=
  List ℕ → Basic Y → ℕ

private def part (F : Set ((X × Y) × Baire)) (x : X) (s : List ℕ) : Set Y :=
  {y | ∃ a ∈ cylinder s, ((x,y),a) ∈ F}

omit [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y] in
private theorem splitPart (F : Set ((X × Y) × Baire)) (x : X) (s : List ℕ) :
    part F x s ⊆ ⋃ i : ℕ, part F x (s ++ [i]) := by
  rintro y ⟨a, ha, hf⟩
  refine mem_iUnion.mpr ⟨a s.length, a, ?_, hf⟩
  change initial a s.length = s at ha
  change initial a (s ++ [_]).length = _
  simp only [List.length_append, List.length_singleton]
  have e : initial a (s.length + 1) = initial a s.length ++ [a s.length] := by
    unfold initial
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]
  rw [e, ha]

private theorem cyl_open (s : List ℕ) : IsOpen (cylinder s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  change initial a s.length = s at ha
  exact mem_of_superset ((PiNat.isOpen_cylinder (fun _ => ℕ) a s.length).mem_nhds
    (PiNat.self_mem_cylinder a s.length)) (by rw [← cylinder_initial, ha])

omit [PolishSpace X] in
private theorem part_bp {F : Set ((X × Y) × Baire)} (hf : IsClosed F)
    (x : X) (s : List ℕ) : BaireMeasurableSet (part F x s) := by
  apply Regularity.analytic_baire
  borelize Y
  let D := {p : Y × Baire | p.2 ∈ cylinder s ∧ ((x,p.1),p.2) ∈ F}
  have hd : MeasurableSet D :=
    ((cyl_open s).preimage continuous_snd).measurableSet.inter
      (hf.preimage ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurableSet
  have e : part F x s = Prod.fst '' D := by
    ext y
    exact ⟨fun ⟨a,h,k⟩ => ⟨(y,a),⟨h,k⟩,rfl⟩, by
      rintro ⟨⟨z,a⟩,⟨h,k⟩,rfl⟩
      exact ⟨a,h,k⟩⟩
  rw [e]
  exact analytic_projection (analytic_of_borel hd)

private theorem local_test {S U : Set Y} (hs : BaireMeasurableSet S) (hu : IsOpen U) :
    ¬ IsMeagre (S ∩ U) ↔ ∃ T : Basic Y, T.val ⊆ U ∧ IsMeagre (Sᶜ ∩ T.val) := by
  have e := complement_test hs.compl hu
  rw [compl_compl] at e
  rw [e]
  exact ⟨fun ⟨T,ht,h⟩ => ⟨⟨T,ht⟩,h⟩, fun ⟨T,h⟩ => ⟨T.val,T.property,h⟩⟩

/- A marked cell (s,W) requires a child inside every basic subopen U of W,
   and an actual witness extending s in every such U. This gives density
   at all scales and allows overlapping cells. -/
private def valid (F : Set ((X × Y) × Baire)) (V : Set Y) (x : X) (c : Code Y) :=
  (∀ W : Basic Y, W.val ⊆ V → c [] W = 1) ∧
  ∀ (s : List ℕ) (W U : Basic Y), U.val ⊆ W.val → c s W = 1 →
    (∃ (i : ℕ) (T : Basic Y), T.val ⊆ U.val ∧ c (s ++ [i]) T = 1) ∧
    (U.val ∩ part F x s).Nonempty

omit [PolishSpace X] in
private theorem build {F : Set ((X × Y) × Baire)} (hf : IsClosed F)
    {x : X} {V : Set Y} (h : IsMeagre ((part F x [])ᶜ ∩ V)) :
    ∃ c, valid F V x c := by
  classical
  refine ⟨fun s W => if IsMeagre ((part F x s)ᶜ ∩ W.val) then 1 else 0, ?_⟩
  unfold valid
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  refine ⟨fun W hw => h.mono (inter_subset_inter_right _ hw), ?_⟩
  intro s W U hu hw
  have ho := isOpen_of_mem_countableBasis U.property
  have hn : ¬ IsMeagre (part F x s ∩ U.val) := by
    intro hm
    apply not_isMeagre_of_isOpen ho (nonempty_of_mem_countableBasis U.property)
    apply (hm.union hw).mono
    intro y hy
    by_cases hp : y ∈ part F x s
    · exact .inl ⟨hp,hy⟩
    · exact .inr ⟨hp,hu hy⟩
  constructor
  · by_contra he
    apply hn
    have hm : ∀ i : ℕ, IsMeagre (part F x (s ++ [i]) ∩ U.val) := by
      intro i
      by_contra hn'
      exact he ⟨i, (local_test (part_bp hf x _) ho).mp hn'⟩
    apply (isMeagre_iUnion hm).mono
    rintro y ⟨hy,hU⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (splitPart F x s hy)
    exact mem_iUnion.mpr ⟨i, hi, hU⟩
  · by_contra he
    exact hn (IsMeagre.empty.mono fun y hy => (he ⟨y,hy.2,hy.1⟩).elim)

private instance basic_count : Countable (Basic Y) := countable_countableBasis Y

private def region (c : Code Y) (s : List ℕ) : Set Y :=
  {y | ∃ W : Basic Y, c s W = 1 ∧ y ∈ W.val}

private theorem regionOpen (c : Code Y) (s : List ℕ) : IsOpen (region c s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨W,h,hy⟩
  exact mem_of_superset ((isOpen_of_mem_countableBasis W.property).mem_nhds hy)
    fun z hz => ⟨W,h,hz⟩

omit [PolishSpace X] in
/- Off the countable union of the boundaries of the open child unions,
   every point in a marked cell can continue down some branch. The hit
   tests put the resulting pair in the closure of F. -/
private theorem recover {F : Set ((X × Y) × Baire)} (hf : IsClosed F)
    {x : X} {V : Set Y} (hv : IsOpen V) {c : Code Y} (hc : valid F V x c) :
    IsMeagre ((part F x [])ᶜ ∩ V) := by
  let D (s : List ℕ) := ⋃ i : ℕ, region c (s ++ [i])
  have step (s : List ℕ) : region c s ⊆ closure (D s) ∩ closure (part F x s) := by
    rintro y ⟨W,hw,hy⟩
    have aux (O : Set Y) (ho : IsOpen O) (hyo : y ∈ O) :
        (O ∩ D s).Nonempty ∧ (O ∩ part F x s).Nonempty := by
      obtain ⟨U,hu,_,hsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
        (show y ∈ O ∩ W.val from ⟨hyo,hy⟩) (ho.inter (isOpen_of_mem_countableBasis W.property))
      obtain ⟨⟨i,T,ht,hc'⟩,z,hz,hp⟩ := hc.2 s W ⟨U,hu⟩ (hsub.trans inter_subset_right) hw
      obtain ⟨w,hw'⟩ := nonempty_of_mem_countableBasis T.property
      exact ⟨⟨w,(hsub (ht hw')).1,mem_iUnion.mpr ⟨i,T,hc',hw'⟩⟩,z,(hsub hz).1,hp⟩
    exact ⟨mem_closure_iff.mpr fun O ho hyo => (aux O ho hyo).1,
      mem_closure_iff.mpr fun O ho hyo => (aux O ho hyo).2⟩
  have he : ∀ᶠ y in residual Y, ∀ s, y ∈ closure (D s) ↔ y ∈ D s := by
    apply eventually_countable_forall.mpr
    intro s
    have ho : IsOpen (D s) := isOpen_iUnion fun _ => regionOpen _ _
    exact eventuallyEqSet_iff.mp (closure_residualEq ho.isLocallyClosed)
  apply mem_of_superset he
  rintro y h ⟨hn,hy⟩
  apply hn
  obtain ⟨W,hw,hyw,hsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hv
  have root : y ∈ region c [] := ⟨⟨W,hw⟩,hc.1 _ hsub,hyw⟩
  obtain ⟨a,ha⟩ := followBranch (fun s => y ∈ region c s) root
    (fun s hs => mem_iUnion.mp ((h s).mp (step s hs).1))
  refine ⟨a, by simp [cylinder,initial], ?_⟩
  rw [← hf.closure_eq]
  apply mem_closure_iff_nhds.mpr
  intro O ho
  obtain ⟨U,hu,B,hb,hsub'⟩ := mem_nhds_prod_iff.mp ho
  obtain ⟨n,hb'⟩ := refine_cyl hb
  have hp : initial a n = (List.range n).map a := by
    apply List.ext_getElem <;> simp [initial]
  have hh : y ∈ region c (initial a n) := hp.symm ▸ ha n
  have hu' : (fun z => (x,z)) ⁻¹' U ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt hu
  obtain ⟨z,hz,b,hb'',hf'⟩ := mem_closure_iff_nhds.mp (step _ hh).2 _ hu'
  rw [cylinder_initial] at hb''
  exact ⟨((x,z),b),hsub' ⟨hz,hb' hb''⟩,hf'⟩

private theorem allA {ι : Sort*} [Countable ι] {p : X → ι → Prop}
    (h : ∀ i, analytic {x | p x i}) : analytic {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i : PLift ι, {x | p x i.down} by ext x; simp; exact ⟨fun h i => h i.down, fun h i => h ⟨i⟩⟩]
  exact analytic_iInter fun i => h i.down

private theorem andA {p q : X → Prop} (hp : analytic {x | p x}) (hq : analytic {x | q x}) :
    analytic {x | p x ∧ q x} := by
  let D : Bool → Set X := fun b => if b then {x | p x} else {x | q x}
  have hd : ∀ b, analytic (D b) := by rintro (_|_) <;> simp [D,hp,hq]
  have e : {x | p x ∧ q x} = ⋂ b, D b := by ext; simp [D, and_comm]
  rw [e]
  exact analytic_iInter hd

private theorem openA {S : Set X} (h : IsOpen S) : analytic S := by
  borelize X
  exact analytic_of_borel h.measurableSet

private theorem impA {p q : X → Prop} (hp : IsOpen {x | ¬ p x}) (hq : analytic {x | q x}) :
    analytic {x | p x → q x} := by
  let D : Bool → Set X := fun b => if b then {x | ¬ p x} else {x | q x}
  have hd : ∀ b, analytic (D b) := by
    rintro (_|_)
    · exact hq
    · exact openA hp
  have e : {x | p x → q x} = ⋃ b, D b := by ext; simp [D, imp_iff_not_or, or_comm]
  rw [e]
  exact analytic_iUnion hd

private theorem prodPolish {Z : Type*} {T : Type*} [TopologicalSpace Z] [TopologicalSpace T]
    [PolishSpace Z] [PolishSpace T] : PolishSpace (Z × T) := by infer_instance

private theorem hitA {F : Set ((X × Y) × Baire)} (hf : IsClosed F)
    (s : List ℕ) (U : Basic Y) :
    analytic {p : X × Code Y | (U.val ∩ part F p.1 s).Nonempty} := by
  let D := {q : (X × Code Y) × (Y × Baire) |
    q.2.1 ∈ U.val ∧ q.2.2 ∈ cylinder s ∧ ((q.1.1,q.2.1),q.2.2) ∈ F}
  have e : {p : X × Code Y | (U.val ∩ part F p.1 s).Nonempty} = Prod.fst '' D := by
    ext p
    constructor
    · rintro ⟨y,hy,a,ha,hf'⟩
      exact ⟨(p,y,a),⟨hy,ha,hf'⟩,rfl⟩
    · rintro ⟨⟨p,y,a⟩,⟨hy,ha,hf'⟩,rfl⟩
      exact ⟨y,hy,a,ha,hf'⟩
  rw [e]
  have : PolishSpace ((X × Code Y) × (Y × Baire)) := prodPolish
  apply analytic_projection
  borelize ((X × Code Y) × (Y × Baire))
  apply analytic_of_borel
  exact ((isOpen_of_mem_countableBasis U.property).preimage
    continuous_snd.fst).measurableSet.inter
      (((cyl_open s).preimage continuous_snd.snd).measurableSet.inter
        (hf.preimage ((continuous_fst.fst.prodMk continuous_snd.fst).prodMk
          continuous_snd.snd)).measurableSet)

omit [PolishSpace X] in
private theorem bitOpen (s : List ℕ) (T : Basic Y) (B : Set ℕ) :
    IsOpen {p : X × Code Y | p.2 s T ∈ B} :=
  (isOpen_discrete B).preimage ((continuous_apply T).comp
    ((continuous_apply s).comp continuous_snd))

private theorem validA {F : Set ((X × Y) × Baire)} (hf : IsClosed F) (V : Set Y) :
    analytic {p : X × Code Y | valid F V p.1 p.2} := by
  unfold valid
  apply andA
  · apply allA
    intro W
    apply allA
    intro _
    exact openA (bitOpen [] W {1})
  apply allA
  intro s
  apply allA
  intro W
  apply allA
  intro U
  apply allA
  intro _
  apply impA
  · exact bitOpen s W {b | ¬ b = 1}
  apply andA
  · apply openA
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨i,T,ht,h⟩
    exact mem_of_superset ((bitOpen (X := X) (s ++ [i]) T {1}).mem_nhds h)
      fun q hq => ⟨i,T,ht,hq⟩
  exact hitA hf s U

omit [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y] in
private theorem root_eq (F : Set ((X × Y) × Baire)) (x : X) :
    sectionAt (Prod.fst '' F) x = part F x [] := by
  ext y
  constructor
  · rintro ⟨⟨⟨x',y'⟩,a⟩,hf,h⟩
    change (x',y') = (x,y) at h
    cases h
    exact ⟨a,by simp [cylinder,initial],hf⟩
  · rintro ⟨a,_,hf⟩
    exact ⟨((x,y),a),hf,rfl⟩

theorem analyticComeager {A : Set (X × Y)} (ha : analytic A) {V : Set Y} (hv : IsOpen V) :
    analytic {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)} := by
  obtain ⟨F,hf,rfl⟩ := (analytic_iff_closed A).mp ha
  have e : {x | IsMeagre ((sectionAt (Prod.fst '' F) x)ᶜ ∩ V)} =
      Prod.fst '' {p : X × Code Y | valid F V p.1 p.2} := by
    ext x
    simp only [mem_ofPred_eq, root_eq]
    constructor
    · intro h
      obtain ⟨c,hc⟩ := build hf h
      exact ⟨(x,c),hc,rfl⟩
    · rintro ⟨⟨x,c⟩,hc,rfl⟩
      exact recover hf hv hc
  rw [e]
  exact analytic_projection (validA hf V)

theorem analyticNonmeager {A : Set (X × Y)} (ha : analytic A) :
    analytic {x | ¬ IsMeagre (sectionAt A x)} := by
  have hb (x : X) : BaireMeasurableSet (sectionAt A x) := by
    obtain ⟨F,hf,rfl⟩ := (analytic_iff_closed A).mp ha
    rw [root_eq]
    exact part_bp hf x []
  have e : {x | ¬ IsMeagre (sectionAt A x)} =
      ⋃ W : Basic Y, {x | IsMeagre ((sectionAt A x)ᶜ ∩ W.val)} := by
    ext x
    simpa only [mem_ofPred_eq,mem_iUnion,inter_univ,subset_univ,true_and] using
      local_test (hb x) isOpen_univ
  rw [e]
  exact analytic_iUnion fun W => analyticComeager ha (isOpen_of_mem_countableBasis W.property)

theorem borelComeager {A : Set (X × Y)} (ha : @MeasurableSet _ (borel (X × Y)) A)
    {V : Set Y} (hv : IsOpen V) :
    @MeasurableSet X (borel X) {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)} := by
  have h := (CategoryInProduct.borelTest ha.compl hv).compl
  simpa only [compl_ofPred, not_not, sectionAt, mem_compl_iff] using h

theorem borelNonmeager {A : Set (X × Y)} (ha : @MeasurableSet _ (borel (X × Y)) A) :
    @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt A x)} := by
  simpa only [inter_univ] using CategoryInProduct.borelTest ha isOpen_univ

end PC2D1.FND06.CategorySections
