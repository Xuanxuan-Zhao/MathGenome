import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FaceLimits
import Mathlib.ModelTheory.Algebra.Ring.Definability
import Mathlib.Order.Interval.Set.Infinite

namespace JointGeometry.GEO13

open Set Filter Topology FirstOrder
open Specs.JointGeometry.GEO13_FaceLimits
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open private D dCongr dPull dAnd dNot dEx dFiniteAll dLe dLt dScalarSection
  nhds_openBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F} {n : ℕ}

local instance faceLimitsTopology : TopologicalSpace F := Preorder.topology F
local instance faceLimitsOrderTopology : OrderTopology F := ⟨rfl⟩

private def heightCoords (n : ℕ) : (Fin n ⊕ Fin 1 → F) ≃ₜ ((Fin n → F) × F) :=
  (Homeomorph.sumPiEquivProdPi (Fin n) (Fin 1) (fun _ => F)).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.piUnique fun _ : Fin 1 => F))

private theorem heightCoords_apply (z : Fin n ⊕ Fin 1 → F) :
    heightCoords n z = (z ∘ Sum.inl, z (.inr 0)) := rfl

private theorem dHeightGraph {D : Set (Fin n → F)} {f : (Fin n → F) → F} :
    DefinableMap E (fun x : D => fun _ : Fin 1 => f x) ↔
      Definable E (heightCoords n ⁻¹' ((fun x => (x, f x)) '' D)) := by
  unfold DefinableMap Specs.JointGeometry.GEO13_OMin.DefinableMap
  refine iff_of_eq (congrArg (Definable E) ?_)
  ext z
  rw [mem_preimage, heightCoords_apply]
  constructor
  · rintro ⟨⟨x, hx⟩, h₁, hy⟩
    exact ⟨x, hx, Prod.ext h₁.symm (congrFun hy 0).symm⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨⟨x, hx⟩, (congrArg Prod.fst h).symm, ?_⟩
    funext j
    fin_cases j
    exact (congrArg Prod.snd h).symm

private theorem dClosure {m : ℕ} {S : Set (Fin m → F)} (hS : Definable E S) :
    Definable E (closure S) := by
  have h := definable_closure_family E (ι := Empty)
    (definable_coordinates E (Sum.inr : Fin m → Empty ⊕ Fin m) hS)
  apply dCongr (definable_coordinates E (Sum.elim Empty.elim id) h)
  intro z
  change z ∈ closure S ↔ z ∈ closure S
  rfl

private theorem dClosureHeight {S : Set ((Fin n → F) × F)}
    (hS : Definable E (heightCoords n ⁻¹' S)) :
    Definable E (heightCoords n ⁻¹' closure S) := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let h : (Fin (n+1) → F) ≃ₜ ((Fin n → F) × F) :=
    (Homeomorph.piCongrLeft (Y := fun _ => F) e.symm).trans (heightCoords n)
  have hh : ∀ z, h z = heightCoords n (z ∘ e) := by
    intro z
    apply congrArg (heightCoords n : (Fin n ⊕ Fin 1 → F) → _)
    funext i
    simp [Homeomorph.piCongrLeft, Equiv.piCongrLeft]
  have h₁ : Definable E (h ⁻¹' S) :=
    dCongr (definable_coordinates E e hS) fun z => by simp [hh]
  have h₂ : Definable E (h ⁻¹' closure S) := by
    rw [h.preimage_closure]; exact dClosure h₁
  exact dCongr (definable_coordinates E e.symm h₂) fun z => by
    simp [hh, Function.comp_def]

private theorem closedHeightProjection (ho : IsOMinimal E) {S : Set ((Fin n → F) × F)}
    (hd : Definable E (heightCoords n ⁻¹' S)) (hc : IsClosed S)
    (hb : ∃ B : F, ∀ p ∈ S, |p.2| ≤ B) :
    IsClosed {x : Fin n → F | ∃ t : F, (x,t) ∈ S} := by
  obtain ⟨B, hb⟩ := hb
  have h := closed_projection E ho hd (hc.preimage (heightCoords n).continuous)
    ⟨B, fun z hz j => by
      fin_cases j
      exact hb (heightCoords n z) hz⟩
  convert h using 1
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, ht⟩
  · rintro ⟨y, hy⟩
    exact ⟨y 0, hy⟩

private theorem dPolynomialEq {ι : Type*} (p : MvPolynomial ι F) :
    Definable E {z | MvPolynomial.eval z p = 0} := by
  letI := Ring.compatibleRingOfRing F
  letI := orderedRingStructure F
  letI := E.interpretation
  letI : E.inclusion.IsExpansionOn F := E.preserves
  have h := Ring.mvPolynomial_zeroLocus_definable ({p} : Finset (MvPolynomial ι F))
  rw [MvPolynomial.zeroLocus_span] at h
  have hh := ((h.map_expansion (Language.LHom.sumInl :
    Language.ring →ᴸ orderedRingLanguage)).map_expansion E.inclusion).mono (subset_univ _)
  apply dCongr hh
  intro z
  simp only [Finset.coe_singleton,
    Set.forall_mem_singleton, MvPolynomial.aeval_eq_eval]

private theorem dInterval {ι : Type*} (j : ι) (a b : F) :
    D E (fun z => z j ∈ Icc a b) :=
  dAnd (dScalarSection (dLe (.inr 0 : ι ⊕ Fin 1) (.inl j)) a)
    (dScalarSection (dLe (.inl j : ι ⊕ Fin 1) (.inr 0)) b)

private def segmentPoint (x y : Fin n → F) (t : F) : Fin n → F :=
  (1 - t) • x + t • y

private theorem continuous_segmentPoint (x y : Fin n → F) :
    Continuous (segmentPoint x y) := by
  unfold segmentPoint
  fun_prop

private theorem segmentPoint_mem {D : Set (Fin n → F)} (hD : Convex F D)
    {x y : Fin n → F} (hx : x ∈ D) (hy : y ∈ D) {t : F} (ht : t ∈ Icc (0:F) 1) :
    segmentPoint x y t ∈ D := hD hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem dSegmentPoint (x y : Fin n → F) :
    DefinableMap E (fun z : {z : Fin 1 → F | z 0 ∈ Icc (0:F) 1} =>
      segmentPoint x y (z.val 0)) := by
  let T : MvPolynomial (Fin 1 ⊕ Fin n) F := .X (.inl 0)
  have hp (j : Fin n) : D E (fun z : Fin 1 ⊕ Fin n → F =>
      MvPolynomial.eval z (.X (.inr j) - ((1 - T) * .C (x j) + T * .C (y j))) = 0) :=
    dPolynomialEq _
  have he := dFiniteAll hp
  apply dCongr (dAnd (dInterval (.inl 0) 0 1) he)
  intro z
  simp only [T, map_sub, map_add, map_mul, map_one, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero]
  change (∃ p : {z : Fin 1 → F | z 0 ∈ Icc (0:F) 1}, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = segmentPoint x y (p.val 0)) ↔
    (_ ∧ ∀ j, z (.inr j) = segmentPoint x y (z (.inl 0)) j)
  constructor
  · rintro ⟨p, hp, h⟩
    have h0 : z (.inl 0) = p.val 0 := congrFun hp 0
    exact ⟨h0.symm ▸ p.property, fun j => h0.symm ▸ congrFun h j⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z ∘ Sum.inl, hz⟩, rfl, funext h⟩

private theorem segment_ivt (ho : IsOMinimal E) {D : Set (Fin n → F)}
    {f : (Fin n → F) → F}
    (hd : DefinableMap E (fun x : D => fun _ : Fin 1 => f x))
    (hc : ContinuousOn f D) (x y : Fin n → F)
    (hm : ∀ t ∈ Icc (0:F) 1, segmentPoint x y t ∈ D)
    {z : F} (hz : z ∈ Icc (f x) (f y)) :
    ∃ t ∈ Icc (0:F) 1, f (segmentPoint x y t) = z := by
  let p : Icc (0:F) 1 → F := fun t => f (segmentPoint x y t)
  have hdp := definable_composition E (dSegmentPoint (E := E) x y) hd
    (fun t => hm (t.val 0) t.property)
  have hcp : Continuous p := (hc.comp (continuous_segmentPoint x y).continuousOn
    (fun t ht => hm t ht)).domRestrict
  have hp := definable_intermediate_value E ho (ordConnected_Icc) p hdp hcp
  have h0 : f x ∈ range p := ⟨⟨0, by simp⟩, by simp [p, segmentPoint]⟩
  have h1 : f y ∈ range p := ⟨⟨1, by simp⟩, by simp [p, segmentPoint]⟩
  obtain ⟨t, ht⟩ := hp.out h0 h1 hz
  exact ⟨t, t.property, ht⟩

private theorem openBox_isOpen (l r : Fin n → F) : IsOpen (openBox l r) := by
  change IsOpen {x : Fin n → F | ∀ i, x i ∈ Ioo (l i) (r i)}
  rw [show {x : Fin n → F | ∀ i, x i ∈ Ioo (l i) (r i)} =
    univ.pi (fun i => Ioo (l i) (r i)) by ext; simp]
  exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

private theorem openBox_convex (l r : Fin n → F) : Convex F (openBox l r) := by
  change Convex F {x : Fin n → F | ∀ i, x i ∈ Ioo (l i) (r i)}
  rw [show {x : Fin n → F | ∀ i, x i ∈ Ioo (l i) (r i)} =
    univ.pi (fun i => Ioo (l i) (r i)) by ext; simp]
  exact convex_pi (fun _ _ => convex_Ioo _ _)

private theorem closureGraph_interval (ho : IsOMinimal E) {D : Set (Fin n → F)}
    {f : (Fin n → F) → F} (hD : Convex F D)
    (hd : DefinableMap E (fun x : D => fun _ : Fin 1 => f x)) (hc : ContinuousOn f D)
    {x : Fin n → F} {a b c : F}
    (ha : (x,a) ∈ closure ((fun x => (x, f x)) '' D))
    (hb : (x,b) ∈ closure ((fun x => (x, f x)) '' D)) (hc' : c ∈ Ioo a b) :
    (x,c) ∈ closure ((fun x => (x, f x)) '' D) := by
  apply mem_closure_iff.mpr
  intro U hU hxc
  obtain ⟨V,W,hV,hW,hx,_,hVW⟩ := isOpen_prod_iff.mp hU x c hxc
  obtain ⟨q, hq, hqV⟩ := (nhds_openBox x).mem_iff.mp (hV.mem_nhds hx)
  let l := q ∘ Sum.inl
  let r := q ∘ Sum.inr
  let box := openBox l r
  obtain ⟨_, ⟨hybox, hyc⟩, y, hy, rfl⟩ := mem_closure_iff.mp ha
    (box ×ˢ Iio c) ((openBox_isOpen l r).prod isOpen_Iio) ⟨hq, hc'.1⟩
  obtain ⟨_, ⟨hzbox, hcz⟩, z, hz, rfl⟩ := mem_closure_iff.mp hb
    (box ×ˢ Ioi c) ((openBox_isOpen l r).prod isOpen_Ioi) ⟨hq, hc'.2⟩
  obtain ⟨t, ht, hft⟩ := segment_ivt ho hd hc y z
    (fun t ht => segmentPoint_mem hD hy hz ht) ⟨hyc.le,hcz.le⟩
  refine ⟨(segmentPoint y z t, f (segmentPoint y z t)), ?_,
    segmentPoint y z t, segmentPoint_mem hD hy hz ht, rfl⟩
  apply hVW
  exact ⟨hqV (segmentPoint_mem (openBox_convex l r) hybox hzbox ht), hft.symm ▸ ‹c ∈ W›⟩

theorem extend_convex_section : convexSectionExtensionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n D H f hD hd hc hH hfin hb hgraph
  classical
  let C : Set ((Fin n → F) × F) := closure ((fun x => (x, f x)) '' D)
  have hCH : C ⊆ H := closure_minimal (by rintro _ ⟨x,hx,rfl⟩; exact hgraph x hx) hH
  have hdc : Definable E (heightCoords n ⁻¹' C) := dClosureHeight (dHeightGraph.mp hd)
  have hbc : ∃ B : F, ∀ p ∈ C, |p.2| ≤ B := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun p hp => hB p (hCH hp)⟩
  have hproj : {x | ∃ t, (x,t) ∈ C} = closure D := by
    apply subset_antisymm
    · rintro x ⟨t, ht⟩
      exact (closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact subset_closure hy)
        (isClosed_closure.preimage continuous_fst) ht : x ∈ closure D)
    · exact closure_minimal (fun x hx => ⟨f x, subset_closure ⟨x,hx,rfl⟩⟩)
        (closedHeightProjection ho hdc isClosed_closure hbc)
  have hunique : ∀ x a b, (x,a) ∈ C → (x,b) ∈ C → a = b := by
    have noLt : ∀ x a b, (x,a) ∈ C → (x,b) ∈ C → ¬ a < b := by
      intro x a b ha hb hab
      exact (Ioo_infinite hab) ((hfin x).subset fun c hc' =>
        hCH (closureGraph_interval ho hD hd hc ha hb hc'))
    intro x a b ha hb
    exact le_antisymm (le_of_not_gt (noLt x b a hb ha)) (le_of_not_gt (noLt x a b ha hb))
  have hExists : ∀ x : closure D, ∃ t, (x.val,t) ∈ C := by
    rintro ⟨x,hx⟩
    rw [← hproj] at hx
    exact hx
  let g : (Fin n → F) → F := fun x =>
    if hx : x ∈ closure D then (hExists ⟨x,hx⟩).choose else 0
  have hg : ∀ x ∈ closure D, (x,g x) ∈ C := by
    intro x hx
    simpa only [g, dite_eq_left hx] using (hExists ⟨x,hx⟩).choose_spec
  have heq : C = (fun x => (x, g x)) '' closure D := by
    ext ⟨x,t⟩
    constructor
    · intro ht
      have hx : x ∈ closure D := by rw [← hproj]; exact ⟨t,ht⟩
      exact ⟨x,hx,Prod.ext rfl (hunique x _ _ (hg x hx) ht)⟩
    · rintro ⟨y,hy,hey⟩
      exact hey ▸ hg y hy
  refine ⟨g, ?_, fun x hx => hunique x _ _ (hg x (subset_closure hx))
    (subset_closure ⟨x,hx,rfl⟩), dHeightGraph.mpr (heq ▸ hdc), heq⟩
  intro x hx
  change Tendsto g (𝓝[closure D] x) (𝓝 (g x))
  apply (nhds_basis_Ioo (g x)).tendsto_right_iff.mpr
  rintro ⟨l,r⟩ ⟨hl,hr⟩
  let P := {y : Fin n → F | ∃ t : F, (y,t) ∈ C ∩ (Prod.snd ⁻¹' (Ioo l r)ᶜ)}
  have hdp : Definable E (heightCoords n ⁻¹' (C ∩ (Prod.snd ⁻¹' (Ioo l r)ᶜ))) :=
    dAnd hdc (dNot (dAnd
      (dScalarSection (dLt (.inr 0 : (Fin n ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0))) l)
      (dScalarSection (dLt (.inl (.inr 0) : (Fin n ⊕ Fin 1) ⊕ Fin 1) (.inr 0)) r)))
  have hp : IsClosed P := closedHeightProjection ho hdp
    (isClosed_closure.inter (isOpen_Ioo.isClosed_compl.preimage continuous_snd))
    (by obtain ⟨B,hB⟩ := hbc; exact ⟨B, fun p hp => hB p hp.1⟩)
  have hxP : x ∉ P := by
    rintro ⟨t,ht,ht'⟩
    exact ht' (hunique x _ _ ht (hg x hx) ▸ (show g x ∈ Ioo l r from ⟨hl,hr⟩))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hp.isOpen_compl.mem_nhds hxP), self_mem_nhdsWithin]
    with y hy hyD
  exact not_not.mp (fun h => hy ⟨g y, hg y hyD, h⟩)

theorem closure_open_band : bandClosureStatement.{u} := by
  intro F _ _ _ _ n D f g hf hg hfg
  let A : Set ((Fin n → F) × F) := {p | p.1 ∈ D ∧ f p.1 < p.2 ∧ p.2 < g p.1}
  let B : Set ((Fin n → F) × F) :=
    {p | p.1 ∈ closure D ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1}
  change closure A = B
  have hB : IsClosed B := by
    let e : (closure D × F) → ((Fin n → F) × F) := Prod.map Subtype.val id
    have he : IsClosedMap e :=
      (isClosed_closure.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap
    let S : Set (closure D × F) :=
      {p | f p.1.val ≤ p.2} ∩ {p | p.2 ≤ g p.1.val}
    have hs : IsClosed S := (isClosed_le (hf.domRestrict.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hg.domRestrict.comp continuous_fst))
    convert he S hs using 1
    ext ⟨x,t⟩
    constructor
    · rintro ⟨hx,hl,hr⟩
      exact ⟨(⟨x,hx⟩,t), ⟨hl,hr⟩, rfl⟩
    · rintro ⟨⟨y,u⟩,⟨hl,hr⟩,heq⟩
      have h₁ : y.val = x := congrArg Prod.fst heq
      have h₂ : u = t := congrArg Prod.snd heq
      exact ⟨h₁ ▸ y.property, h₁ ▸ h₂ ▸ hl, h₁ ▸ h₂ ▸ hr⟩
  have hAB : A ⊆ B := fun _ hp => ⟨subset_closure hp.1,hp.2.1.le,hp.2.2.le⟩
  apply (closure_minimal hAB hB).antisymm
  rintro ⟨x,y⟩ ⟨hx,hl,hr⟩
  have hvertical (x : Fin n → F) (hx : x ∈ D) (u : F) (hu : u ∈ Icc (f x) (g x)) :
      (x,u) ∈ closure A := by
    have hmem : u ∈ closure (Ioo (f x) (g x)) := by
      rw [closure_Ioo (hfg x hx).ne]; exact hu
    have hcont : Continuous (fun t : F => (x,t)) := continuous_const.prodMk continuous_id
    exact hcont.continuousAt.continuousWithinAt.mem_closure hmem
        (fun t ht => ⟨hx,ht.1,ht.2⟩)
  have hparam : ∃ t ∈ Icc (0:F) 1, (1-t)*f x+t*g x = y := by
    by_cases h : f x = g x
    · refine ⟨0, by simp, ?_⟩
      simpa using le_antisymm hl (hr.trans_eq h.symm)
    · have hpos : 0 < g x - f x := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
      refine ⟨(y-f x)/(g x-f x), ⟨div_nonneg (sub_nonneg.mpr hl) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hr _)⟩, ?_⟩
      field_simp [hpos.ne']
      ring
  obtain ⟨t,ht,heq⟩ := hparam
  let P := fun z => (z,(1-t)*f z+t*g z)
  have hP : ContinuousOn P (closure D) :=
    continuous_id.continuousOn.prodMk ((continuousOn_const.mul hf).add (continuousOn_const.mul hg))
  have hm : MapsTo P D (closure A) := by
    intro z hz
    apply hvertical z hz
    have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr (hfg z hz).le)
    have h₂ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hfg z hz).le)
    exact ⟨by nlinarith, by nlinarith⟩
  have hh := hm.closure_of_continuousOn hP hx
  rw [closure_closure] at hh
  exact (Prod.ext rfl heq : P x = (x,y)) ▸ hh

private theorem openSimplex_subset_hull (s : Finset (Fin n → F)) :
    openSimplex s ⊆ convexHull F (s : Set (Fin n → F)) := by
  rintro x ⟨a,ha,hs,hx⟩
  exact Finset.mem_convexHull'.mpr ⟨a,fun y hy => (ha y hy).le,hs,hx⟩

private theorem sum_mix_smul {ι M : Type*} [AddCommMonoid M] [Module F M]
    (s : Finset ι) (v : ι → M) (a b : ι → F) (c d : F) :
    (∑ i ∈ s, (c * a i + d * b i) • v i) =
      c • (∑ i ∈ s, a i • v i) + d • (∑ i ∈ s, b i • v i) := by
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private theorem convex_openSimplex (s : Finset (Fin n → F)) :
    Convex F (openSimplex s) := by
  rintro x ⟨a,ha,has,hax⟩ y ⟨b,hb,hbs,hby⟩ c d hc hd hcd
  refine ⟨fun i => c*a i+d*b i, ?_, ?_, ?_⟩
  · intro i hi
    have hpos : 0 < c ∨ 0 < d := by
      by_contra! h; linarith [h.1,h.2]
    rcases hpos with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (ha i hi)) (mul_nonneg hd (hb i hi).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc (ha i hi).le) (mul_pos h (hb i hi))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, has, hbs, hcd]
  · rw [sum_mix_smul, hax, hby]

private theorem openSimplex_nonempty {s : Finset (Fin n → F)} (hs : s.Nonempty) :
    (openSimplex s).Nonempty := by
  have hp : (0:F) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨∑ y ∈ s, (s.card : F)⁻¹ • y, fun _ => (s.card : F)⁻¹,
    fun _ _ => inv_pos.mpr hp, ?_, rfl⟩
  simp [nsmul_eq_mul, hp.ne']

private theorem hull_subset_closure_openSimplex (s : Finset (Fin n → F)) :
    convexHull F (s : Set (Fin n → F)) ⊆ closure (openSimplex s) := by
  classical
  intro x hx
  obtain ⟨a,ha,has,hax⟩ := Finset.mem_convexHull'.mp hx
  have hs : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at has
  obtain ⟨y,b,hb,hbs,hby⟩ := openSimplex_nonempty hs
  have hmaps : MapsTo (segmentPoint x y) (Ioo (0:F) 1) (openSimplex s) := by
    intro t ht
    refine ⟨fun i => (1-t)*a i+t*b i, ?_, ?_, ?_⟩
    · exact fun i hi => add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2.le) (ha i hi)) (mul_pos ht.1 (hb i hi))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, has, hbs]
    · rw [sum_mix_smul, hax, hby]
      rfl
  have h0 : (0:F) ∈ closure (Ioo (0:F) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩
  simpa [segmentPoint] using
    (continuous_segmentPoint x y).continuousAt.continuousWithinAt.mem_closure h0 hmaps

private theorem closed_hull (ho : IsOMinimal E) (s : Finset (Fin n → F)) :
    IsClosed (convexHull F (s : Set (Fin n → F))) := by
  classical
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let v : Fin m → Fin n → F := fun i => (e i).val
  let W : Set (Fin m → F) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let P : (Fin m → F) → Fin n → F := fun w => ∑ i, w i • v i
  have hW : IsClosed W := by
    change IsClosed ({w : Fin m → F | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1})
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hdW : Definable E W := by
    have hnonneg (i : Fin m) : D E (fun z : Fin m → F => 0 ≤ z i) :=
      dScalarSection (dLe (.inr 0 : Fin m ⊕ Fin 1) (.inl i)) 0
    apply dCongr (dAnd (dFiniteAll hnonneg)
      (dPolynomialEq ((∑ i : Fin m, MvPolynomial.X i) - 1)))
    intro z
    simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, sub_eq_zero]
  have hdP : DefinableMap E (fun w : W => P w.val) := by
    have hp (j : Fin n) : D E (fun z : Fin m ⊕ Fin n → F =>
        MvPolynomial.eval z (.X (.inr j) -
          ∑ i : Fin m, .X (.inl i) * .C (v i j)) = 0) := dPolynomialEq _
    apply dCongr (dAnd (dPull hdW Sum.inl) (dFiniteAll hp))
    intro z
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    change (∃ w : W, z ∘ Sum.inl = w.val ∧ z ∘ Sum.inr = P w.val) ↔ _
    have hp' : ∀ w j, P w j = ∑ i : Fin m, w i * v i j := by
      intro w j
      simp [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, heq⟩
      refine ⟨hw.symm ▸ w.property, fun j => ?_⟩
      have hj := congrFun heq j
      rw [hp', ← hw] at hj
      exact hj
    · rintro ⟨hw, hs⟩
      exact ⟨⟨_,hw⟩,rfl,funext fun j => (hs j).trans (hp' _ j).symm⟩
  have hb : ∃ B : F, ∀ w ∈ W, ∀ i, |w i| ≤ B := by
    refine ⟨1, fun w hw i => ?_⟩
    rw [abs_of_nonneg (hw.1 i), ← hw.2]
    exact Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ i)
  have hP : Continuous (fun w : W => P w.val) := by
    unfold P
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  have hclosed := (closed_bounded_image E ho hdW hW hb hdP hP).1
  convert hclosed using 1
  ext x
  rw [Finset.mem_convexHull']
  have hsum {M : Type u} [AddCommMonoid M] (f : (Fin n → F) → M) :
      (∑ i : Fin m, f (v i)) = ∑ i ∈ s, f i :=
    (Fintype.sum_equiv e _ _ fun _ => rfl).trans (Finset.sum_coe_sort s f)
  constructor
  · rintro ⟨w,hn,hs,hx⟩
    exact ⟨⟨fun i => w (v i), fun i => hn _ (e i).property, (hsum w).trans hs⟩,
      (hsum (fun y => w y • y)).trans hx⟩
  · rintro ⟨⟨w,hw⟩,hx⟩
    let a : (Fin n → F) → F := fun y => if hy : y ∈ s then w (e.symm ⟨y,hy⟩) else 0
    have ha : ∀ i, a (v i) = w i := by intro i; simp [a,v,(e i).property]
    refine ⟨a, ?_, ?_, ?_⟩
    · intro y hy
      simpa [a,hy] using hw.1 (e.symm ⟨y,hy⟩)
    · rw [← hsum a]
      simpa only [ha] using hw.2
    · rw [← hsum (fun y => a y • y)]
      simpa only [ha] using hx

theorem closure_open_simplex : simplexClosureStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n s
  exact (closure_minimal (openSimplex_subset_hull s) (closed_hull ho s)).antisymm
    (hull_subset_closure_openSimplex s)

private theorem dHeightEqual {D U : Set (Fin n → F)} {f g : (Fin n → F) → F}
    (hf : DefinableMap E (fun x : D => fun _ : Fin 1 => f x))
    (hg : DefinableMap E (fun x : U => fun _ : Fin 1 => g x)) :
    Definable E {x | (x ∈ D ∧ x ∈ U) ∧ f x = g x} := by
  apply dCongr (dEx (dAnd (dHeightGraph.mp hf) (dHeightGraph.mp hg)))
  intro x
  change (_ ∧ _) ↔ ∃ z : Fin 1 → F,
    (x,z 0) ∈ (fun y => (y,f y)) '' D ∧ (x,z 0) ∈ (fun y => (y,g y)) '' U
  simp only [mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx,hxu⟩,he⟩
    exact ⟨fun _ => f x, ⟨x,hx,rfl,rfl⟩, ⟨x,hxu,rfl,he.symm⟩⟩
  · rintro ⟨z, ⟨_,hx,rfl,hf⟩, ⟨_,hxu,rfl,hg⟩⟩
    exact ⟨⟨hx,hxu⟩,hf.trans hg.symm⟩

private theorem ordered_section_rank (ho : IsOMinimal E)
    {D U : Set (Fin n → F)} (hDU : D ⊆ U) (hD : Convex F D) (hne : D.Nonempty)
    {k : ℕ} {f : Fin k → (Fin n → F) → F} {g : (Fin n → F) → F}
    (hf : ∀ i, DefinableMap E (fun x : D => fun _ : Fin 1 => f i x))
    (hg : DefinableMap E (fun x : U => fun _ : Fin 1 => g x))
    (hfc : ∀ i, ContinuousOn (f i) D) (hgc : ContinuousOn g U)
    (hmono : ∀ x ∈ D, StrictMono (fun i => f i x))
    (hex : ∀ x ∈ D, ∃ i, f i x = g x) :
    ∃ i, EqOn g (f i) D := by
  classical
  let r (x : D) : Fin k := (hex x.val x.property).choose
  have hr (x : D) : f (r x) x = g x := (hex x.val x.property).choose_spec
  let q : (Fin n → F) → F := fun x => if hx : x ∈ D then ((r ⟨x,hx⟩).val : F) else 0
  have hq (x : D) : q x = (r x).val := by simp [q,x.property]
  have hcd : ContinuousOn g D := hgc.mono hDU
  have hcq : ContinuousOn q D := by
    intro x hx
    let p : D := ⟨x,hx⟩
    let i := r p
    have hnear (j : Fin k) : ∀ᶠ y in 𝓝[D] x, g y = f j y → j = i := by
      by_cases hji : j = i
      · simp [hji]
      have hne : g x ≠ f j x := fun he =>
        hji ((hmono x hx).injective (he.symm.trans (hr p).symm))
      have hmem : {p : F × F | p.1 ≠ p.2} ∈ 𝓝 (g x,f j x) :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne
      filter_upwards [((hcd x hx).prodMk (hfc j x hx)).tendsto hmem] with y hy he
      exact (hy he).elim
    have hall := (Filter.eventually_all).mpr hnear
    refine (continuousWithinAt_const (b := q x)).congr_of_eventuallyEq ?_ rfl
    · filter_upwards [hall,self_mem_nhdsWithin (s := D) (a := x)] with y hy hyD
      let yp : D := ⟨y,hyD⟩
      have he := hy (r yp) (hr yp).symm
      exact (hq yp).trans ((congrArg (fun j : Fin k => (j.val : F)) he).trans (hq p).symm)
  have hdq : DefinableMap E (fun x : D => fun _ : Fin 1 => q x) := by
    let S (i : Fin k) : Set (Fin n ⊕ Fin 1 → F) :=
      {z | ((z ∘ Sum.inl ∈ D ∧ z ∘ Sum.inl ∈ U) ∧
        f i (z ∘ Sum.inl) = g (z ∘ Sum.inl)) ∧ z (.inr 0) = (i.val : F)}
    have hdS (i : Fin k) : Definable E (S i) := by
      apply dAnd (dPull (dHeightEqual (hf i) hg) Sum.inl)
      apply dCongr (dScalarSection
        (dAnd (dLe (.inl (.inr 0) : (Fin n ⊕ Fin 1) ⊕ Fin 1) (.inr 0))
          (dLe (.inr 0 : (Fin n ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0)))) (i.val : F))
      intro z
      exact le_antisymm_iff
    apply dHeightGraph.mpr
    convert (definable_finite_boolean E S hdS).2 using 1
    ext z
    rw [mem_iUnion, mem_preimage, heightCoords_apply, mem_image]
    constructor
    · rintro ⟨x,hx,he⟩
      have h₁ : x = z ∘ Sum.inl := congrArg Prod.fst he
      have h₂ : q x = z (.inr 0) := congrArg Prod.snd he
      exact ⟨r ⟨x,hx⟩, ⟨⟨h₁ ▸ hx,h₁ ▸ hDU hx⟩,h₁ ▸ hr ⟨x,hx⟩⟩,h₂.symm.trans (hq ⟨x,hx⟩)⟩
    · rintro ⟨i,⟨⟨hx,_⟩,he⟩,hi⟩
      let x : D := ⟨z ∘ Sum.inl,hx⟩
      have heq : r x = i := (hmono _ hx).injective ((hr x).trans he.symm)
      exact ⟨x.val,hx,Prod.ext rfl ((hq x).trans
        ((congrArg (fun j : Fin k => (j.val : F)) heq).trans hi.symm))⟩
  have hfin : (q '' D).Finite := (finite_range (fun j : Fin k => (j.val : F))).subset
    (by rintro _ ⟨x,hx,rfl⟩; exact ⟨r ⟨x,hx⟩,(hq ⟨x,hx⟩).symm⟩)
  have hnolt (x y : D) : ¬ q x < q y := by
    intro hlt
    apply Ioo_infinite hlt
    apply hfin.subset
    intro z hz
    obtain ⟨t,ht,heq⟩ := segment_ivt ho hdq hcq x.val y.val
      (fun t ht => segmentPoint_mem hD x.property y.property ht) ⟨hz.1.le,hz.2.le⟩
    exact ⟨_,segmentPoint_mem hD x.property y.property ht,heq⟩
  obtain ⟨x,hx⟩ := hne
  let p : D := ⟨x,hx⟩
  refine ⟨r p, fun y hy => ?_⟩
  let qy : D := ⟨y,hy⟩
  have he : q y = q x :=
    le_antisymm (le_of_not_gt (hnolt p qy)) (le_of_not_gt (hnolt qy p))
  have heq : r qy = r p := Fin.ext (Nat.cast_injective (R := F)
    ((hq qy).symm.trans (he.trans (hq p))))
  exact (hr qy).symm.trans (congrArg (fun j => f j y) heq)

theorem face_limits : faceLimitsStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n K H k f _ hH hfin hb hdf hcf hmono henum
  classical
  let O (s : K.faces) := openSimplex s.val
  let C (s : K.faces) := convexHull F (s.val : Set (Fin n → F))
  have hOC (s : K.faces) : O s ⊆ C s := openSimplex_subset_hull s.val
  have hcl (s : K.faces) : closure (O s) = C s := closure_open_simplex E ho s.val
  have hne (s : K.faces) : (O s).Nonempty :=
    openSimplex_nonempty (K.toSimplicialComplex.nonempty_of_mem_faces s.property)
  have hsub {s t : K.faces} (h : t.val ⊆ s.val) : C t ⊆ C s := convexHull_mono h
  obtain ⟨B,hB⟩ := hb
  have hext (s : K.faces) (i : Fin (k s)) := extend_convex_section E ho
    (convex_openSimplex s.val) (hdf s i) (hcf s i) hH hfin ⟨B,fun p hp => (hB p hp).2⟩
    (fun x hx => (henum s x hx (f s i x)).mpr ⟨i,rfl⟩)
  have hext' (s : K.faces) (i : Fin (k s)) :
      ∃ g : (Fin n → F) → F, ContinuousOn g (C s) ∧ EqOn g (f s i) (O s) ∧
        DefinableMap E (fun x : C s => fun _ : Fin 1 => g x) ∧
        closure ((fun x => (x, f s i x)) '' O s) = (fun x => (x,g x)) '' C s := by
    rw [← hcl s]
    exact hext s i
  choose g hgc hge hgd hgg using hext'
  have hgH (s : K.faces) (i : Fin (k s)) (x : Fin n → F) (hx : x ∈ C s) :
      (x,g s i x) ∈ H := by
    have hm : (x,g s i x) ∈ (fun x => (x,g s i x)) '' C s := ⟨x,hx,rfl⟩
    rw [← hgg s i] at hm
    exact closure_minimal (by
      rintro _ ⟨y,hy,rfl⟩
      exact (henum s y hy (f s i y)).mpr ⟨i,rfl⟩) hH hm
  have hrank (s t : K.faces) (h : t.val ⊆ s.val) (i : Fin (k s)) :
      ∃ j, EqOn (g s i) (f t j) (O t) :=
    ordered_section_rank ho ((hOC t).trans (hsub h)) (convex_openSimplex t.val) (hne t)
      (hdf t) (hgd s i) (hcf t) (hgc s i) (hmono t)
      (fun x hx => (henum t x hx (g s i x)).mp (hgH s i x (hsub h (hOC t hx))))
  let rank (s t : K.faces) (h : t.val ⊆ s.val) (i : Fin (k s)) : Fin (k t) :=
    (hrank s t h i).choose
  have hreq (s t : K.faces) (h : t.val ⊆ s.val) (i : Fin (k s)) :
      EqOn (g s i) (g t (rank s t h i)) (C t) := by
    apply EqOn.of_subset_closure (s := O t) _ ((hgc s i).mono (hsub h))
      (hgc t _) (hOC t) (hcl t).ge
    exact (hrank s t h i).choose_spec.trans (hge t _).symm
  have hinj (t : K.faces) (x : Fin n → F) (hx : x ∈ O t) :
      StrictMono (fun i => g t i x) := by
    intro i j hij
    change g t i x < g t j x
    rw [hge t i hx,hge t j hx]
    exact hmono t x hx hij
  have hweak (s : K.faces) (x : Fin n → F) (hx : x ∈ C s) :
      Monotone (fun i => g s i x) := by
    intro i j hij
    have hx' : x ∈ closure (O s) := (hcl s).symm ▸ hx
    letI : (𝓝[O s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
    apply le_of_tendsto_of_tendsto ((hgc s i x hx).mono (hOC s))
      ((hgc s j x hx).mono (hOC s))
    filter_upwards [self_mem_nhdsWithin (s := O s) (a := x)] with y hy
    exact (hinj s y hy).monotone hij
  refine ⟨g,rank,fun s i => ⟨hgc s i,hge s i,hgd s i,hgg s i⟩,hreq,?_,?_,?_,?_⟩
  · intro s t h i j hij
    obtain ⟨x,hx⟩ := hne t
    apply (hinj t x hx).le_iff_le.mp
    rw [← hreq s t h i (hOC t hx), ← hreq s t h j (hOC t hx)]
    exact hweak s x (hsub h (hOC t hx)) hij
  · intro s h i
    obtain ⟨x,hx⟩ := hne s
    exact (hinj s x hx).injective (hreq s s h i (hOC s hx)).symm
  · intro s t r hst htr i
    obtain ⟨x,hx⟩ := hne r
    have hx' := hOC r hx
    apply (hinj r x hx).injective
    exact (hreq t r htr (rank s t hst i) hx').symm.trans
      ((hreq s t hst i (hsub htr hx')).symm.trans (hreq s r (htr.trans hst) i hx'))
  · intro s i j hij
    have hband := closure_open_band
      (show ContinuousOn (g s i) (closure (O s)) by rw [hcl]; exact hgc s i)
      (show ContinuousOn (g s j) (closure (O s)) by rw [hcl]; exact hgc s j)
      (fun x hx => hinj s x hx hij)
    rw [hcl s] at hband
    convert hband using 2
    ext p
    constructor <;> rintro ⟨hp,hl,hr⟩
    · exact ⟨hp, (hge s i hp).symm ▸ hl, (hge s j hp).symm ▸ hr⟩
    · exact ⟨hp, (hge s i hp) ▸ hl, (hge s j hp) ▸ hr⟩

end JointGeometry.GEO13
