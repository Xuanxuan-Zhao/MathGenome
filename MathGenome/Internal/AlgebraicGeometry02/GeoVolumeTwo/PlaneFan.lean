import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PlaneFan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricWeil
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

noncomputable section
open AlgebraicGeometry CategoryTheory Order SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.PlaneFan
open Toric Plane ConeDual
variable {N : Type u} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)
  {s t : Finset I} {i j : I}

lemma eval (i j l : I) : ratio b i j (v b l) =
    (if l = j then 1 else 0) - (if l = i then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [ratio, weight, v, Module.Basis.coord_apply]

abbrev w (i : I) := toReal N (v b i)
abbrev d (i j : I) := extendCharacter N (ratio b i j)

lemma dw (i j l : I) : d b i j (w b l) =
    (if l = j then 1 else 0) - (if l = i then 1 else 0) := by
  change pairing _ (toReal N _) = _
  rw [pairing_lattice,eval]
  simp

lemma ds (i j : I) (a : I → ℝ) :
    d b i j (∑ l, a l • w b l) = a j - a i := by
  simp [map_sum,dw,mul_sub,Finset.sum_sub_distrib]

lemma missing (h : s ≠ Finset.univ) : ∃ i, i ∉ s := by
  by_contra! he
  exact h (Finset.eq_univ_of_forall he)

lemma monoCone (h : s ⊆ t) : cone b s ⊆ cone b t := by
  rintro x ⟨a,ha,hs,rfl⟩
  exact ⟨a,ha,fun i hi => hs _ (mt (@h i) hi),rfl⟩

lemma generator (h : i ∈ s) : w b i ∈ cone b s := by
  refine ⟨fun l => if l = i then 1 else 0, fun l => by by_cases e : l = i <;> simp [e],
    fun l hl => ite_eq_right (by rintro rfl; contradiction), ?_⟩
  simp [ite_smul,w]

lemma singleCone (i : I) : cone b {i} = ray (v b i) := by
  ext x
  constructor
  · rintro ⟨a,ha,hs,rfl⟩
    exact ⟨a i,ha i,Finset.sum_eq_single i
      (fun j _ hj => by rw [hs j (by simpa),zero_smul]) (by simp)⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun l => if l = i then a else 0, fun l => by by_cases e : l = i <;> simp [e,ha],
      fun l hl => ite_eq_right (by simpa using hl), ?_⟩
    simp [ite_smul]

lemma emptyCone : cone b ∅ = {0} := by
  ext x
  constructor
  · rintro ⟨a,ha,hs,rfl⟩
    simp [show ∀ i, a i = 0 from fun i => hs i (by simp)]
  · rintro (rfl : x = 0)
    exact ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩

lemma poly (s : Finset I) : RationalPolyhedral (cone b s) := by
  refine ⟨3,fun i => if i ∈ s then v b i else 0,?_⟩
  ext x
  constructor
  · rintro ⟨a,ha,hs,rfl⟩
    refine ⟨a,ha,Finset.sum_congr rfl fun i _ => ?_⟩
    by_cases h : i ∈ s <;> simp [h,hs]
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun i => if i ∈ s then a i else 0,fun i => by by_cases e : i ∈ s <;> simp [e,ha],
      fun i hi => ite_eq_right hi,Finset.sum_congr rfl fun i _ => ?_⟩
    by_cases h : i ∈ s <;> simp [h]

lemma strong (hs : s ≠ Finset.univ) : StronglyConvex (cone b s) := by
  obtain ⟨i,hi⟩ := missing hs
  rintro x ⟨a,ha,h,rfl⟩ ⟨c,hc,g,e⟩
  apply Finset.sum_eq_zero
  intro j _
  have he := congrArg (d b i j) e
  rw [map_neg,ds,ds,h i hi,g i hi] at he
  rw [show a j = 0 by linarith [ha j,hc j],zero_smul]

lemma inter (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) :
    cone b s ∩ cone b t = cone b (s ∩ t) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (monoCone b Finset.inter_subset_left)
    (monoCone b Finset.inter_subset_right))
  obtain ⟨i,hi⟩ := missing hs
  obtain ⟨j,hj⟩ := missing ht
  rintro x ⟨⟨a,ha,h,rfl⟩,c,hc,g,e⟩
  have he (l : I) := congrArg (d b i l) e
  simp only [ds,h i hi] at he
  refine ⟨a,ha,fun l hl => ?_,rfl⟩
  by_cases hl' : l ∈ s
  · have hl'' : l ∉ t := fun ht => hl (Finset.mem_inter.mpr ⟨hl',ht⟩)
    linarith [he l,g l hl'',hc i,ha l]
  exact h _ hl'

lemma faceFilter (s : Finset I) (f : RealDual N) (hf : f ∈ dualCone (cone b s)) :
    {x ∈ cone b s | pairing f x = 0} =
      cone b (s.filter fun i => f (w b i) = 0) := by
  ext x
  constructor
  · rintro ⟨⟨a,ha,h,rfl⟩,he⟩
    simp only [pairing,map_sum,map_smul,smul_eq_mul] at he
    have hh (i : I) (_ : i ∈ Finset.univ) : 0 ≤ a i * f (w b i) := by
      by_cases hi : i ∈ s
      · exact mul_nonneg (ha i) (hf _ (generator b hi))
      simp [h i hi]
    refine ⟨a,ha,fun i hi => ?_,rfl⟩
    by_cases hs : i ∈ s
    · exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hh).mp he i
        (Finset.mem_univ _))).resolve_right (fun e => hi (Finset.mem_filter.mpr ⟨hs,e⟩))
    exact h _ hs
  · intro hx
    refine ⟨monoCone b (Finset.filter_subset _ _) hx,?_⟩
    obtain ⟨a,ha,h,rfl⟩ := hx
    rw [pairing,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s.filter (fun i => f (w b i) = 0)
    · rw [map_smul,show f (toReal N (v b i)) = 0 from (Finset.mem_filter.mp hi).2,smul_zero]
    rw [h _ hi,zero_smul,map_zero]

lemma faceSubsets (hs : s ≠ Finset.univ) (h : t ⊆ s) : FaceOf (cone b t) (cone b s) := by
  obtain ⟨i,hi⟩ := missing hs
  let f := ∑ j ∈ s \ t, d b i j
  have hf : f ∈ dualCone (cone b s) := by
    rintro x ⟨a,ha,g,rfl⟩
    unfold pairing f
    rw [LinearMap.sum_apply]
    apply Finset.sum_nonneg
    intro j _
    rw [ds,g _ hi,sub_zero]
    exact ha j
  refine ⟨f,hf,?_⟩
  rw [faceFilter b s f hf]
  congr 1
  ext l
  by_cases hl : l ∈ s
  · have ne : l ≠ i := by rintro rfl; contradiction
    by_cases ht : l ∈ t <;> simp [f,LinearMap.sum_apply,dw,hl,ne,ht]
  simp [hl,mt (@h l) hl]

include b in
lemma lattice : IsLattice N := ⟨Module.Finite.of_basis b,Module.Free.of_basis b⟩

lemma fanOf (P : Finset I → Prop) (h0 : P ∅)
    (hp : ∀ s, P s → s ≠ Finset.univ)
    (hd : ∀ s, P s → ∀ t, t ⊆ s → P t) :
    IsFan {σ | ∃ s, P s ∧ σ = cone b s} := by
  refine ⟨lattice b,⟨(Set.finite_range (cone b)).subset ?_,?_,?_,?_⟩,
    ∅,h0,(emptyCone b).symm⟩
  · rintro _ ⟨s,_,rfl⟩
    exact ⟨s,rfl⟩
  · rintro _ ⟨s,h,rfl⟩
    exact ⟨poly b s,strong b (hp _ h)⟩
  · rintro _ ⟨s,h,rfl⟩ _ ⟨f,hf,rfl⟩
    exact ⟨_,hd _ h _ (Finset.filter_subset _ _),faceFilter b s f hf⟩
  · rintro _ ⟨s,h,rfl⟩ _ ⟨t,g,rfl⟩
    rw [inter b (hp _ h) (hp _ g)]
    exact ⟨faceSubsets b (hp _ h) Finset.inter_subset_left,
      faceSubsets b (hp _ g) Finset.inter_subset_right⟩

lemma small_ne (h : s.card ≤ 1) : s ≠ Finset.univ := by
  rintro rfl
  simp [I] at h

lemma primitive (i : I) : Primitive (v b i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  have he : ratio b j i (v b i) = 1 := by simp [eval,Ne.symm hj]
  constructor
  · intro h
    simp [h] at he
  intro n z e
  rw [e,map_nsmul,nsmul_eq_mul] at he
  have h : (n : ℤ) ∣ 1 := ⟨_,he.symm⟩
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)

lemma complete : support (full b) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let a := (b.baseChange ℝ).repr x
  let c : I → ℝ := ![0,a 0,a 1]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  refine ⟨_,big_mem b i,fun j => c j - c i,fun j => sub_nonneg.mpr (hi j (Finset.mem_univ _)),
    fun j hj => by simp at hj; simp [hj],?_⟩
  have e := (b.baseChange ℝ).sum_repr x
  rw [Fin.sum_univ_two,Module.Basis.baseChange_apply,Module.Basis.baseChange_apply] at e
  change a 0 • w b 1 + a 1 • w b 2 = x at e
  have he : w b 0 = -(w b 1 + w b 2) := by simp [w,v]
  rw [Fin.sum_univ_three]
  change x = (0 - c i) • w b 0 + (a 0 - c i) • w b 1 + (a 1 - c i) • w b 2
  rw [he]
  exact e.symm.trans (by module)

theorem fans : Plane.fans.{u} := by
  intro N _ b
  refine ⟨fanOf b (· ≠ Finset.univ) (by decide) (fun _ h => h) ?_, complete b,
    fanOf b (fun s => s.card ≤ 1) (by decide) (fun _ => small_ne)
      (fun _ h _ ht => (Finset.card_le_card ht).trans h), ?_, singleCone b,primitive b⟩
  · rintro s hs _ ht rfl
    exact hs (Finset.eq_univ_of_forall fun i => ht (Finset.mem_univ _))
  · rintro _ ⟨s,h,rfl⟩
    exact ⟨_,small_ne h,rfl⟩

lemma erase_ne (i : I) : Finset.univ.erase i ≠ Finset.univ :=
  fun e => Finset.notMem_erase i _ (e.symm ▸ Finset.mem_univ i)

lemma nonneg (i j : I) (x) (hx : x ∈ big b i) : 0 ≤ d b i j x := by
  obtain ⟨a,ha,h,rfl⟩ := hx
  rw [ds,h i (by simp),sub_zero]
  exact ha j

lemma cut (i j : I) (x) (hx : x ∈ big b i) :
    d b i j x = 0 ↔ x ∈ big b i ∩ big b j := by
  constructor
  · intro he
    refine ⟨hx,?_⟩
    obtain ⟨a,ha,h,rfl⟩ := hx
    rw [ds,h i (by simp),sub_zero] at he
    exact ⟨a,ha,fun l hl => by simp at hl; rw [hl,he],rfl⟩
  · intro h
    have h' := nonneg b j i x h.2
    have eq : d b j i = -d b i j := by simp [d,ratio]
    rw [eq,LinearMap.neg_apply] at h'
    exact le_antisymm (neg_nonneg.mp h') (nonneg b i j x hx)

lemma outside (i : I) : w b i ∉ big b i := by
  intro h
  obtain ⟨j,hj⟩ := exists_ne i
  have he := nonneg b i j _ h
  simp [dw,Ne.symm hj] at he
  exact not_le.mpr zero_lt_one he

lemma subset_big : cone b s ⊆ big b i ↔ i ∉ s := by
  refine ⟨fun h hi => outside b i (h (generator b hi)),fun h => monoCone b ?_⟩
  intro l hl
  exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,Finset.mem_univ _⟩

def z (i j : I) : chartMonoid (big b i) := ⟨ratio b i j,nonneg b i j⟩

abbrev Others (i : I) := {j : I // j ≠ i}

lemma char_nonneg (i : I) (m : chartMonoid (big b i)) (l : Others i) :
    0 ≤ m.val (v b l) := by
  have h : 0 ≤ pairing (extendCharacter N m.val) (w b l) :=
    m.property _ (generator b (Finset.mem_erase.mpr ⟨l.property,Finset.mem_univ _⟩))
  rw [w,pairing_lattice] at h
  exact_mod_cast h

def coords (i : I) : chartMonoid (big b i) →+ (Others i → ℕ) where
  toFun m l := (m.val (v b l)).toNat
  map_zero' := by ext; rfl
  map_add' m n := by
    ext l
    exact Int.toNat_add (char_nonneg b i m l) (char_nonneg b i n l)

lemma coords_z (i j : I) (l : Others i) :
    coords b i (z b i j) l = if l.val = j then 1 else 0 := by
  change (ratio b i j (v b l)).toNat = _
  simp only [eval,ite_eq_right l.property,sub_zero]
  split <;> rfl

lemma bijective (i : I) : Function.Bijective (coords b i) := by
  constructor
  · intro m n e
    have h (l : I) (hl : l ≠ i) : m.val (v b l) = n.val (v b l) := by
      have eq := congrFun e ⟨l,hl⟩
      exact (Int.toNat_of_nonneg (char_nonneg b i m ⟨l,hl⟩)).symm.trans
        ((congrArg Nat.cast eq).trans (Int.toNat_of_nonneg (char_nonneg b i n ⟨l,hl⟩)))
    have all (l : I) : m.val (v b l) = n.val (v b l) := by
      by_cases hl : l ≠ i
      · exact h _ hl
      have eq (p : Character N) : ∑ j, p (v b j) = 0 := by
        rw [← map_sum,Fin.sum_univ_three]
        simp [v,add_assoc]
      have ee := (eq m.val).trans (eq n.val).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
          ← Finset.add_sum_erase _ (fun j => n.val (v b j)) (Finset.mem_univ l)] at ee
      refine add_right_cancel (ee.trans ?_)
      congr 1
      exact Finset.sum_congr rfl fun j hj => (h j (by
        rw [← not_ne_iff.mp hl]; exact (Finset.mem_erase.mp hj).1)).symm
    apply Subtype.ext
    apply b.ext
    intro l
    fin_cases l
    · exact all 1
    · exact all 2
  · intro a
    refine ⟨∑ j : Others i, a j • z b i j.val,?_⟩
    ext l
    simp [map_sum,map_nsmul,Finset.sum_apply,coords_z,← Subtype.ext_iff]

variable {b} {k : Type u} [Field k] (A : Model k (full b))

lemma chartInc {σ τ : Set (RealSpace N)} (hs : σ ∈ full b) (ht : τ ∈ full b)
    (e : σ ⊆ τ) : Set.range (A.j _ hs) ⊆ Set.range (A.j _ ht) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨faceMap k e p,by rw [← Scheme.Hom.comp_apply,A.restrict _ ht _ hs]⟩

lemma cover (x : A.X.left) : ∃ i, x ∈ U A i := by
  obtain ⟨_,⟨s,h,rfl⟩,hx⟩ := A.covers x
  obtain ⟨i,hi⟩ := missing h
  exact ⟨i,chartInc A _ (big_mem b i) ((subset_big b).mpr hi) hx⟩

attribute [local instance] Atlas.immersion Model.integral Model.locNoeth
open AddMonoidAlgebra

lemma overlap (i j : I) (p : PrimeSpectrum (chartRing k (big b i))) :
    A.j _ (big_mem b i) p ∈ U A j ↔ single (z b i j) (1:k) ∉ p.asIdeal := by
  let h : big b i ∩ big b j ⊆ big b i := Set.inter_subset_left
  have ht := ToricCharts.common A.fan (big_mem b i) (big_mem b j)
  have hr := (ToricCharts.exposed k (poly b _) h (z b i j) (cut b i j)).2
  change _ ↔ p ∈ (PrimeSpectrum.basicOpen (single (z b i j) (1:k)) :
    Set (PrimeSpectrum (chartRing k (big b i))))
  erw [← hr]
  have e := A.restrict _ (big_mem b i) _ ht h
  constructor
  · intro hx
    have hm : A.j _ (big_mem b i) p ∈ Set.range (A.j _ ht) := by
      rw [← A.overlap _ (big_mem b i) _ (big_mem b j)]
      exact ⟨⟨p,rfl⟩,hx⟩
    obtain ⟨q,hq⟩ := hm
    exact ⟨q,(A.j _ (big_mem b i)).isOpenEmbedding.injective
      (by erw [← Scheme.Hom.comp_apply,e,hq])⟩
  · rintro ⟨q,rfl⟩
    erw [← Scheme.Hom.comp_apply,e]
    exact chartInc A ht (big_mem b j) Set.inter_subset_right ⟨q,rfl⟩

lemma standard : StandardPlane A := by
  refine ⟨cover A,z b,fun _ _ => rfl,fun i =>
    ⟨AddEquiv.ofBijective _ (bijective b i),coords_z b i⟩,overlap A,?_,?_⟩
  · intro i j l
    simp only [restrictRing,mapDomainAlgHom_apply,mapDomain_single,single_mul_single,mul_one]
    congr 1
    apply Subtype.ext
    change ratio b j l + ratio b i j = ratio b i l
    unfold ratio
    abel
  · intro j
    simp only [inclusion,mapDomainAlgHom_apply,mapDomain_single]
    change single (weight b j - 0) (1:k) = single (weight b j) 1
    rw [sub_zero]

lemma incidence (x : A.X.left) :
    ∃ s : Finset I, ∃ h : cone b s ∈ full b,
      x ∈ Set.range (A.j _ h) ∧ (∀ i, x ∈ U A i ↔ i ∉ s) ∧
      ∀ τ (ht : τ ∈ full b), x ∈ Set.range (A.j _ ht) → cone b s ⊆ τ := by
  obtain ⟨_,⟨s,h,rfl⟩,hx,hm⟩ := ToricOrbits.minimalChart A x
  exact ⟨s,⟨s,h,rfl⟩,hx,fun i => ⟨fun hi => (subset_big b).mp (hm _ (big_mem b i) hi),
    fun hi => chartInc A _ (big_mem b i) ((subset_big b).mpr hi) hx⟩,hm⟩

lemma torus_iff (x : A.X.left) : x ∈ Set.range A.embedding.left ↔ ∀ i, x ∈ U A i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [← A.onChart _ (big_mem b i)]
    exact ⟨_,rfl⟩
  · intro h
    obtain ⟨s,hs,hx,he,_⟩ := incidence A x
    have eq : cone b s = {0} := by
      rw [Finset.eq_empty_of_forall_notMem (fun i => (he i).mp (h i)),emptyCone]
    have hz : x ∈ Set.range (A.j _ A.fan.2.2) := chartInc A hs _ eq.le hx
    obtain ⟨y,rfl⟩ := hz
    let g := ToricCharts.torusIn k ({0} : Set (RealSpace N))
    let : IsIso g := ToricCharts.zero_iso k N
    have e : g ≫ A.j _ A.fan.2.2 = A.embedding.left := A.onChart _ _
    rw [← e]
    exact ⟨inv g y, by
      change (inv g ≫ g ≫ A.j _ A.fan.2.2) y = _
      rw [IsIso.inv_hom_id_assoc]⟩

lemma opens : Opens A := by
  refine ⟨torus_iff A,?_⟩
  intro B
  have sub := (fans b).2.2.2.1
  obtain ⟨f,hf,ho⟩ := ToricCharts.subfan B A sub
  have eq {σ} (hs : σ ∈ small b) := ToricCharts.subfan_restriction B.toAtlas A.toAtlas sub f
    (ToricCharts.induced_chartwise _ _ B A f hf) hs
  refine ⟨f,hf,ho,fun x => ?_⟩
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨_,⟨s,h,rfl⟩,p,rfl⟩ := B.covers y
    obtain ⟨i,j,hij,hi,hj⟩ := (show ∀ s : Finset I, s.card ≤ 1 →
      ∃ i j, i ≠ j ∧ i ∉ s ∧ j ∉ s by decide) s h
    have hm : f (B.j _ ⟨s,h,rfl⟩ p) ∈ Set.range (A.j _ (sub ⟨s,h,rfl⟩)) :=
      ⟨p,by erw [← Scheme.Hom.comp_apply,eq]⟩
    exact ⟨i,j,hij,chartInc A _ _ ((subset_big b).mpr hi) hm,
      chartInc A _ _ ((subset_big b).mpr hj) hm⟩
  · rintro ⟨i,j,hij,hi,hj⟩
    obtain ⟨s,hs,hx,he,_⟩ := incidence A x
    have h : s.card ≤ 1 := (show ∀ s : Finset I, ∀ i j : I, i ≠ j → i ∉ s → j ∉ s →
      s.card ≤ 1 by decide) s i j hij ((he i).mp hi) ((he j).mp hj)
    obtain ⟨p,rfl⟩ := hx
    exact ⟨B.j _ ⟨s,h,rfl⟩ p,by erw [← Scheme.Hom.comp_apply,eq]⟩

variable (b)

def indexed (i : I) : FanRay (full b) :=
  ⟨v b i,primitive b i,{i},small_ne (by simp),(singleCone b i).symm⟩

lemma indexed_bijective : Function.Bijective (indexed b) := by
  constructor
  · intro i j he
    by_contra hn
    have e : w b i = w b j := congrArg (toReal N) (congrArg Subtype.val he)
    exact outside b i (e.symm ▸ (show w b j ∈ big b i from
      generator b (Finset.mem_erase.mpr ⟨Ne.symm hn,Finset.mem_univ _⟩)))
  · intro r
    obtain ⟨s,hs,e⟩ := r.property.2
    obtain ⟨i,hi⟩ : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,emptyCone] at e
      obtain ⟨m,hm⟩ := ToricWeil.dual_parameter (lattice b) r.property.1
      have h0 : toReal N r.val ∈ ray r.val := ⟨1,zero_le_one,(one_smul ℝ _).symm⟩
      rw [e,Set.mem_singleton_iff] at h0
      have hh := pairing_lattice m r.val
      rw [h0,hm,pairing,map_zero,Int.cast_one] at hh
      exact zero_ne_one hh
    have h : w b i ∈ ray r.val := e.symm ▸ generator b hi
    obtain ⟨a,ha,he⟩ := h
    have hp : 0 < a := ha.lt_of_ne (by
      rintro rfl
      rw [zero_smul] at he
      exact outside b i (he.symm ▸ (show (0 : RealSpace N) ∈ big b i from
        ⟨0,fun _ => le_rfl,fun _ _ => rfl,by simp⟩)))
    refine ⟨i,Subtype.ext (ToricWeil.primitive_ray_injective (lattice b)
      (primitive b i) r.property.1 ?_)⟩
    change toReal N (indexed b i).val = _ at he
    ext x
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨c*a,mul_nonneg hc ha,by erw [he,mul_smul]⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨c/a,div_nonneg hc ha,by erw [he,← mul_smul,div_mul_cancel₀ _ hp.ne']⟩

def rays := Equiv.ofBijective (indexed b) (indexed_bijective b)

def unitVec (i : I) : FanRay (full b) → ℤ :=
  fun r => if (rays b).symm r = i then 1 else 0

lemma relation (i : I) : unitVec b i - unitVec b 0 = rayPairing (full b) (ratio b 0 i) := by
  ext r
  obtain ⟨j,rfl⟩ := (rays b).surjective r
  simp only [Pi.sub_apply,unitVec,Equiv.symm_apply_apply]
  exact (eval b 0 i j).symm

variable {b}

lemma hyperplanes : Hyperplanes A := by
  obtain ⟨p,hp,ho,D,hD,hP⟩ := ToricWeil.classes A
  refine ⟨rays b,p,D,fun _ => rfl,hp,ho,hD,hP,fun i => ?_⟩
  have center (j : I) : (p (rays b j)).val ∈ U A i ↔ i ≠ j := by
    refine (hp _ _ (big_mem b i)).trans ?_
    change ray (v b j) ⊆ big b i ↔ _
    rw [← singleCone,subset_big,Finset.mem_singleton]
  have h (x : A.X.left) :
      (weilCoefficient (D (unitVec b i)) x = 1 ↔ coheight x = 1 ∧ x ∉ U A i) ∧
      (weilCoefficient (D (unitVec b i)) x = 0 ∨ weilCoefficient (D (unitVec b i)) x = 1) := by
    by_cases hx : x ∈ Set.range (fun r => (p r).val)
    · obtain ⟨r,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := (rays b).surjective r
      rw [(hD _).1,center,(p (rays b j)).property.1]
      by_cases e : i = j
      · simp [unitVec,e]
      simp [unitVec,e,Ne.symm e]
    · rw [(hD _).2 x hx]
      refine ⟨⟨fun he => (zero_ne_one he).elim,fun ⟨hc,hu⟩ => ?_⟩,Or.inl rfl⟩
      have ht : x ∉ Set.range A.embedding.left := fun e => hu ((torus_iff A x).mp e i)
      obtain ⟨r,hr⟩ := p.surjective ⟨x,hc,ht⟩
      exact (hx ⟨r,congrArg Subtype.val hr⟩).elim
  refine ⟨fun x => (h x).1,fun x => (h x).2,?_⟩
  let q := (QuotientAddGroup.mk' (PrincipalWeil A.X.left)).comp D
  have he : unitVec b i - unitVec b 0 ∈ q.ker := by
    rw [show q.ker = _ from hP.2.2.2]
    exact ⟨_,(relation b i).symm⟩
  change q (unitVec b i) = q (unitVec b 0)
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)

theorem geometry : Plane.geometry.{u} := by
  intro N k _ _ b A
  exact ⟨standard A,hyperplanes A,opens A⟩

open CartesianMonoidalCategory ModObj
open scoped CategoryTheory.Obj

lemma orbitUnique (b : Module.Basis (Fin 2) ℤ N) (i : I) (Z : SchemeOverRing k)
    (y z : Z ⟶ torus k (OrbitLattice (big b i))) : y = z := by
  have hz (m : Character (OrbitLattice (big b i))) : m = 0 := by
    let q := (spanLattice (big b i)).mkQ
    have h : annihilates (big b i) (m.comp q) :=
      ((ToricOrbits.characters (lattice b) (poly b _)).1 _).mpr
        ⟨m,rfl,fun n hn => ToricOrbits.compInjective _ hn⟩
    let a : chartMonoid (big b i) := ⟨m.comp q,fun x hx => le_of_eq (h x hx).symm⟩
    have he : coords b i a = coords b i 0 := by
      rw [map_zero]
      ext l
      have e := h (w b l) (generator b (Finset.mem_erase.mpr ⟨l.property,Finset.mem_univ _⟩))
      change pairing (extendCharacter N (m.comp q)) (toReal N (v b l)) = 0 at e
      rw [pairing_lattice,Int.cast_eq_zero] at e
      change ((m.comp q) (v b l)).toNat = 0
      simp [e]
    exact ToricOrbits.compInjective _ (congrArg Subtype.val ((bijective b i).1 he))
  apply ToricCharts.evalPoint_inj (M := Character (OrbitLattice (big b i)))
  apply MonoidHom.ext
  intro a
  have e : a = 1 := hz a.toAdd
  rw [e,map_one,map_one]

lemma coordOrbit (o) (ho : OrbitFamily A o) (i : I) (x : A.X.left) :
    x ∈ Set.range (o _ (big_mem b i)).left ↔ ∀ j, x ∈ U A j ↔ j = i := by
  constructor
  · intro hx j
    rw [U,(ho.2 _ (big_mem b i)).2.1 _ (big_mem b j) x hx]
    exact (subset_big b).trans (by simp)
  · intro hx
    obtain ⟨⟨_,⟨s,hs,rfl⟩⟩,hy,_⟩ := ho.1 x
    have e : s = Finset.univ.erase i := by
      ext j
      have h : j ∉ s ↔ j = i :=
        (subset_big b).symm.trans
          (((ho.2 _ ⟨s,hs,rfl⟩).2.1 _ (big_mem b j) x hy).symm.trans (hx j))
      simp [← h]
    subst s
    exact hy

theorem fixed : Plane.fixed.{u} := by
  intro N k _ _ b A i
  let := A.group
  let := A.action
  obtain ⟨o,ho⟩ := ToricOrbits.strata A
  obtain ⟨d,_,hd⟩ := (ho.2 _ (big_mem b i)).2.2.2
  let T := torus k (OrbitLattice (big b i))
  let j := o _ (big_mem b i)
  refine ⟨d ≫ j,fun x => Iff.trans ?_ (coordOrbit A o ho i x),?_⟩
  · constructor
    · rintro ⟨y,rfl⟩
      exact ⟨d.left y,rfl⟩
    · rintro ⟨y,rfl⟩
      let u : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk T.hom (by simp)
      have e : u ≫ d = 𝟙 T := orbitUnique b i T _ _
      refine ⟨u.left y,?_⟩
      change ((u ≫ d ≫ j).left) y = j.left y
      rw [← Category.assoc,e,Category.id_comp]
  · intro Z g
    let u : Z ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk Z.hom (by simp)
    obtain ⟨y,hy⟩ := (hd Z (lift g (u ≫ d ≫ j) ≫ leftMap _ A.X)).mpr ⟨g,rfl⟩
    rw [orbitUnique b i Z y (u ≫ d),Category.assoc] at hy
    exact hy.symm

end GeoVolumeTwo.PlaneFan
