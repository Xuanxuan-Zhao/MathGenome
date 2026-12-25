import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_HomogeneousIdentities
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_04_Specialize
import Mathlib.Algebra.Order.Monoid.Prod
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Homogenize

open MvPolynomial
open JointGeometry.Groebner
open JointGeometry.Specs.Homogenize (IsGradedExtension)

open private restrictExponent restrictExponent_apply degree_restrict_add_last
  append_restrict_last from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_HomogeneousIdentities

universe u v w

noncomputable section

private theorem restrictExponent_mono {n : ℕ} :
    Monotone (restrictExponent (n := n)) := by
  intro a b hab i
  exact hab i.castSucc

/-- Every monomial order extends to a degree-first order in one more variable. -/
theorem existsGradedExtension {n : ℕ} (m : MonomialOrder.{0, v} (Fin n)) :
    ∃ M : MonomialOrder.{0, v} (Fin (n + 1)), IsGradedExtension m M := by
  let key : (Fin (n + 1) →₀ ℕ) →+ Lex (ℕ × m.syn) :=
    { toFun := fun a => toLex (a.degree, m.toSyn (restrictExponent a))
      map_zero' := by simp [restrictExponent, Finsupp.comapDomain_zero]
      map_add' := fun a b => by
        have hp : restrictExponent (a + b) = restrictExponent a + restrictExponent b := by
          ext i
          simp
        simp only [map_add, hp, ← toLex_add]
        rfl }
  have hkey : Function.Injective key := by
    intro a b hab
    have he : (a.degree, m.toSyn (restrictExponent a)) =
        (b.degree, m.toSyn (restrictExponent b)) := toLex.injective hab
    have hd := congrArg Prod.fst he
    have hp := m.toSyn.injective (congrArg Prod.snd he)
    have ha := degree_restrict_add_last a
    have hb := degree_restrict_add_last b
    have hl : a (Fin.last n) = b (Fin.last n) := by
      rw [hp] at ha
      exact Nat.add_left_cancel (ha.trans (hd.trans hb.symm))
    rw [← append_restrict_last a, ← append_restrict_last b, hp, hl]
  let e : (Fin (n + 1) →₀ ℕ) ≃+ (AddMonoidHom.mrange key) :=
    AddEquiv.ofBijective key.mrangeRestrict
      ⟨fun a b h => hkey (congrArg Subtype.val h), key.mrangeRestrict_surjective⟩
  have : IsOrderedAddMonoid (AddMonoidHom.mrange key) :=
    { add_le_add_left := fun a b h c =>
        add_le_add_left (show a.val ≤ b.val from h) c.val }
  let M : MonomialOrder.{0, v} (Fin (n + 1)) :=
    { syn := AddMonoidHom.mrange key
      toSyn := e
      toSyn_monotone := fun a b hab => by
        change key a ≤ key b
        apply Prod.Lex.toLex_le_toLex.mpr
        rcases lt_or_eq_of_le (Finsupp.degree_mono hab) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, m.toSyn_monotone (restrictExponent_mono hab)⟩ }
  refine ⟨M, fun a b => ?_⟩
  change key a ≤ key b ↔ _
  exact Prod.Lex.toLex_le_toLex

variable {k : Type u} [Field k] {n : ℕ}
variable {ι : Type w} [Fintype ι]

local notation "P" => MvPolynomial (Fin n) k
local notation "Q" => MvPolynomial (Fin (n + 1)) k
local notation "J(" F ")" => Ideal.span (Set.range (fun i => homogenize (F i)))

/-- Homogenize the whole ideal expression to a degree at least the sum
of the degrees of multiplier and generator for each summand. -/
theorem existsHomogenizeToMem (F : ι → P) (f : P) (hf : f ∈ Ideal.span (Set.range F)) :
    ∃ (D : ℕ) (hfD : f.totalDegree ≤ D), homogenizeTo D f hfD ∈ J(F) := by
  classical
  obtain ⟨W, hW⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  let D := max f.totalDegree (Finset.univ.sup fun i => (W i).totalDegree + (F i).totalDegree)
  have hfD : f.totalDegree ≤ D := le_max_left _ _
  have hD (i : ι) : (W i).totalDegree + (F i).totalDegree ≤ D :=
    (Finset.le_sup (f := fun j => (W j).totalDegree + (F j).totalDegree)
      (Finset.mem_univ i)).trans (le_max_right _ _)
  have hWi (i : ι) : (W i).totalDegree ≤ D - (F i).totalDegree :=
    Nat.le_sub_of_add_le (hD i)
  let H : ι → Q := fun i => homogenizeTo (D - (F i).totalDegree) (W i) (hWi i)
  have hhom : (∑ i, H i * homogenize (F i)).IsHomogeneous D := by
    apply IsHomogeneous.sum
    intro i _
    have hi := (homogenizeTo_isHomogeneous (W i) (hWi i)).mul
      (homogenizeTo_isHomogeneous (F i) le_rfl)
    have hFi : (F i).totalDegree ≤ D :=
      (Nat.le_add_left _ _).trans (hD i)
    rw [Nat.sub_add_cancel hFi] at hi
    exact hi
  have heq : homogenizeTo D f hfD = ∑ i, H i * homogenize (F i) := by
    apply eq_of_dehomogenize_eq (homogenizeTo_isHomogeneous f hfD) hhom
    simp only [map_sum, map_mul, H, homogenize, dehomogenize_homogenizeTo]
    exact hW.symm
  refine ⟨D, hfD, ?_⟩
  rw [heq]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable {m : MonomialOrder.{0, v} (Fin n)} {M : MonomialOrder.{0, v} (Fin (n + 1))}

private theorem degree_of_mem_homogeneous_support {p : Q} {D : ℕ}
    (hp : p.IsHomogeneous D) {a : Fin (n + 1) →₀ ℕ} (ha : a ∈ p.support) :
    a.degree = D := by
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hp (mem_support_iff.mp ha)

private theorem projected_degree (hM : IsGradedExtension m M) {p : Q} {D : ℕ}
    (hp : p.IsHomogeneous D) (hp₀ : p ≠ 0) :
    m.degree (dehomogenize p) = restrictExponent (M.degree p) := by
  classical
  have hs : (dehomogenize p).support = p.support.image restrictExponent :=
    (support_dehomogenize hp).2
  have hl := M.degree_mem_support hp₀
  apply m.toSyn.injective
  apply le_antisymm
  · apply m.degree_le_iff.mpr
    rw [hs]
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have h := (hM a (M.degree p)).mp (M.le_degree ha)
    change a.degree < (M.degree p).degree ∨
      (a.degree = (M.degree p).degree ∧
        m.toSyn (restrictExponent a) ≤ m.toSyn (restrictExponent (M.degree p))) at h
    simpa only [degree_of_mem_homogeneous_support hp ha,
      degree_of_mem_homogeneous_support hp hl, lt_irrefl, false_or, true_and] using h
  · exact m.le_degree (hs ▸ Finset.mem_image_of_mem restrictExponent hl)

private theorem dehomogenize_ne_zero {p : Q} {D : ℕ} (hp : p.IsHomogeneous D) (h : p ≠ 0) :
    dehomogenize p ≠ 0 := by
  intro hz
  apply h
  apply eq_of_dehomogenize_eq hp (isHomogeneous_zero _ _ D)
  simpa only [map_zero] using hz

private theorem groebnerBasis_iff_head_divides {q : ℕ} (o : MonomialOrder.{0, v} (Fin q))
    (I : Ideal (MvPolynomial (Fin q) k)) (G : List (MvPolynomial (Fin q) k))
    (hG : ∀ g ∈ G, g ≠ 0 ∧ g ∈ I) :
    isGroebnerBasis o I G ↔
      ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, o.degree g ≤ o.degree f := by
  have hhead (f : MvPolynomial (Fin q) k) :
      leadingMonomial o f ∈ leadingMonomialIdeal o G ↔
        ∃ g ∈ G, o.degree g ≤ o.degree f := by
    change monomial (o.degree f) (1 : k) ∈ leadingMonomialIdeal o G ↔ _
    rw [monomial_mem_leadingMonomialIdeal_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨G.get i, G.get_mem i, hi⟩
    · rintro ⟨g, hg, hgf⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
      exact ⟨i, hgf⟩
  constructor
  · intro h f hf hf₀
    apply (hhead f).mp
    have he : leadingMonomialIdeal o G = initialIdeal o I := h.2
    rw [he]
    exact Ideal.subset_span ⟨f, hf, hf₀, rfl⟩
  · intro h
    refine ⟨hG, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
    · rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨G.get i, (hG _ (G.get_mem i)).2, (hG _ (G.get_mem i)).1, rfl⟩
    · rintro _ ⟨f, hf, hf₀, rfl⟩
      exact (hhead f).mpr (h f hf hf₀)

private theorem degree_top_component (hM : IsGradedExtension m M) {p : Q} (hp : p ≠ 0) :
    M.degree (homogeneousComponent p.totalDegree p) = M.degree p ∧
      homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have hs : (homogeneousComponent p.totalDegree p).support ⊆ p.support := by
    rw [support_homogeneousComponent]
    exact Finset.filter_subset _ _
  have hl := M.degree_mem_support hp
  have hdeg : (M.degree p).degree = p.totalDegree := by
    apply le_antisymm (le_totalDegree hl)
    apply Finset.sup_le
    intro a ha
    exact ((hM a (M.degree p)).mp (M.le_degree ha)).elim le_of_lt
      (fun h => le_of_eq h.1)
  have hmem : M.degree p ∈ (homogeneousComponent p.totalDegree p).support := by
    rw [support_homogeneousComponent, Finset.mem_filter]
    exact ⟨hl, hdeg⟩
  exact ⟨M.toSyn.injective (le_antisymm (M.degree_le_degree_of_support_subset hs)
    (M.le_degree hmem)), fun he => by simp [he] at hmem⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Taking the top homogeneous parts gives a homogeneous Gröbner basis of
the ideal of the individually homogenized generators. -/
theorem groebnerBasisTopComponents (hM : IsGradedExtension m M)
    (F : ι → P) (G : List Q) :
    let J := J(F)
    let top := fun g : Q => homogeneousComponent g.totalDegree g
    isGroebnerBasis M J G →
      isGroebnerBasis M J (G.map top) ∧
      ∀ g ∈ G, (top g).IsHomogeneous g.totalDegree ∧ (top g).totalDegree ≤ g.totalDegree := by
  dsimp only
  intro hG
  have hJ : (J(F)).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨(F i).totalDegree, homogenizeTo_isHomogeneous (F i) le_rfl⟩
  have htop (g : Q) (hg : g ∈ G) :=
    degree_top_component hM (hG.1 g hg).1
  have hmem : ∀ p ∈ G.map (fun g => homogeneousComponent g.totalDegree g),
      p ≠ 0 ∧ p ∈ J(F) := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    exact ⟨(htop g hg).2, homogeneousComponent_mem_of_mem hJ (hG.1 g hg).2 _⟩
  refine ⟨(groebnerBasis_iff_head_divides M _ _ hmem).mpr ?_, ?_⟩
  · intro f hf hf₀
    obtain ⟨g, hg, hdiv⟩ := (groebnerBasis_iff_head_divides M _ _ hG.1).mp hG f hf hf₀
    exact ⟨_, List.mem_map_of_mem hg, (htop g hg).1.le.trans hdiv⟩
  · intro g _
    have hh := homogeneousComponent_isHomogeneous g.totalDegree g
    exact ⟨hh, hh.totalDegree_le⟩

/-- Homogeneous Gröbner bases specialize to Gröbner bases, and the
specialized polynomials have total degrees no greater than before. -/
theorem groebnerBasisDehomogenize (hM : IsGradedExtension m M)
    (F : ι → P) (G : List Q) (hG : isGroebnerBasis M J(F) G)
    (hhom : ∀ g ∈ G, ∃ D, g.IsHomogeneous D) :
    isGroebnerBasis m (Ideal.span (Set.range F)) (G.map dehomogenize) ∧
      ∀ g ∈ G, (dehomogenize g).totalDegree ≤ g.totalDegree := by
  have hmap : J(F) ≤ Ideal.comap dehomogenize.toRingHom (Ideal.span (Set.range F)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change dehomogenize (homogenize (F i)) ∈ Ideal.span (Set.range F)
    rw [homogenize, dehomogenize_homogenizeTo]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hmem : ∀ p ∈ G.map dehomogenize, p ≠ 0 ∧ p ∈ Ideal.span (Set.range F) := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    obtain ⟨D, hD⟩ := hhom g hg
    exact ⟨dehomogenize_ne_zero hD (hG.1 g hg).1, hmap (hG.1 g hg).2⟩
  refine ⟨(groebnerBasis_iff_head_divides m _ _ hmem).mpr ?_,
    fun g _ => totalDegree_dehomogenize_le g⟩
  intro f hf hf₀
  obtain ⟨D, hD, hF⟩ := existsHomogenizeToMem F f hf
  let p := homogenizeTo D f hD
  have he : dehomogenize p = f := dehomogenize_homogenizeTo f hD
  have hp₀ : p ≠ 0 := by
    intro hz
    exact hf₀ (by rw [← he, hz, map_zero])
  obtain ⟨g, hg, hdiv⟩ := (groebnerBasis_iff_head_divides M _ _ hG.1).mp hG p hF hp₀
  obtain ⟨E, hE⟩ := hhom g hg
  refine ⟨dehomogenize g, List.mem_map_of_mem hg, ?_⟩
  rw [← he, projected_degree hM hE (hG.1 g hg).1,
    projected_degree hM (homogenizeTo_isHomogeneous f hD) hp₀]
  exact restrictExponent_mono hdiv

end

end JointGeometry.Homogenize
