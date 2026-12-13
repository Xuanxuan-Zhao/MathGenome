import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteSupportOpens
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
universe u
namespace GeoVolumeTwo.FiniteSupportOpens

section Avoidance
variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G]

private lemma relevantForm (x : ProjectiveSpectrum G) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : A, f ∈ G m ∧ f ∉ x.asHomogeneousIdeal := by
  by_contra! h
  apply x.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le G).mpr
  intro i hi a ha
  exact h i hi a ha

private lemma separate (x : ProjectiveSpectrum G) (s : Finset (ProjectiveSpectrum G))
    (h : ∀ y ∈ s, ∃ m : ℕ, 0 < m ∧ ∃ f : A, f ∈ G m ∧
      f ∉ x.asHomogeneousIdeal ∧ f ∈ y.asHomogeneousIdeal) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : A, f ∈ G m ∧ f ∉ x.asHomogeneousIdeal ∧
      ∀ y ∈ s, f ∈ y.asHomogeneousIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm, f, hf, hx⟩ := relevantForm G x
    exact ⟨m, hm, f, hf, hx, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨m, hm, f, hf, hx, hy⟩ := h y (by simp)
    obtain ⟨n, hn, g, hg, gx, gs⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    refine ⟨m+n, by omega, f*g, SetLike.mul_mem_graded hf hg,
      x.isPrime.mul_notMem hx gx, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact z.asHomogeneousIdeal.toIdeal.mul_mem_right _ hy
    · exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _ (gs z hz)

/-- Homogeneous avoidance without any assumption on residue field sizes. -/
lemma avoid (s : Finset (ProjectiveSpectrum G)) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : A, f ∈ G m ∧ ∀ x ∈ s, f ∉ x.asHomogeneousIdeal := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨1, by decide, 0, zero_mem _, by simp⟩
    by_contra! bad
    have miss (y) (hy : y ∈ s) :
        ∃ m : ℕ, 0 < m ∧ ∃ f : A, f ∈ G m ∧ f ∈ y.asHomogeneousIdeal ∧
          ∀ z ∈ s.erase y, f ∉ z.asHomogeneousIdeal := by
      obtain ⟨m, hm, f, hf, hs⟩ := ih _ (Finset.erase_ssubset hy)
      obtain ⟨z, hz, hzf⟩ := bad m hm f hf
      have : z = y := by
        by_contra h
        exact hs z (Finset.mem_erase.mpr ⟨h,hz⟩) hzf
      subst z
      exact ⟨m, hm, f, hf, hzf, hs⟩
    obtain ⟨m, hm, f, hf, fx, fs⟩ := miss x hx
    obtain ⟨n, hn, g, hg, gx, gs⟩ := separate G x (s.erase x) (by
      intro y hy
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨l, hl, a, ha, ay, az⟩ := miss y hy
      exact ⟨l, hl, a, ha, az x (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩), ay⟩)
    have hf' : f^n ∈ G (n*m) := SetLike.pow_mem_graded n hf
    have hg' : g^m ∈ G (n*m) := by rw [Nat.mul_comm]; exact SetLike.pow_mem_graded m hg
    obtain ⟨y, hy, hsum⟩ := bad (n*m) (Nat.mul_pos hn hm) _ (add_mem hf' hg')
    let I := y.asHomogeneousIdeal.toIdeal
    by_cases e : y = x
    · subst x
      apply gx
      apply y.isPrime.mem_of_pow_mem m
      exact (I.add_mem_iff_right (I.pow_mem_of_mem fx n hn)).mp hsum
    · have hy' := Finset.mem_erase.mpr ⟨e,hy⟩
      apply fs y hy'
      apply y.isPrime.mem_of_pow_mem n
      exact (I.add_mem_iff_left (I.pow_mem_of_mem (gs y hy') m hm)).mp hsum
end Avoidance

attribute [local instance] MvPolynomial.gradedAlgebra

theorem finiteSubset : Specs.GeoVolumeTwo.FiniteSupportOpens.finiteSubset.{u} := by
  intro k _ X h s hs
  obtain ⟨n, i, hi, _⟩ := h
  obtain ⟨e⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveSpecialization
    (CommRingCat.of k) n
  have he : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  let j : X.left ⟶ Proj (grading k n) := i ≫ e.hom.left
  have hj : IsClosedImmersion j := by
    exact IsClosedImmersion.comp i e.hom.left
  have ht : (Set.image (fun x => j x) s).Finite := hs.image _
  obtain ⟨m, hm, f, hf, hfs⟩ := avoid (grading k n) ht.toFinset
  refine ⟨⟨_, (Proj.isAffineOpen_basicOpen _ f hf hm).preimage j⟩, ?_⟩
  intro x hx
  exact hfs (j x) (ht.mem_toFinset.mpr ⟨x, hx, rfl⟩)

private lemma compact {k : Type u} [Field k] (X : SchemeOverRing k)
    (h : ClassicallyProjective X.hom) : CompactSpace X.left := by
  obtain ⟨n, i, hi, _⟩ := h
  have hp : IsProper (projectiveSpace (Spec (CommRingCat.of k)) n).hom :=
    SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have hc := QuasiCompact.compactSpace_of_compactSpace
    (projectiveSpace (Spec (CommRingCat.of k)) n).hom
  exact QuasiCompact.compactSpace_of_compactSpace i

private lemma tupleCover {X : Scheme.{u}} [CompactSpace X]
    (h : ∀ s : Set X, s.Finite → ∃ U : X.affineOpens, s ⊆ U.1) (d : ℕ) :
    ∃ L : Finset X.affineOpens, ∀ a : Fin d → X, ∃ U ∈ L, ∀ i, a i ∈ U.1 := by
  let V (U : X.affineOpens) : Set (Fin d → X) := ⋂ i, {a | a i ∈ U.1}
  have ho (U) : IsOpen (V U) :=
    isOpen_iInter_of_finite fun i => U.1.isOpen.preimage (continuous_apply i)
  have hc : Set.univ ⊆ ⋃ U, V U := by
    intro a _
    obtain ⟨U, hU⟩ := h _ (Set.finite_range a)
    exact Set.mem_iUnion.mpr ⟨U, Set.mem_iInter.mpr fun i => hU ⟨i, rfl⟩⟩
  obtain ⟨L, hL⟩ := isCompact_univ.elim_finite_subcover V ho hc
  refine ⟨L, fun a => ?_⟩
  obtain ⟨U, hU, ha⟩ := Set.mem_iUnion₂.mp (hL (Set.mem_univ a))
  exact ⟨U, hU, Set.mem_iInter.mp ha⟩

theorem finiteList : Specs.GeoVolumeTwo.FiniteSupportOpens.finiteList.{u} := by
  classical
  intro k _ X h d _
  have hc := compact X h
  obtain ⟨L, hL⟩ := tupleCover (finiteSubset X h) d
  -- Include an open for the empty support even if X itself is empty.
  obtain ⟨W, _⟩ := finiteSubset X h ∅ Set.finite_empty
  refine ⟨insert W L, ?_⟩
  intro K _ _ _ s hs hd
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀,h₀⟩
  · exact ⟨W, by simp, by simp⟩
  let := hs.fintype
  obtain ⟨e⟩ : Nonempty (s ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
      exact hd)
  let z : PrimeSpectrum K := default
  let b : s → X.left := fun p => p.val.left z
  let c : Fin d → X.left := fun _ => b ⟨p₀,h₀⟩
  obtain ⟨U, hu, ha⟩ := hL (Function.extend e b c)
  refine ⟨U, Finset.mem_insert_of_mem hu, ?_⟩
  intro p hp
  have hb := ha (e ⟨p,hp⟩)
  rw [e.injective.extend_apply] at hb
  apply top_unique
  intro y _
  change p.left y ∈ U.1
  have hy : y = z := Subsingleton.elim (α := PrimeSpectrum K) _ _
  rw [hy]
  exact hb

end GeoVolumeTwo.FiniteSupportOpens
