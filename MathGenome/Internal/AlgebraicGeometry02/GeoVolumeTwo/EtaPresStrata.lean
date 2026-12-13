import Mathlib.RingTheory.Unramified.LocalStructure
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresStrata
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace GeoVolumeTwo.Etale
universe u
namespace GeoVolumeTwo.EtaPresStrata
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X Y S : Scheme.{u}}

private lemma noeth [IsNoetherian S] (p : Y ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] :
    IsNoetherian Y :=
  { __ := LocallyOfFiniteType.isLocallyNoetherian p
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }

private lemma qf (f : X ⟶ S) [Etale f] : LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.Etale Γ(S, U) Γ(X, V) := f.etale_appLE hU hV e
  exact inferInstanceAs (Algebra.QuasiFinite Γ(S, U) Γ(X, V))

/-- A point of the closure of an open specializes from a generic point of the open.
Over a generic point of the base, this specialization lies in one discrete fiber. -/
private lemma boundary [IsNoetherian S] (p : Y ⟶ S) [IsFinite p]
    {A : Set Y} (hA : IsOpen A) {x : Y} (hx : x ∈ closure A)
    (hg : p x ∈ genericPoints S) : x ∈ A := by
  have := noeth p
  let D := A ∩ genericPoints Y
  have hD : D.Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset Set.inter_subset_right
  have sub : A ⊆ closure D := by
    intro z hz
    exact hA.inter_closure ⟨hz, by rw [genericPoints.closure]; trivial⟩
  have hc : closure D ⊆ ⋃ y ∈ D, closure ({y} : Set Y) :=
    closure_minimal (fun y hy => Set.mem_biUnion hy (subset_closure (Set.mem_singleton y)))
      (hD.isClosed_biUnion fun _ _ => isClosed_closure)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hc (closure_minimal sub isClosed_closure hx))
  have hs := specializes_iff_mem_closure.mpr hxy
  have ht := hs.map p.continuous
  have he : p y = p x := (ht.antisymm (specializes_iff_closure_subset.mpr
    (hg.2 isIrreducible_singleton.closure ht.closure_subset))).eq
  let F := p ⁻¹' ({p x} : Set S)
  have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp (p.isDiscrete_preimage_singleton (p x))
  have h : (⟨y, he⟩ : F) = ⟨x, rfl⟩ := ((subtype_specializes_iff _ _).mpr hs).eq
  have hyx : y = x := congrArg Subtype.val h
  exact hyx ▸ hy.1

/-- Avoid the closed image of the boundary in a finite factorization. On every
base change into this open the pulled back open immersion has closed range. -/
private lemma goodOpen [IsNoetherian S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f] :
    ∃ O : S.Opens, genericPoints S ⊆ O ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ S), Set.range g ⊆ O → IsFinite (pullback.snd f g) := by
  obtain ⟨Y, j, p, rfl, hj, _, hp⟩ := ZMT.finiteFactorization f
  let A := Set.range j
  have hA : IsOpen A := j.isOpenEmbedding.isOpen_range
  let B := closure A \ A
  refine ⟨⟨(p '' B)ᶜ, (p.isClosedMap _ (isClosed_closure.sdiff hA)).isOpen_compl⟩, ?_, ?_⟩
  · rintro _ hg ⟨x, hx, rfl⟩
    exact hx.2 (boundary p hA hx.1 hg)
  intro T g hg
  have : IsClosedImmersion (pullback.snd j (pullback.fst p g)) := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Pullback.range_snd]
    have he : (pullback.fst p g) ⁻¹' A = (pullback.fst p g) ⁻¹' closure A := by
      refine Set.Subset.antisymm (Set.preimage_mono subset_closure) ?_
      intro z hz
      by_contra hn
      apply hg (Set.mem_range_self (f := g) (pullback.snd p g z))
      exact ⟨_, ⟨hz, hn⟩, by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]⟩
    rw [show Set.range j = A from rfl, he]
    exact isClosed_closure.preimage (pullback.fst p g).continuous
  rw [← pullbackRightPullbackFstIso_inv_snd_snd p g j]
  infer_instance

private lemma goodOnClosed [IsNoetherian X] [X.IsSeparated] [IsNoetherian S]
    (i : S ⟶ X) (U : X.Etale) (h : IsAffine U.left) :
    ∃ O : S.Opens, genericPoints S ⊆ O ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ S), Set.range g ⊆ O →
        IsFinite (pullback.snd U.hom (g ≫ i)) := by
  have : U.left.IsSeparated := inferInstance
  have : IsSeparated U.hom := inferInstanceAs (IsSeparated (show U.left ⟶ X from U.hom))
  have : Etale U.hom := U.prop
  have := qf U.hom
  have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (show U.left ⟶ X from U.hom))
  obtain ⟨O, hO, hfin⟩ := goodOpen (pullback.snd U.hom i)
  refine ⟨O, hO, fun T g hg => ?_⟩
  have := hfin T g hg
  rw [← pullbackLeftPullbackSndIso_inv_snd_snd U.hom i g]
  infer_instance

variable {m : ℕ} (U : Fin m → X.Etale)

private structure Piece where
  T : Scheme.{u}
  i : T ⟶ X
  imm : IsImmersion i
  fin : ∀ a, IsFinite (pullback.snd (U a).hom i)

/-- Intersect the good opens on the reduced closed subscheme supported on C. -/
private lemma removePiece [IsNoetherian X] [X.IsSeparated]
    (ha : ∀ a, IsAffine (U a).left) (C : Closeds X) (hne : C ≠ ⊥) :
    ∃ (P : Piece U) (D : Closeds X), D < C ∧
      Disjoint (Set.range P.i) (D : Set X) ∧ Set.range P.i ∪ (D : Set X) = C := by
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let S := I.subscheme
  let i : S ⟶ X := I.subschemeι
  have hi : Set.range i = (C : Set X) :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal C)
  have : IsNoetherian S := noeth i
  choose O hO hfin using fun a => goodOnClosed i (U a) (ha a)
  let V : S.Opens := ⟨⋂ a, (O a : Set S), isOpen_iInter_of_finite fun a => (O a).isOpen⟩
  have hv : genericPoints S ⊆ V := Set.subset_iInter hO
  have hneV : (V : Set S).Nonempty := by
    by_contra h
    have he := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x, hx⟩ : ∀ x, x ∉ (V : Set S))
    have hg : genericPoints S = ∅ := Set.eq_empty_of_subset_empty (he ▸ hv)
    have hu : (Set.univ : Set S) = ∅ := by rw [← genericPoints.closure, hg, closure_empty]
    obtain ⟨x, hx⟩ := Closeds.coe_nonempty.mpr hne
    obtain ⟨y, _⟩ := hi.ge hx
    exact Set.notMem_empty y (hu ▸ Set.mem_univ y)
  let P : Piece U := ⟨_, V.ι ≫ i, inferInstance, fun a =>
    hfin a _ V.ι (by rw [Scheme.Opens.range_ι]; exact Set.iInter_subset _ a)⟩
  let D : Closeds X := ⟨i '' (V : Set S)ᶜ, i.isClosedMap _ V.isOpen.isClosed_compl⟩
  have hr : Set.range P.i = i '' (V : Set S) := by
    change Set.range (V.ι ≫ i) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  refine ⟨P, D, ?_, ?_, ?_⟩
  · refine lt_of_le_not_ge (show (D : Set X) ⊆ C from (Set.image_subset_range _ _).trans hi.le) ?_
    obtain ⟨x, hx⟩ := hneV
    intro h
    obtain ⟨y, hy, he⟩ := h (hi.le (Set.mem_range_self (f := i) x))
    exact hy ((i.isClosedEmbedding.injective he).symm ▸ hx)
  · rw [hr]
    exact Set.disjoint_image_of_injective i.isClosedEmbedding.injective disjoint_compl_right
  · rw [hr, ← hi]
    change _ ∪ i '' (V : Set S)ᶜ = _
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]

private lemma partition [IsNoetherian X] [X.IsSeparated]
    (ha : ∀ a, IsAffine (U a).left) (C : Closeds X) :
    ∃ (n : ℕ) (P : Fin n → Piece U),
      Pairwise (fun j k => Disjoint (Set.range (P j).i) (Set.range (P k).i)) ∧
      (⋃ j, Set.range (P j).i) = (C : Set X) := by
  apply wellFounded_lt.induction C
  clear C
  intro C ih
  by_cases he : C = ⊥
  · exact ⟨0, Fin.elim0, fun j => Fin.elim0 j, by simp [he]⟩
  obtain ⟨Q, D, hD, hd, hu⟩ := removePiece U ha C he
  obtain ⟨n, P, hp, hc⟩ := ih D hD
  rw [← hc] at hd hu
  have hq (j : Fin n) : Disjoint (Set.range Q.i) (Set.range (P j).i) :=
    hd.mono_right (Set.subset_iUnion (fun k => Set.range (P k).i) j)
  refine ⟨n + 1, Fin.cons Q P, ?_, ?_⟩
  · simp only [pairwise_fin_succ_iff]
    exact ⟨fun j => (hq j).symm, hq, hp⟩
  · refine Eq.trans ?_ hu
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_succ,
      Set.mem_union]
    rfl

theorem strata (X : Scheme.{u}) [IsNoetherian X] [X.IsSeparated]
    {m : ℕ} (U : Fin m → X.Etale) (ha : ∀ a, IsAffine (U a).left)
    (_hq : ∀ a, qcqs X (U a)) :
    ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (i : ∀ j, T j ⟶ X),
      (∀ j, IsImmersion (i j)) ∧
      Pairwise (fun j k => Disjoint (Set.range (i j)) (Set.range (i k))) ∧
      (⋃ j, Set.range (i j)) = Set.univ ∧
      ∀ j a, IsFinite ((change (i j)).obj (U a)).hom := by
  obtain ⟨n, P, hp, hc⟩ := partition U ha ⊤
  exact ⟨n, fun j => (P j).T, fun j => (P j).i, fun j => (P j).imm, hp, hc,
    fun j => (P j).fin⟩

end GeoVolumeTwo.EtaPresStrata
