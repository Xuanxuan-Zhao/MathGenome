import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModelVanishing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.ModelVanishing

set_option backward.isDefEq.respectTransparency false
open private finite_global_generators from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
open private finite_free_coherent coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

section Avoidance
variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
    (G : ℕ → σ) [GradedRing G]

private lemma singleAvoid (x : Proj G) :
    ∃ (f : R) (d : ℕ), f ∈ G d ∧ 0 < d ∧ f ∉ x.asHomogeneousIdeal := by
  classical
  by_contra!
  refine x.not_irrelevant_le fun z hz ↦ ?_
  rw [← DirectSum.sum_support_decompose G z]
  exact x.1.toIdeal.sum_mem fun k hk ↦ this _ k (SetLike.coe_mem _) <| by_contra <| by aesop

-- Homogeneous prime avoidance, cf. Stacks 00JS.
private lemma avoid (s : Finset (Proj G)) :
    ∃ (f : R) (d : ℕ), f ∈ G d ∧ 0 < d ∧ ∀ x ∈ s, f ∉ x.asHomogeneousIdeal := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    case neg => exact ⟨0, 1, zero_mem _, Nat.one_pos, fun x hx => (hs ⟨x,hx⟩).elim⟩
    obtain ⟨p,hp⟩ := hs
    choose! f d hdeg hd hf using fun x (hx : x ∈ s) =>
      ih _ (Finset.erase_ssubset hx)
    by_contra h
    have bad (x) (hx : x ∈ s) : f x ∈ x.asHomogeneousIdeal := by
      by_contra hn
      apply h
      refine ⟨_, _, hdeg x hx, hd x hx, fun y hy => ?_⟩
      by_cases e : y = x
      · exact e.symm ▸ hn
      exact hf x hx y (Finset.mem_erase.mpr ⟨e,hy⟩)
    obtain ⟨a,k,ha,hk,hap⟩ := singleAvoid G p
    let t := s.erase p
    let b := a * ∏ x ∈ t, f x
    let l := k + ∑ x ∈ t, d x
    have hb : b ∈ G l := SetLike.mul_mem_graded ha
      (SetLike.prod_mem_graded G d f fun x hx => hdeg x (Finset.mem_of_mem_erase hx))
    have hl : 0 < l := Nat.add_pos_left hk _
    have h₁ := SetLike.pow_mem_graded l (hdeg p hp)
    have h₂ := SetLike.pow_mem_graded (d p) hb
    rw [smul_eq_mul] at h₁
    rw [smul_eq_mul, mul_comm] at h₂
    refine h ⟨_, _, add_mem h₁ h₂, Nat.mul_pos hl (hd p hp), fun x hx hm => ?_⟩
    let I := x.asHomogeneousIdeal.toIdeal
    change f p ^ l + b ^ d p ∈ I at hm
    by_cases e : x = p
    · subst x
      have hbp := p.isPrime.mem_of_pow_mem _ ((I.add_mem_iff_right
        (I.pow_mem_of_mem (bad p hp) l hl)).mp hm)
      rcases p.isPrime.mem_or_mem hbp with hpa | ht
      · exact hap hpa
      obtain ⟨y,hy,hy'⟩ := p.isPrime.prod_mem_iff.mp ht
      exact hf y (Finset.mem_of_mem_erase hy) p
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1.symm,hp⟩) hy'
    · have hbx : b ∈ I := I.mul_mem_left _ (I.mem_of_dvd
        (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨e,hx⟩)) (bad x hx))
      exact hf p hp x (Finset.mem_erase.mpr ⟨e,hx⟩)
        (x.isPrime.mem_of_pow_mem _ ((I.add_mem_iff_left
          (I.pow_mem_of_mem hbx _ (hd p hp))).mp hm))

end Avoidance

-- Each irreducible piece of the complement is strictly below a component.
-- In dimension at most one, every point of such a piece is generic in it.
private lemma finiteComplement {Y : Type u} [TopologicalSpace Y] [NoetherianSpace Y]
    [T0Space Y] (hd : topologicalKrullDim Y ≤ 1) (s : Set Y) (hs : IsClosed s)
    (hm : ∀ t ∈ irreducibleComponents Y, ¬ t ⊆ s) : s.Finite := by
  obtain ⟨C,hC,hcl,hir,hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [hcov]
  apply hC.sUnion
  intro t ht
  obtain ⟨v,hv,htv⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible t (hir t ht)
  let T : IrreducibleCloseds Y := ⟨t,hir t ht,hcl t ht⟩
  let V : IrreducibleCloseds Y := ⟨v,hv.1,isClosed_of_mem_irreducibleComponents v hv⟩
  have lt : T < V := lt_of_le_not_ge htv fun h => hm v hv
    (Set.Subset.trans h (hcov.symm ▸ Set.subset_sUnion_of_mem ht : t ⊆ s))
  have small (x : Y) (hx : x ∈ t) : t ⊆ closure {x} := by
    let P : IrreducibleCloseds Y := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
    by_contra hn
    have hl : P < T := lt_of_le_not_ge
      (closure_minimal (Set.singleton_subset_iff.mpr hx) (hcl t ht)) hn
    have h1 : 1 ≤ Order.height T := le_trans (by simp) (Order.height_add_one_le hl)
    have h2 := (add_le_add_left h1 1).trans (Order.height_add_one_le lt)
    have h3 : Order.height V ≤ 1 := WithBot.coe_le_coe.mp ((Order.height_le_krullDim V).trans hd)
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) (h2.trans h3)
  apply Set.Subsingleton.finite
  intro x hx y hy
  exact Inseparable.eq (Specializes.antisymm (specializes_iff_mem_closure.mpr (small x hx hy))
    (specializes_iff_mem_closure.mpr (small y hy hx)))

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {f : X ⟶ Spec A}

private lemma proper (h : ClassicallyProjective f) : IsProper f := by
  obtain ⟨n,i,hi,rfl⟩ := h
  have := SchemeFoundations.ProperProjectiveSpace.isProper (Spec A) n
  infer_instance

private lemma affineAround (h : ClassicallyProjective f) (s : Set X) (hs : s.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U := by
  classical
  obtain ⟨n,i,hi,_⟩ := h
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec A) n
  let U : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let m := C.gluing.ι.app U
  have : IsIso m := (C.gluing.isPullback U).isIso_snd_of_isIso (Spec A).topIso.isIso_hom
  let j := i ≫ inv m
  let G := (Classical.choice C.pieces).algebra.grading U.val
  obtain ⟨a,d,ha,hd,hmem⟩ := avoid G (hs.image j).toFinset
  refine ⟨_, (Proj.isAffineOpen_basicOpen G a ha hd).preimage j, fun x hx => ?_⟩
  exact hmem (j x) ((hs.image j).mem_toFinset.mpr ⟨x,hx,rfl⟩)

-- The image of any nonempty closed complement would contain the closed point.
private lemma cover [IsNoetherianRing A] [IsLocalRing A] (h : ClassicallyProjective f)
    (hd : schemeDimension (f.fiber (IsLocalRing.closedPoint A)) ≤ 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  classical
  have := proper h
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := {}
  let y := IsLocalRing.closedPoint A
  let Y := f.fiber y
  let i := f.fiberι y
  have : NoetherianSpace Y := i.isEmbedding.isInducing.noetherianSpace
  let a (t : irreducibleComponents Y) : Y := t.property.1.nonempty.choose
  have ha (t : irreducibleComponents Y) : a t ∈ t.val := t.property.1.nonempty.choose_spec
  have : Finite (irreducibleComponents Y) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨U,hU,hu⟩ := affineAround h _ ((Set.finite_range a).image i)
  have hc := finiteComplement hd _ (i ⁻¹ᵁ U).isOpen.isClosed_compl (by
    intro t ht H
    exact H (ha ⟨t,ht⟩) (hu ⟨_,⟨⟨t,ht⟩,rfl⟩,rfl⟩))
  obtain ⟨V,hV,hv⟩ := affineAround h _ (hc.image i)
  refine ⟨U,V,hU,hV,top_le_iff.mp fun x _ => ?_⟩
  by_contra hx
  have hy : y ∈ f '' (↑(U ⊔ V) : Set X)ᶜ :=
    (IsLocalRing.specializes_closedPoint (f x)).mem_closed
      (f.isClosedMap _ (U ⊔ V).isOpen.isClosed_compl) ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hf⟩ := hy
  obtain ⟨w,rfl⟩ : z ∈ Set.range i := (f.range_fiberι y).symm ▸
    (show z ∈ f ⁻¹' {y} from hf)
  exact hz (Or.inr (hv ⟨w, fun hw => hz (Or.inl hw), rfl⟩))

theorem higher : Specs.GeoVolumeTwo.ModelVanishing.higher.{u} := by
  intro A _ _ _ X f h hd F hF j hj
  have := proper h
  obtain ⟨U,V,hU,hV,he⟩ := cover h hd
  let W : ULift.{u} (Fin 2) → X.Opens := fun k => if k.down = 0 then U else V
  have hw : (⨆ k, W k) = ⊤ := by
    apply top_unique
    rw [← he]
    exact
      sup_le (le_iSup W ⟨0⟩) (le_iSup W ⟨1⟩)
  have ha : ∀ k, IsAffineOpen (W k) := by
    intro k
    unfold W
    split <;> assumption
  obtain ⟨e,_⟩ := ZCoh.cech.2.2 f W hw (ZCoh.cech.1 f W ha)
  have hz := LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_homology_of_card_le
    (X := Over.mk f) W F j (by simpa using hj)
  have hzero := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso (e F (coherent_isQuasicoherent hF) j))
  exact hzero

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

private lemma freeVanishing (I : Type u) [Finite I]
    (h : Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X))) :
    IsZero ((cohomology (X := X) ⊤ 1).obj (SheafOfModules.free I)) := by
  classical
  let G := cohomology (X := X) ⊤ 1
  obtain ⟨_,he⟩ := ZCoh.boundaries.1.1 (⊤ : X.Opens)
  have : G.Additive := he.additive 1
  let := Fintype.ofFinite I
  -- Reindex in Type 0 for preservation of finite biproducts.
  let B := fun _ : Fin (Fintype.card I) => unit X
  let r : (SheafOfModules.free I : X.Modules) ≅ ∐ B := Sigma.reindex (Fintype.equivFin I) B
  let e := G.mapIso (r ≪≫ (biproduct.isoCoproduct B).symm) ≪≫ G.mapBiproduct B ≪≫
    ModuleCat.biproductIsoPi (fun i => G.obj (B i))
  have (i : Fin (Fintype.card I)) : Subsingleton (G.obj (B i)) := h
  exact (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstance : Subsingleton (∀ i, G.obj (B i)))).of_iso e

theorem first : Specs.GeoVolumeTwo.ModelVanishing.first.{u} := by
  intro A _ _ _ X f h hd hO F hF hg
  have := proper h
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨n,s,hs⟩ := finite_global_generators f hg (ProperCoh.affineFiniteness f F hF 0).1
  let I := ULift.{u} (Fin (n + 1))
  let p := sectionEvaluation F (fun j : I => s j.down)
  have : Epi p := hs
  have hk := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel p
    (finite_free_coherent I) hF).1
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
  obtain ⟨_,he⟩ := ZCoh.boundaries.1.1 (⊤ : X.Opens)
  have hz := ModuleCat.isZero_iff_subsingleton.mpr (higher f h hd _ hk 2 le_rfl)
  exact ModuleCat.isZero_iff_subsingleton.mp ((he.exact₃ hS 1).exact.isZero_X₂
    ((freeVanishing I hO).eq_of_src _ _) (hz.eq_of_tgt _ _))

end GeoVolumeTwo.ModelVanishing
