import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SliceLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ProperTransport
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Slice
import Batteries.Tactic.OpenPrivate

open Function Set Filter Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold Pointwise

namespace GeoEleven

open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.NormalSlice
open Specs.GeoEleven.CosetPrincipal
open Specs.GeoEleven.SliceLocal
open Specs.GeoEleven.Slice
open Specs.GeoEleven.AssociatedBundle (Total mk orbitSetoid)

open private invariantBall_subset_nhds from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.NormalSlice

set_option maxHeartbeats 2000000

section AssociatedRestriction

variable {G V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V]
variable (H : Subgroup G)
local instance : MulAction Hᵐᵒᵖ G := rightMulAction H
variable {D B : Opens V} [MulAction H D] [MulAction H B]

/-- Restricting the fiber to an invariant open subset gives an open part of the
associated quotient, with its original quotient topology. -/
private theorem associatedOpenRestriction (hDB : D ≤ B)
    (hi : ∀ (h : H) (v : D), Opens.inclusion hDB (h • v) = h • Opens.inclusion hDB v) :
    ∃ (R : Opens (Total H G B)) (e : Total H G D ≃ₜ R),
      ∀ g v, (e (mk (H := H) g v)).val = mk (H := H) g (Opens.inclusion hDB v) := by
  let i := Opens.inclusion hDB
  let m : G × B → Total H G B := @Quotient.mk' _ (orbitSetoid H)
  let mD : G × D → Total H G D := @Quotient.mk' _ (orbitSetoid H)
  let I : G × D → G × B := fun p => (p.1, i p.2)
  have hm : IsQuotientMap m := isQuotientMap_quotient_mk'
  have hmD : IsQuotientMap mD := isQuotientMap_quotient_mk'
  have hI : Continuous I := continuous_fst.prodMk
    ((continuous_subtype_val.subtype_mk _).comp continuous_snd)
  have hrel (p q : G × D) : (orbitSetoid H).r (I p) (I q) ↔ (orbitSetoid H).r p q := by
    constructor
    · rintro ⟨h, hg, hv⟩
      exact ⟨h, hg, Subtype.ext (congrArg (fun w : B => w.val) ((hi h⁻¹ p.2).trans hv))⟩
    · rintro ⟨h, hg, hv⟩
      exact ⟨h, hg, (hi h⁻¹ p.2).symm.trans (congrArg i hv)⟩
  let J : Total H G D → Total H G B := Quotient.map I (fun p q => (hrel p q).2)
  have hJ : Injective J := by
    rintro ⟨p⟩ ⟨q⟩ hj
    exact Quotient.sound ((hrel p q).1 (Quotient.exact hj))
  have hpre (p : G × B) : m p ∈ range J ↔ p.2.val ∈ D := by
    constructor
    · rintro ⟨⟨q⟩, hq⟩
      obtain ⟨h, hg, hv⟩ := Quotient.exact (s := orbitSetoid H) (a := I q) (b := p) hq
      exact (congrArg (fun w : B => w.val) ((hi h⁻¹ q.2).trans hv)) ▸ (h⁻¹ • q.2 : D).property
    · intro hp
      exact ⟨mD (p.1, ⟨p.2.val, hp⟩), congrArg m (Prod.ext rfl (Subtype.ext rfl))⟩
  have hR : IsOpen (range J) := by
    rw [← hm.isOpen_preimage]
    have hset : m ⁻¹' range J = (fun p : G × B => p.2.val) ⁻¹' (D : Set V) :=
      Set.ext hpre
    rw [hset]
    exact D.isOpen.preimage (continuous_subtype_val.comp continuous_snd)
  let R : Opens (Total H G B) := ⟨range J, hR⟩
  let e : Total H G D ≃ R := Equiv.ofInjective J hJ
  have he : Continuous e := by
    apply hmD.continuous_iff.mpr
    exact (hm.continuous.comp hI).subtype_mk _
  have hInv : Continuous e.symm := by
    apply (hm.restrictPreimage_isOpen hR).continuous_iff.mpr
    let lift : m ⁻¹' range J → G × D :=
      fun p => (p.val.1, ⟨p.val.2.val, (hpre p.val).mp p.property⟩)
    have hlift : Continuous lift := (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
    apply (hmD.continuous.comp hlift).congr
    intro p
    apply e.injective
    apply Subtype.ext
    change m (I (lift p)) = (e (e.symm ((range J).restrictPreimage m p))).val
    rw [e.apply_symm_apply]
    exact congrArg m (Prod.ext rfl (Subtype.ext rfl))
  exact ⟨R, ⟨e, he, hInv⟩, fun _ _ => rfl⟩

end AssociatedRestriction


/-- An injective local diffeomorphism on an open submanifold is a
diffeomorphism onto its open image. -/
private theorem diffeomorphOfInjOn
    {E F Q M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Q] [ChartedSpace E Q] [TopologicalSpace M] [ChartedSpace F M]
    (R : Opens Q) {f : Q → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hinj : InjOn f R) (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f R) :
    ∃ (U : Opens M) (d : R ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ U),
      (U : Set M) = f '' (R : Set Q) ∧ ∀ q : R, (d q).val = f q.val := by
  have hopen : IsOpen (f '' (R : Set Q)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, hφ, heq⟩ := hloc ⟨q, hq⟩
    let S := (R : Set Q) ∩ φ.source
    have hS : IsOpen S := R.isOpen.inter φ.open_source
    have hlocal : IsOpen (φ '' S) :=
      φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hS inter_subset_right
    apply Filter.mem_of_superset (hlocal.mem_nhds ?_) ?_
    · exact ⟨q, ⟨hq, hφ⟩, (heq hφ).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, heq hz.2⟩
  let U : Opens M := ⟨f '' (R : Set Q), hopen⟩
  let k : R → U := fun q => ⟨f q.val, ⟨q.val, q.property, rfl⟩⟩
  have hk : Bijective k := by
    refine ⟨fun a b h => Subtype.ext (hinj a.property b.property (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  let e := Equiv.ofBijective k hk
  refine ⟨U, { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, rfl, fun _ => rfl⟩
  · exact (ContMDiff.subtypeVal_comp_iff U k).mp (hf.comp contMDiff_subtype_val)
  · apply (ContMDiff.subtypeVal_comp_iff R e.symm).mp
    intro y
    let q : R := e.symm y
    have hq : f q.val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    obtain ⟨φ, hφ, heq⟩ := hloc q
    let S := (R : Set Q) ∩ φ.source
    have hS : IsOpen S := R.isOpen.inter φ.open_source
    have hlocal : IsOpen (φ '' S) :=
      φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hS inter_subset_right
    have hy : y.val ∈ φ '' S := ⟨q.val, ⟨q.property, hφ⟩, (heq hφ).symm.trans hq⟩
    have hyt : y.val ∈ φ.target := by
      obtain ⟨z, hz, hez⟩ := hy
      exact hez ▸ φ.toOpenPartialHomeomorph.map_source hz.2
    have hSmooth : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (fun z : U => φ.symm z.val) y :=
      contMDiffAt_subtype_iff.mpr
        ((φ.contMDiffOn_invFun y.val hyt).contMDiffAt (φ.open_target.mem_nhds hyt))
    apply hSmooth.congr_of_eventuallyEq
    filter_upwards [(hlocal.preimage continuous_subtype_val).mem_nhds hy] with y' hy'
    obtain ⟨z, hz, hz'⟩ := hy'
    have hpre : e ⟨z, hz.1⟩ = y' := Subtype.ext ((heq hz.2).trans hz')
    change (e.symm y').val = φ.symm y'.val
    rw [← hpre, e.symm_apply_apply]
    change z = φ.symm (f z)
    rw [heq hz.2]
    exact (φ.toOpenPartialHomeomorph.left_inv hz.2).symm

section OrbitQuotient

variable {G B U : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace B] [TopologicalSpace U] [MulAction G U]

private theorem orbitProjection_smul {A X : Type*} [Group A] [MulAction A X] (a : A) (x : X) :
    leftOrbitProjectionValue (G := A) (a • x) = leftOrbitProjectionValue (G := A) x :=
  Quotient.sound (MulAction.mem_orbit _ a)

/-- Left orbits on the associated quotient are exactly the fiber orbits. -/
private theorem sliceOrbitHomeomorph (H : Subgroup G) [MulAction H B]
    (e : letI := rightMulAction H; Total H G B ≃ₜ U)
    (he : letI := rightMulAction H
          ∀ (a g : G) (v : B), e (mk (H := H) (a * g) v) = a • e (mk (H := H) g v)) :
    ∃ k : LeftOrbitSpaceValue G U ≃ₜ LeftOrbitSpaceValue H B,
      letI := rightMulAction H
      ∀ g v, k (leftOrbitProjectionValue (G := G) (e (mk (H := H) g v))) =
        leftOrbitProjectionValue (G := H) v := by
  letI := rightMulAction H
  let πB := leftOrbitProjectionValue (G := H) (M := B)
  let πU := leftOrbitProjectionValue (G := G) (M := U)
  let P : Total H G B → LeftOrbitSpaceValue H B :=
    Quotient.lift (fun p : G × B => πB p.2) (by
      intro p q h
      obtain ⟨a, _, ha⟩ := h
      rw [← ha]
      exact (orbitProjection_smul a⁻¹ p.2).symm)
  have hP : Continuous P := (continuous_quotient_mk'.comp continuous_snd).quotient_lift _
  have hleft (a : G) (y : U) : P (e.symm (a • y)) = P (e.symm y) := by
    obtain ⟨⟨g, v⟩, hv⟩ := Quotient.exists_rep (e.symm y)
    have hv' : e (mk (H := H) g v) = y := (congrArg e hv).trans (e.apply_symm_apply y)
    rw [← hv', ← he, e.symm_apply_apply, e.symm_apply_apply]
    rfl
  let A : LeftOrbitSpaceValue G U → LeftOrbitSpaceValue H B :=
    Quotient.lift (P ∘ e.symm) (by
      intro y z h
      obtain ⟨a, rfl⟩ := h
      exact hleft a z)
  have hA : Continuous A := (hP.comp e.symm.continuous).quotient_lift _
  let C : LeftOrbitSpaceValue H B → LeftOrbitSpaceValue G U :=
    Quotient.lift (fun v => πU (e (mk (H := H) 1 v))) (by
      intro v w h
      obtain ⟨a, rfl⟩ := h
      have hmk : mk (H := H) 1 (a • w) = mk (H := H) (a : G) w := by
        apply Quotient.sound
        exact ⟨a, one_mul _, inv_smul_smul _ _⟩
      rw [hmk, ← mul_one (a : G), he]
      exact orbitProjection_smul (a : G) (e (mk (H := H) 1 w)))
  have hC : Continuous C :=
    (continuous_quotient_mk'.comp (e.continuous.comp
      (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)))).quotient_lift _
  have hA_rep (g : G) (v : B) : A (πU (e (mk (H := H) g v))) = πB v := by
    change P (e.symm (e (mk (H := H) g v))) = πB v
    rw [e.symm_apply_apply]
    rfl
  refine ⟨⟨⟨A, C, ?_, ?_⟩, hA, hC⟩, hA_rep⟩
  · intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨⟨g, v⟩, hv⟩ := Quotient.exists_rep (e.symm y)
    have hv' : e (mk (H := H) g v) = y := (congrArg e hv).trans (e.apply_symm_apply y)
    change C (A (πU y)) = πU y
    rw [← hv', hA_rep]
    change πU (e (mk (H := H) 1 v)) = πU (e (mk (H := H) g v))
    rw [← mul_one g, he]
    exact (orbitProjection_smul g _).symm
  · intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact hA_rep 1 v

end OrbitQuotient


/-- A proper smooth action is modeled near each orbit by its associated
normal ball, with the corresponding homeomorphism of orbit spaces. -/
theorem exists_slice : exists_sliceType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hact hp x
  let H := leftStabilizerValue (G := G) x
  let T := orbitTangent (E := E) (F := F) (G := G) x
  let V := F ⧸ T
  letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
  letI : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (F ⧸ T))
  letI : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (F ⧸ T))
  letI : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ (F ⧸ T))
  letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  letI : MulAction Hᵐᵒᵖ G := rightMulAction H
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨ρ, b, j, hρ, hb, hbpos, _, hi, r, hr, hB, s, hs, hs0, _, hseq, hlocal⟩ :=
    exists_sliceLocal hact hp x
  let B : Opens V := ⟨normalBall b r, hB⟩
  let b₀ : B := ⟨0, by change Real.sqrt (b 0 0) < r; simpa using hr⟩
  letI : MulAction H B := ballAction ρ b r hi
  let Q := Total H G B
  let m : G × B → Q := fun p => mk (H := H) p.1 p.2
  change localSliceConclusion x b j r b₀ Subtype.val m (leftTranslate H) s at hlocal
  obtain ⟨ht, hc, K, cQ, hMan, hm, hl, _, f, hf, hfm, _, _, N, O, η, _, h1,
    hη, hηr, hN, hON, hloc⟩ := hlocal
  letI : T2Space Q := ht
  letI : SecondCountableTopology Q := hc
  letI : ChartedSpace (K × V) Q := cQ
  letI : IsManifold 𝓘(ℝ, K × V) ∞ Q := hMan
  let W : Set G := ⋃ h : H, (fun g : G => g * (h : G)⁻¹) ⁻¹' (O : Set G)
  have hW : IsOpen W := isOpen_iUnion fun h => O.isOpen.preimage (continuous_mul_const _)
  have hHW : (H : Set G) ⊆ W := by
    intro g hg
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, by change g * g⁻¹ ∈ O; simpa using h1⟩
  obtain ⟨P, hP, hxP, htrans⟩ := exists_open_neighborhood_transport_subset hp x W hW hHW
  have hnear : s ⁻¹' P ∈ 𝓝 (0 : V) :=
    ((hs.contMDiffAt (hB.mem_nhds b₀.property)).continuousAt) (hP.mem_nhds (by change s 0 ∈ P; rw [hs0]; exact hxP))
  obtain ⟨τ, hτ, _, hτP⟩ := invariantBall_subset_nhds b hb hbpos hnear
  let ε := min τ η
  have hεr : ε ≤ r := (min_le_right τ η).trans hηr
  refine ⟨ρ, b, hρ, hb, hbpos, hi, s, hs0, r, hB, ht, hc, K, cQ, hMan,
    ε, lt_min hτ hη, hεr, ?_⟩
  intro δ hδ hδε
  have hδr := hδε.trans hεr
  have hδη := hδε.trans (min_le_right τ η)
  have hδτ := hδε.trans (min_le_left τ η)
  have hμ : Continuous (fun v : V => Real.sqrt (b v v)) :=
    ((IsModuleTopology.continuous_bilinear_of_finite_left b).comp
      (continuous_id.prodMk continuous_id)).sqrt
  have hD : IsOpen (normalBall b δ) := isOpen_lt hμ continuous_const
  let D : Opens V := ⟨normalBall b δ, hD⟩
  let o : D := ⟨0, by change Real.sqrt (b 0 0) < δ; simpa using hδ⟩
  letI : MulAction H D := ballAction ρ b δ hi
  have hDB : D ≤ B := fun _ h => lt_of_lt_of_le h hδr
  let i : D → B := Opens.inclusion hDB
  have hi_smul (h : H) (v : D) : i (h • v) = h • i v := Subtype.ext rfl
  obtain ⟨R, e, he⟩ := associatedOpenRestriction H hDB hi_smul
  refine ⟨hD, ?_⟩
  change sliceOnBall (E := E) (F := F) (K := K) x H D o s (fun p => m (p.1, i p.2))
  have hRrep (q : R) : ∃ (g : G) (v : D), e (mk (H := H) g v) = q := by
    obtain ⟨⟨g, v⟩, hv⟩ := Quotient.exists_rep (e.symm q)
    exact ⟨g, v, congrArg e hv |>.trans (e.apply_symm_apply q)⟩
  have hmem (q : R) (p : G × B) (hpq : m p = q.val) : p.2.val ∈ D := by
    obtain ⟨g, v, hv⟩ := hRrep q
    have heq : m (g, i v) = m p := (he g v).symm.trans ((congrArg Subtype.val hv).trans hpq.symm)
    obtain ⟨h, _, hh⟩ := Quotient.exact (s := orbitSetoid H) heq
    exact (congrArg (fun w : B => w.val) ((hi_smul h⁻¹ v).trans hh)) ▸ (h⁻¹ • v : D).property
  have hproj : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) ∞
      (fun p : G × D => e (mk (H := H) p.1 p.2)) := by
    apply (ContMDiff.subtypeVal_comp_iff R _).mp
    change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) ∞
      (fun p : G × D => (e (mk (H := H) p.1 p.2)).val)
    simp_rw [he]
    exact hm.comp (contMDiff_fst.prodMk ((contMDiff_inclusion hDB).comp contMDiff_snd))
  refine ⟨R, e, he, hproj, ?_, ?_⟩
  · intro q
    obtain ⟨A, hA, l, hls, hlm⟩ := hl q.val
    let L : Opens R := ⟨Subtype.val ⁻¹' (A : Set Q), A.isOpen.preimage continuous_subtype_val⟩
    let a : L → A := fun z => ⟨z.val.val, z.property⟩
    have ha : ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, K × V) ∞ a := by
      apply (ContMDiff.subtypeVal_comp_iff A a).mp
      exact (contMDiff_subtype_val (U := R)).comp (contMDiff_subtype_val (U := L))
    let lift : L → G × D := fun z =>
      ((l (a z)).1, ⟨(l (a z)).2.val, hmem z.val (l (a z)) (hlm (a z))⟩)
    refine ⟨L, hA, lift, ?_, ?_⟩
    · have h₁ : ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, E) ∞ (fun z => (lift z).1) := by
        change ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, E) ∞ (fun z : L => (l (a z)).1)
        exact contMDiff_fst.comp (hls.comp ha)
      have h₂ : ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, V) ∞ (fun z => (lift z).2) := by
        apply (ContMDiff.subtypeVal_comp_iff D _).mp
        change ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, V) ∞ (fun z : L => (l (a z)).2.val)
        exact (contMDiff_subtype_val (U := B)).comp (contMDiff_snd.comp (hls.comp ha))
      exact h₁.prodMk h₂
    · intro z
      apply Subtype.ext
      rw [he]
      exact (congrArg m (Prod.ext rfl (Subtype.ext rfl))).trans (hlm (a z))
  have hfinj : InjOn f (R : Set Q) := by
    intro q hq z hz eq
    obtain ⟨g, v, hv⟩ := hRrep ⟨q, hq⟩
    obtain ⟨k, w, hw⟩ := hRrep ⟨z, hz⟩
    have hq' := (he g v).symm.trans (congrArg Subtype.val hv)
    have hz' := (he k w).symm.trans (congrArg Subtype.val hw)
    change m (g, i v) = q at hq'
    change m (k, i w) = z at hz'
    rw [← hq', ← hz', hfm, hfm] at eq
    change g • s v.val = k • s w.val at eq
    let a := k⁻¹ * g
    have ha : a • s v.val = s w.val := by
      rw [show a = k⁻¹ * g from rfl, mul_smul, eq, inv_smul_smul]
    have haW : a ∈ W := htrans a
      ⟨s w.val, Set.mem_smul_set.mpr ⟨s v.val, hτP (lt_of_lt_of_le v.property hδτ), ha⟩,
        hτP (lt_of_lt_of_le w.property hδτ)⟩
    obtain ⟨h, hh⟩ := mem_iUnion.mp haW
    let u := a * (h : G)⁻¹
    have hu : u ∈ O := hh
    have hua : u * (h : G) = a := inv_mul_cancel_right _ _
    have hEq : f (m (u, h • i v)) = f (m (1, i w)) := by
      rw [hfm, hfm, one_smul]
      change u • s (ρ h v.val) = s w.val
      rw [hseq h v.val (i v).property, ← mul_smul, hua, ha]
    have hsmall (v' : D) : (i v').val ∈ normalBall b η :=
      lt_of_lt_of_le v'.property hδη
    have hclasses : m (u, h • i v) = m (1, i w) :=
      hN (hON u hu _ (by rw [← hi_smul]; exact hsmall (h • v)))
        (hON 1 h1 _ (hsmall w)) hEq
    have hc' : m (a, i v) = m (u, h • i v) := by
      symm
      apply Quotient.sound
      exact ⟨h, hua, inv_smul_smul h (i v)⟩
    have hall := congrArg (leftTranslate H k) (hc'.trans hclasses)
    change m (k * a, i v) = m (k * 1, i w) at hall
    rw [show k * a = g from mul_inv_cancel_left k g, mul_one] at hall
    exact hq'.symm.trans (hall.trans hz')
  have hfloc : IsLocalDiffeomorphOn 𝓘(ℝ, K × V) 𝓘(ℝ, F) ∞ f R := by
    rintro ⟨q, hq⟩
    obtain ⟨g, v, hv⟩ := hRrep ⟨q, hq⟩
    have hq' : m (g, i v) = q := (he g v).symm.trans (congrArg Subtype.val hv)
    change IsLocalDiffeomorphAt 𝓘(ℝ, K × V) 𝓘(ℝ, F) ∞ f q
    rw [← hq']
    exact hloc g (i v) (lt_of_lt_of_le v.property hδη)
  obtain ⟨U, d, _, hd⟩ := diffeomorphOfInjOn R hf hfinj hfloc
  have hd_rep (g : G) (v : D) : (d (e (mk (H := H) g v))).val = g • s v.val :=
    (hd _).trans (congrArg f (he g v) |>.trans (hfm g (i v)))
  have hU (a : G) (y : M) (hy : y ∈ U) : a • y ∈ U := by
    obtain ⟨q, hq⟩ := d.surjective ⟨y, hy⟩
    have hyq : (d q).val = y := congrArg Subtype.val hq
    obtain ⟨g, v, hv⟩ := hRrep q
    rw [← hyq, ← hv, hd_rep, ← mul_smul, ← hd_rep]
    exact (d (e (mk (H := H) (a * g) v))).property
  letI : MulAction G U := invariantOpenAction U hU
  have hbase (g : G) : (d (e (mk (H := H) g o))).val = g • x := by
    rw [hd_rep, show o.val = 0 from rfl, hs0]
  have hd_action (a g : G) (v : D) :
      d (e (mk (H := H) (a * g) v)) = a • d (e (mk (H := H) g v)) := by
    apply Subtype.ext
    change (d (e (mk (H := H) (a * g) v))).val = a • (d (e (mk (H := H) g v))).val
    rw [hd_rep, hd_rep, mul_smul]
  refine ⟨U, hU, fun g => hbase g ▸ (d (e (mk (H := H) g o))).property,
    d, (hbase 1).trans (one_smul G x), hd_rep, ?_, ?_⟩
  · intro a q
    obtain ⟨⟨g, v⟩, rfl⟩ := Quotient.exists_rep q
    exact hd_action a g v
  · exact sliceOrbitHomeomorph H (e.trans d.toHomeomorph) hd_action

end GeoEleven
