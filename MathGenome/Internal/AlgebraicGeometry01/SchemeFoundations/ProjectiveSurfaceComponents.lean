import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import Mathlib.RingTheory.MvPolynomial.Ideal
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open MvPolynomial HomogeneousLocalization
open Specs.SchemeFoundations.ProjectiveSurfaceComponents
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading projectiveSpace)
open SchemeFoundations.SmoothSurfaceComponents
  (smoothComponents finiteComponents pointBlowupComponents pointBlowupSequence)

universe u

namespace SchemeFoundations.ProjectiveSurfaceComponents

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

open private map_toSpecZero mapZero from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange

/-- Setting the complementary coordinates to zero preserves total degree. -/
private def blockQuotient (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) : grading k n →+*ᵍ grading k m where
  toRingHom := (killCompl b.injective).toRingHom
  map_mem := by
    intro d p hp
    change (p.killCompl b.injective).IsHomogeneous d
    intro a ha
    rw [coeff_killCompl] at ha
    have h := (show p.IsHomogeneous d from hp) ha
    change Finsupp.weight (fun _ => 1) (a.mapDomain b) = d at h
    change Finsupp.weight (fun _ => 1) a = d
    rwa [← Finsupp.degree_eq_weight_one, Finsupp.degree_mapDomain,
      Finsupp.degree_eq_weight_one] at h

private lemma blockQuotient_lift (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) (d : ℕ) {p : MvPolynomial (Fin (m + 1)) k}
    (hp : p ∈ grading k m d) : ∃ x ∈ grading k n d, blockQuotient k b x = p :=
  ⟨rename b p, (show p.IsHomogeneous d from hp).rename_isHomogeneous,
    killCompl_rename_app b.injective p⟩

private lemma blockQuotient_X (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) (j : Fin (m + 1)) :
    blockQuotient k b (X (b j)) = X j := by
  change killCompl b.injective (X (b j)) = X j
  simpa only [rename_X] using killCompl_rename_app b.injective (X (R := k) j)

private lemma blockQuotient_X_outside (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) {j : Fin (n + 1)} (hj : j ∉ Set.range b) :
    blockQuotient k b (X j) = 0 := by
  change killCompl b.injective (X j) = 0
  rw [killCompl, aeval_X, dite_eq_right hj]

private lemma blockQuotient_ker (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) :
    RingHom.ker (blockQuotient k b).toRingHom =
      Ideal.span (X '' (Set.range b)ᶜ : Set (MvPolynomial (Fin (n + 1)) k)) := by
  apply le_antisymm
  · intro p hp
    rw [mem_ideal_span_X_image]
    intro a ha
    by_contra! h
    have hs : ↑a.support ⊆ Set.range b := fun j hj => by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hj) (h j hn)
    have hz : p.killCompl b.injective = 0 := hp
    have he : (p.killCompl b.injective).coeff (a.comapDomain b b.injective.injOn) = 0 :=
      congrArg (fun t : MvPolynomial (Fin (m + 1)) k =>
        t.coeff (a.comapDomain b b.injective.injOn)) hz
    rw [coeff_killCompl, Finsupp.mapDomain_comapDomain _ b.injective _ hs] at he
    exact (mem_support_iff.mp ha) he
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact blockQuotient_X_outside k b hj

private lemma blockQuotient_irrelevant (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) :
    HomogeneousIdeal.irrelevant (grading k m) ≤
      (HomogeneousIdeal.irrelevant (grading k n)).map (blockQuotient k b) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro d hd p hp
  obtain ⟨x, hx, rfl⟩ := blockQuotient_lift k b d hp
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hx)

private def blockMap (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) :
    Proj (grading k m) ⟶ Proj (grading k n) :=
  Proj.map (blockQuotient k b) (blockQuotient_irrelevant k b)

private lemma blockMap_closed (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) : IsClosedImmersion (blockMap k b) := by
  let q := blockQuotient k b
  let C := (Proj.affineOpenCover (grading k n)).openCover
  have hCover : ⨆ i : (Σ d : PNat, grading k n d), Proj.basicOpen (grading k n) (i.2 : _) = ⊤ := by
    simp_rw [← Proj.opensRange_awayι (grading k n) _ (Subtype.property _) (PNat.pos _)]
    exact C.iSup_opensRange
  apply IsZariskiLocalAtTarget.of_iSup_eq_top _ hCover
  intro i
  let s : MvPolynomial (Fin (n + 1)) k := i.2
  have hs : s ∈ grading k n i.1 := i.2.2
  have hd : 0 < (i.1 : ℕ) := i.1.2
  let es := Proj.basicOpenIsoSpec (grading k n) s hs hd
  let et := Proj.basicOpenIsoSpec (grading k m) (q s) (q.map_mem hs) hd
  have hsurj : Function.Surjective (Away.map q s) := by
    intro x
    obtain ⟨l, p, hp, rfl⟩ := Away.mk_surjective (grading k m) (q.map_mem hs) x
    obtain ⟨a, ha, hae⟩ := blockQuotient_lift k b (l • (i.1 : ℕ)) hp
    refine ⟨Away.mk _ hs l a ha, ?_⟩
    simp only [Away.map_mk]
    congr 1
  have hSpec : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map q s))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  change IsClosedImmersion (blockMap k b ∣_ Proj.basicOpen (grading k n) s)
  have hchart : (blockMap k b ∣_ Proj.basicOpen (grading k n) s) =
      et.hom ≫ Spec.map (CommRingCat.ofHom (Away.map q s)) ≫ es.inv := by
    apply (cancel_mono (Proj.basicOpen (grading k n) s).ι).mp
    rw [morphismRestrict_ι]
    apply (cancel_epi et.inv).mp
    change et.inv ≫ (Proj.basicOpen (grading k m) (q s)).ι ≫ Proj.map q _ =
      et.inv ≫ (et.hom ≫ Spec.map (CommRingCat.ofHom (Away.map q s)) ≫ es.inv) ≫
        (Proj.basicOpen (grading k n) s).ι
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Proj.awayι, Category.assoc] using
      Proj.awayι_comp_map q (blockQuotient_irrelevant k b) hd s hs
  rw [hchart]
  exact IsClosedImmersion.comp et.hom _

private lemma blockMap_structure (k : Type u) [Field k] {m n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) :
    blockMap k b ≫ (polynomialModel k n).hom = (polynomialModel k m).hom := by
  open Specs.SchemeFoundations.ProjAffineBaseChange in
  change Proj.map (blockQuotient k b) (blockQuotient_irrelevant k b) ≫
    structureMap (grading k n) = structureMap (grading k m)
  open Specs.SchemeFoundations.ProjAffineBaseChange in
  rw [structureMap, structureMap, ← Category.assoc, map_toSpecZero, Category.assoc,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact killCompl_C b.injective a

theorem coordinateBlock : CoordinateBlockStatement.{u} := by
  intro k _ m n b
  exact ⟨blockQuotient k b, blockQuotient_irrelevant k b,
    fun p => ⟨rename b p, killCompl_rename_app b.injective p⟩,
    blockQuotient_X k b, blockQuotient_ker k b, blockMap_closed k b, blockMap_structure k b⟩

private lemma coordinates_cover (k : Type u) [Field k] (n : ℕ) :
    (⨆ j : Fin (n + 1), Proj.basicOpen (grading k n) (X j)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro d hd p hp
  change p ∈ idealOfVars (Fin (n + 1)) k
  rw [← pow_one (idealOfVars (Fin (n + 1)) k), mem_pow_idealOfVars_iff]
  intro a ha
  have h := (show p.IsHomogeneous d from hp) (mem_support_iff.mp ha)
  change Finsupp.weight (fun _ => 1) a = d at h
  rw [Finsupp.degree_eq_weight_one, h]
  exact hd

private lemma blockMap_disjoint (k : Type u) [Field k] {m l n : ℕ}
    (b : Fin (m + 1) ↪ Fin (n + 1)) (c : Fin (l + 1) ↪ Fin (n + 1))
    (h : Disjoint (Set.range b) (Set.range c)) :
    Disjoint (Set.range (blockMap k b)) (Set.range (blockMap k c)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : x ∈ ⨆ j, Proj.basicOpen (grading k m) (X j) :=
    coordinates_cover k m ▸ Opens.mem_top x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  have him : blockMap k b x ∈ Proj.basicOpen (grading k n) (X (b j)) := by
    change x ∈ Proj.map (blockQuotient k b) (blockQuotient_irrelevant k b) ⁻¹ᵁ
      Proj.basicOpen (grading k n) (X (b j))
    rw [Proj.map_preimage_basicOpen, blockQuotient_X]
    exact hj
  have hout : b j ∉ Set.range c := fun hc => Set.disjoint_left.mp h ⟨j, rfl⟩ hc
  rw [← hy] at him
  change y ∈ Proj.map (blockQuotient k c) (blockQuotient_irrelevant k c) ⁻¹ᵁ
    Proj.basicOpen (grading k n) (X (b j)) at him
  rw [Proj.map_preimage_basicOpen, blockQuotient_X_outside k c hout, Proj.basicOpen_zero] at him
  exact him

private lemma compactSpace_of_projective {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (h : ClassicalProjectiveMorphisms.ClassicallyProjective f) :
    CompactSpace X := by
  obtain ⟨n, j, hj, _⟩ := h
  obtain ⟨e⟩ := RelativeProjectiveSpace.projectiveSpecialization (CommRingCat.of k) n
  let E : (RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) n).left ≅ Proj (grading k n) :=
    (Over.forget _).mapIso e
  have hcov : ⋃ j : Fin (n + 1), (Proj.basicOpen (grading k n) (MvPolynomial.X j) :
      Set (Proj (grading k n))) = Set.univ := by
    rw [← Opens.coe_iSup, coordinates_cover, Opens.coe_top]
  have : CompactSpace (Proj (grading k n)) := ⟨hcov ▸ isCompact_iUnion fun i =>
    (Proj.isAffineOpen_basicOpen (grading k n) (MvPolynomial.X i)
      (isHomogeneous_X k i) Nat.zero_lt_one).isCompact⟩
  have hj' : IsClosedImmersion (j ≫ E.hom) :=
    @IsClosedImmersion.comp _ _ _ j E.hom hj inferInstance
  exact hj'.isClosedEmbedding.compactSpace

theorem projectiveComponents : ProjectiveComponentsStatement.{u} := by
  intro k _ _ X f _ hf hdim
  have : CompactSpace X := compactSpace_of_projective f hf
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := ⟨⟩
  refine ⟨finiteComponents X, ?_⟩
  obtain ⟨U, hU, hp, hs, hc⟩ := smoothComponents f hdim
  refine ⟨U, hU, hp, fun C => ⟨hs C, ?_⟩, hc⟩
  obtain ⟨n, j, hj, he⟩ := hf
  have : IsClosedImmersion (U C).ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hp.closed C)
  exact ⟨n, (U C).ι ≫ j, inferInstance, by rw [Category.assoc, he]⟩


set_option maxHeartbeats 1200000 in
/-- Each target open excludes the images of all summands except the selected
one. The open indexed by `none` excludes every image. -/
private theorem closedImmersion_sigmaDesc {ι : Type u} [Finite ι]
    {X : ι → Scheme.{u}} {Y : Scheme.{u}} (j : ∀ i, X i ⟶ Y)
    (hj : ∀ i, IsClosedImmersion (j i))
    (hd : Pairwise fun i i' => Disjoint (Set.range (j i)) (Set.range (j i'))) :
    IsClosedImmersion (Sigma.desc j) := by
  classical
  let g := Sigma.desc j
  let V (o : Option ι) : Y.Opens :=
    ⟨(⋃ i : {i : ι // some i ≠ o}, Set.range (j i.1))ᶜ,
      (isClosed_iUnion_of_finite fun (i : {i : ι // some i ≠ o}) =>
        (hj i.1).isClosedEmbedding.isClosed_range).isOpen_compl⟩
  have memV (y : Y) (o : Option ι) :
      y ∈ V o ↔ ∀ i : ι, some i ≠ o → y ∉ Set.range (j i) := by
    change y ∉ (⋃ i : {i : ι // some i ≠ o}, Set.range (j i.1)) ↔ _
    simp
  have hv : ⨆ o, V o = ⊤ := by
    apply top_unique
    intro y _
    apply Opens.mem_iSup.mpr
    by_cases h : ∃ i, y ∈ Set.range (j i)
    · obtain ⟨i, hi⟩ := h
      refine ⟨some i, (memV _ _).mpr fun i' hne hi' => ?_⟩
      exact Set.disjoint_left.mp (hd (fun he => hne (congrArg some he))) hi' hi
    · exact ⟨none, (memV _ _).mpr fun i _ hi => h ⟨i, hi⟩⟩
  have gι (i : ι) (x : X i) : g (Sigma.ι X i x) = j i x := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) V hv
  intro o
  cases o with
  | none =>
    have : IsEmpty (g ⁻¹ᵁ V none).toScheme := ⟨fun x => by
      obtain ⟨i, y, hy⟩ := (sigmaOpenCover X).exists_eq x.1
      have h := (memV (g x.1) none).mp x.2 i (by simp)
      exact h ⟨y, (gι i y).symm.trans (congrArg g hy)⟩⟩
    exact (inferInstance : IsClosedImmersion (g ∣_ V none))
  | some i =>
    let U := V (some i)
    have hr : Set.range (Sigma.ι X i) = Set.range (g ⁻¹ᵁ U).ι := by
      rw [Scheme.Opens.range_ι]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        change g (Sigma.ι X i y) ∈ U
        rw [gι]
        exact (memV _ _).mpr fun j' hne hy =>
          Set.disjoint_left.mp (hd (fun he => hne (congrArg some he))) hy ⟨y, rfl⟩
      · intro hx
        obtain ⟨j', y, hy⟩ := (sigmaOpenCover X).exists_eq x
        have he : some j' = some i := by
          by_contra hne
          exact (memV (g x) _).mp hx j' hne
            ⟨y, (gι j' y).symm.trans (congrArg g hy)⟩
        cases Option.some.inj he
        exact ⟨y, hy⟩
    let e := IsOpenImmersion.isoOfRangeEq (Sigma.ι X i) (g ⁻¹ᵁ U).ι hr
    have hcomp : (e.hom ≫ (g ∣_ U)) ≫ U.ι = j i := by
      rw [Category.assoc, morphismRestrict_ι, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
        Sigma.ι_comp_desc]
    have : IsClosedImmersion ((e.hom ≫ (g ∣_ U)) ≫ U.ι) := hcomp ▸ hj i
    have : IsClosedImmersion (e.hom ≫ (g ∣_ U)) := IsClosedImmersion.of_comp _ U.ι
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e.hom
      (g ∣_ U)).mp ‹IsClosedImmersion (e.hom ≫ (g ∣_ U))›

set_option maxHeartbeats 800000 in
theorem coproductEmbedding : CoproductEmbeddingStatement.{u} := by
  intro k _ ι _ _ X f n e he hbase
  let I := Σ i, Fin (n i + 1)
  have hcard : Fintype.card I = ∑ i, (n i + 1) := by simp [I]
  have hpos : 0 < Fintype.card I := by
    have : Nonempty I := ⟨⟨Classical.choice ‹Nonempty ι›, 0⟩⟩
    exact Fintype.card_pos
  let N := Fintype.card I - 1
  have hN : N + 1 = Fintype.card I := by omega
  let E : I ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN.symm
  let b (i : ι) : Fin (n i + 1) ↪ Fin (N + 1) :=
    ⟨fun j => E ⟨i, j⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (E.injective h)).2⟩
  have hb : Pairwise fun i j => Disjoint (Set.range (b i)) (Set.range (b j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨a', ha⟩
    exact hij (congrArg Sigma.fst (E.injective ha)).symm
  let p (m : ℕ) := (RelativeProjectiveSpace.projectiveSpecialization (CommRingCat.of k) m).some
  let P (m : ℕ) : (projectiveSpace (Spec (.of k)) m).left ≅
      (polynomialModel k m).left := (Over.forget (Spec (.of k))).mapIso (p m)
  let j (i : ι) : X i ⟶ (polynomialModel k N).left :=
    e i ≫ (P (n i)).hom ≫ blockMap k (b i)
  have hj (i : ι) : IsClosedImmersion (j i) := by
    exact @IsClosedImmersion.comp _ _ _ (e i) _ (he i)
      (@IsClosedImmersion.comp _ _ _ (P (n i)).hom (blockMap k (b i))
        inferInstance (blockMap_closed k (b i)))
  have hd : Pairwise fun i j' => Disjoint (Set.range (j i)) (Set.range (j j')) := by
    intro i i' hne
    apply (blockMap_disjoint k (b i) (b i') (hb hne)).mono
    · rintro _ ⟨x, rfl⟩
      exact ⟨(P (n i)).hom (e i x), rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(P (n i')).hom (e i' x), rfl⟩
  have := closedImmersion_sigmaDesc j hj hd
  refine ⟨N, hN.trans hcard, Sigma.desc j ≫ (P N).inv, inferInstance, ?_⟩
  apply Sigma.hom_ext
  intro i
  have hP (d : ℕ) : (P d).hom ≫ (polynomialModel k d).hom =
      (projectiveSpace (Spec (.of k)) d).hom := Over.w (p d).hom
  have hPinv : (P N).inv ≫ (projectiveSpace (Spec (.of k)) N).hom =
      (polynomialModel k N).hom := Over.w (p N).inv
  rw [Category.assoc (Sigma.desc j), hPinv, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
  change (e i ≫ (P (n i)).hom ≫ blockMap k (b i)) ≫ (polynomialModel k N).hom = f i
  erw [Category.assoc, Category.assoc, blockMap_structure, hP, hbase]

open private openCoproduct from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents

theorem coproductSurface : CoproductSurfaceStatement.{u} := by
  classical
  intro k _ _ ι _ X f hs hp hi hd
  let U : ι → (∐ X).Opens := fun i => (Sigma.ι X i).opensRange
  let e (i : ι) : X i ≅ (U i).toScheme := (Sigma.ι X i).isoOpensRange
  have hc : ⨆ i, U i = ⊤ := (sigmaOpenCover X).iSup_opensRange
  have hdisj : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j hij => disjoint_opensRange_sigmaι X i j hij
  refine ⟨?_, ?_, ⟨hc, hdisj, ?_, ?_, ?_⟩, openCoproduct U (Sigma.desc f) hc hdisj, ?_⟩
  · have : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{u})
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Smooth.{u})
      (f := Sigma.desc f) (sigmaOpenCover X)).mpr
    intro i
    change ι at i
    change Smooth (Sigma.ι X i ≫ Sigma.desc f)
    rw [Sigma.ι_comp_desc]
    exact hs i
  · cases isEmpty_or_nonempty ι with
    | inl h =>
      have : IsEmpty (∐ X : Scheme) :=
        ⟨fun x => h.false ((sigmaMk X).symm x).1⟩
      let h₀ := (isInitial_iff_isEmpty.mpr ‹IsEmpty (∐ X : Scheme)›).some
      let j : (∐ X) ⟶ (projectiveSpace (Spec (.of k)) 0).left := h₀.to _
      exact ⟨0, j, inferInstance, h₀.hom_ext _ _⟩
    | inr h =>
      let := Fintype.ofFinite ι
      choose n j hj hf using hp
      obtain ⟨N, _, J, hJ, hF⟩ := coproductEmbedding f n j hj hf
      exact ⟨N, J, hJ, hF⟩
  · intro i
    change IsClosed (Set.range (Sigma.ι X i))
    have hEq : Set.range (sigmaMk X ∘ Sigma.mk i) = Set.range (Sigma.ι X i) := by
      congr 1
      exact funext (sigmaMk_mk X i)
    rw [← hEq]
    rw [Set.range_comp]
    exact (sigmaMk X).isClosedMap _ isClosed_range_sigmaMk
  · intro i
    have := hi i
    exact IsIntegral.of_isIso (e i).hom
  · intro i
    have : Smooth (f i) := hs i
    have : JacobsonSpace (X i) := LocallyOfFiniteType.jacobsonSpace (f i)
    have : Infinite (X i) := by
      by_contra h
      have : Finite (X i) := not_infinite_iff_finite.mp h
      have hz := topologicalKrullDim_zero_of_discreteTopology (X i)
      rw [hd i] at hz
      exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) hz
    exact Infinite.of_injective (e i).schemeIsoToHomeo (e i).schemeIsoToHomeo.injective
  · intro i
    refine ⟨e i, Scheme.Hom.isoOpensRange_hom_ι _, ?_⟩
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, Sigma.ι_comp_desc]

theorem coproductBlowups : CoproductBlowupsStatement.{u} := by
  intro k _ _ ι _ X f hs hp hi hd
  have hU := (coproductSurface f hs hp hi hd).2.2.1
  refine ⟨?_, fun s => pointBlowupSequence s _ (Sigma.desc f) hU⟩
  intro p h
  have hstep := pointBlowupComponents _ hU p h
  exact ⟨hstep, openCoproduct _ _ hstep.partition.cover hstep.partition.disjoint⟩

end

end SchemeFoundations.ProjectiveSurfaceComponents
