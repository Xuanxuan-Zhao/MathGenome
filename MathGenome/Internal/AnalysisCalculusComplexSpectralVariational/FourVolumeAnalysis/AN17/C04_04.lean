import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeUnique
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeProduct
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_04

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Set
open Specs.FourVolumeAnalysis.AN17.Brouwer (finiteRules finiteAdmissible)
universe u v

private def chartFD (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : X ≃L[ℝ] E (Module.finrank ℝ X) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

section
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (S : X ≃L[ℝ] Y) {U : Set X}

omit [FiniteDimensional ℝ Y] in
private lemma boundedImage (hb : Bornology.IsBounded U) : Bornology.IsBounded (S '' U) :=
  (hb.isCompact_closure.image S.continuous).isBounded.subset (image_mono subset_closure)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private lemma liftContinuous {T : Type} [TopologicalSpace T] {I : Set T}
    {H : T × X → X} (hc : ContinuousOn H (I ×ˢ closure U)) :
    ContinuousOn (fun p : T × Y => S (H (p.1, S.symm p.2))) (I ×ˢ closure (S '' U)) := by
  have h : S '' closure U = closure (S '' U) := S.toHomeomorph.image_closure U
  rw [← h]
  apply S.continuous.comp_continuousOn
  apply hc.comp (f := fun p : T × Y => (p.1, S.symm p.2))
    (continuous_fst.prodMk (S.symm.continuous.comp continuous_snd)).continuousOn
  rintro ⟨t,z⟩ ⟨ht,x,hx,hz⟩
  exact ⟨ht,by simpa [← show S x = z from hz] using hx⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private lemma liftAvoid {F : X → X} {y : X} (ha : y ∉ F '' frontier U) :
    S y ∉ (S ∘ F ∘ S.symm) '' frontier (S '' U) := by
  have h : S '' frontier U = frontier (S '' U) := S.toHomeomorph.image_frontier U
  rw [← h]
  rintro ⟨_,⟨x,hx,rfl⟩,he⟩
  exact ha ⟨x,hx,by simpa using S.injective he⟩

omit [FiniteDimensional ℝ Y] in
private lemma liftAdm {F : X → X} {y : X} (ha : finiteAdmissible F U y) :
    finiteAdmissible (S ∘ F ∘ S.symm) (S '' U) (S y) := by
  refine ⟨S.toHomeomorph.isOpenMap _ ha.1, boundedImage S ha.2.1, ?_, liftAvoid S ha.2.2.2⟩
  have h : S '' closure U = closure (S '' U) := S.toHomeomorph.image_closure U
  rw [← h]
  apply S.continuous.comp_continuousOn
  apply ha.2.2.1.comp S.symm.continuous.continuousOn
  rintro _ ⟨x,hx,rfl⟩
  simpa using hx

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private lemma liftCover {ι : Type} {V : ι → Set X} {F : X → X} {y : X}
    (hc : ∀ x ∈ closure U, F x = y → ∃ i, x ∈ V i) :
    ∀ z ∈ closure (S '' U), (S ∘ F ∘ S.symm) z = S y → ∃ i, z ∈ S '' V i := by
  have h : S '' closure U = closure (S '' U) := S.toHomeomorph.image_closure U
  rw [← h]
  rintro _ ⟨x,hx,rfl⟩ he
  obtain ⟨i,hi⟩ := hc x hx (by simpa using S.injective he)
  exact ⟨i,x,hi,rfl⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private lemma liftDisjoint {ι : Type} {V : ι → Set X}
    (hd : Pairwise (fun i j => Disjoint (V i) (V j))) :
    Pairwise (fun i j => Disjoint (S '' V i) (S '' V j)) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
  exact disjoint_left.mp (hd hij) hx (S.injective he ▸ hz)
end

theorem finiteDegree_coordinates :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : ℕ} (S : X ≃L[ℝ] E n) {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → finiteDegree F U y =
      degree (S ∘ F ∘ S.symm) (S '' U) (S y) := by
  intro X _ _ _ n S F U y h
  exact finiteDegree_eq S h.1 h.2.1 h.2.2.1 h.2.2.2

theorem finiteDegree_id :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {y : X}, IsOpen U → Bornology.IsBounded U →
    y ∈ U → finiteDegree id U y = 1 := by
  intro X _ _ _ U y ho hb hy
  let S := chartFD X
  have he : S ∘ id ∘ S.symm = id := by funext x; simp
  change degree (S ∘ id ∘ S.symm) (S '' U) (S y) = 1
  rw [he]
  exact degree_id (S.toHomeomorph.isOpenMap _ ho) (boundedImage S hb) (mem_image_of_mem S hy)

theorem finiteDegree_empty :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (F : X → X) (y : X), finiteDegree F ∅ y = 0 := by
  intro X _ _ _ F y
  simp [finiteDegree, degree_conventions.2.1]

theorem finiteDegree_exists :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → finiteDegree F U y ≠ 0 → ∃ x ∈ U, F x = y := by
  intro X _ _ _ F U y hf hn
  let S := chartFD X
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := degree_exists
    (admissible_coordinates S hf.1 hf.2.1 hf.2.2.1 hf.2.2.2) hn
  exact ⟨x,hx,by simpa using S.injective he⟩

theorem finiteDegree_homotopy :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} (H : ℝ × X → X) (y : ℝ → X),
    IsOpen U → Bornology.IsBounded U →
    ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U) → ContinuousOn y (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, y t ∉ (fun x => H (t,x)) '' frontier U) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      finiteDegree (fun x => H (s,x)) U (y s) = finiteDegree (fun x => H (t,x)) U (y t) := by
  intro X _ _ _ U H y ho hb hH hy ha s hs t ht
  let S := chartFD X
  exact degree_homotopy (fun p => S (H (p.1,S.symm p.2))) (S ∘ y)
    (S.toHomeomorph.isOpenMap _ ho) (boundedImage S hb) (liftContinuous S hH)
    (S.continuous.comp_continuousOn hy) (fun r hr => liftAvoid S (ha r hr)) s hs t ht

theorem finiteDegree_additive :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → ∀ {ι : Type} [Fintype ι] (V : ι → Set X),
    (∀ i, IsOpen (V i)) → (∀ i, V i ⊆ U) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ closure U, F x = y → x ∈ ⋃ i, V i) →
    (∀ i, finiteAdmissible F (V i) y) ∧ finiteDegree F U y = ∑ i, finiteDegree F (V i) y := by
  intro X _ _ _ F U y hf ι _ V ho hs hd hc
  let S := chartFD X
  obtain ⟨hv,he⟩ := degree_additive (admissible_coordinates S hf.1 hf.2.1 hf.2.2.1 hf.2.2.2)
    (fun i => S '' V i) (fun i => S.toHomeomorph.isOpenMap _ (ho i))
    (fun i => image_mono (hs i)) (liftDisjoint S hd)
    (fun z hz he => mem_iUnion.mpr (liftCover S (V := V)
      (fun x hx e => mem_iUnion.mp (hc x hx e)) z hz he))
  refine ⟨fun i => ⟨ho i,hf.2.1.subset (hs i),hf.2.2.1.mono (closure_mono (hs i)),?_⟩,he⟩
  rintro ⟨x,hx,hxy⟩
  have h : S '' frontier (V i) = frontier (S '' V i) := S.toHomeomorph.image_frontier _
  exact (hv i).2.2.2 ⟨S x,h ▸ mem_image_of_mem S hx,by simp [hxy]⟩

theorem finiteDegree_excision :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → ∀ {V}, IsOpen V → V ⊆ U →
    (∀ x ∈ closure U, F x = y → x ∈ V) →
    finiteAdmissible F V y ∧ finiteDegree F U y = finiteDegree F V y := by
  intro X _ _ _ F U y hf V ho hs hc
  have h := finiteDegree_additive hf (fun _ : Unit => V) (fun _ => ho) (fun _ => hs)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (fun x hx he => mem_iUnion.mpr ⟨(),hc x hx he⟩)
  exact ⟨h.1 (),by simpa using h.2⟩

theorem finiteDegree_product :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : X → X} {G : Y → Y} {U : Set X} {V : Set Y} {y : X} {z : Y},
    finiteAdmissible F U y → finiteAdmissible G V z →
    finiteAdmissible (Prod.map F G) (U ×ˢ V) (y,z) ∧
      finiteDegree (Prod.map F G) (U ×ˢ V) (y,z) =
        finiteDegree F U y * finiteDegree G V z := by
  intro X _ _ _ Y _ _ _ F G U V y z hf hg
  have hp : finiteAdmissible (Prod.map F G) (U ×ˢ V) (y,z) := by
    refine ⟨hf.1.prod hg.1,hf.2.1.prod hg.2.1,?_,?_⟩
    · rw [closure_prod_eq]
      exact hf.2.2.1.prodMap hg.2.2.1
    · rw [frontier_prod_eq]
      rintro ⟨⟨x,t⟩,hx,he⟩
      rcases hx with hx|hx
      · exact hg.2.2.2 ⟨t,hx.2,congrArg Prod.snd he⟩
      · exact hf.2.2.2 ⟨x,hx.1,congrArg Prod.fst he⟩
  refine ⟨hp,?_⟩
  let S := chartFD X
  let T := chartFD Y
  let R := chartFD (E (Module.finrank ℝ X) × E (Module.finrank ℝ Y))
  rw [finiteDegree_coordinates ((S.prodCongr T).trans R) hp]
  have h := (degree_product R
    (admissible_coordinates S hf.1 hf.2.1 hf.2.2.1 hf.2.2.2)
    (admissible_coordinates T hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)).2
  rw [prod_image_image_eq,image_image] at h
  exact h

theorem finiteDegree_unique :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (D : (X → X) → Set X → X → ℤ), finiteRules D →
    ∀ {F : X → X} {U : Set X} {y : X},
      finiteAdmissible F U y → D F U y = finiteDegree F U y := by
  intro X _ _ _ D hd F U y hf
  let S := chartFD X
  let A := E (Module.finrank ℝ X)
  let D' := fun (G : A → A) (W : Set A) (z : A) =>
    D (S.symm ∘ G ∘ S) (S.symm '' W) (S.symm z)
  have hr : Specs.FourVolumeAnalysis.AN17.Brouwer.localRules D' := by
    refine ⟨?_,?_,?_,?_⟩
    · intro W z ho hb hz
      have he : S.symm ∘ id ∘ S = id := by funext x; simp
      unfold D'
      rw [he]
      exact hd.1 _ _ (S.symm.toHomeomorph.isOpenMap _ ho) (boundedImage S.symm hb)
        (mem_image_of_mem S.symm hz)
    · intro W ho hb H z hc hz ha
      apply hd.2.1 _ (S.symm.toHomeomorph.isOpenMap _ ho) (boundedImage S.symm hb)
        (fun t => S.symm ∘ H t ∘ S) (S.symm ∘ z)
        (liftContinuous S.symm hc) (S.symm.continuous.comp hz)
      intro t x hx he
      have hav : z t ∉ H t '' frontier W := by
        rintro ⟨w,hw,he'⟩
        exact ha t w hw he'
      exact liftAvoid S.symm hav ⟨x,hx,he⟩
    · intro G W z hg k V ho hs hp hc
      exact hd.2.2.1 _ _ _ (liftAdm S.symm (F := G) (U := W) (y := z) hg)
        k (fun i => S.symm '' V i) (fun i => S.symm.toHomeomorph.isOpenMap _ (ho i))
        (fun i => image_mono (hs i)) (liftDisjoint S.symm hp) (liftCover S.symm hc)
    · intro G z
      simp only [D',image_empty]
      exact hd.2.2.2 _ _
  have h := degree_unique D' hr (admissible_coordinates S hf.1 hf.2.1 hf.2.2.1 hf.2.2.2)
  have hF : S.symm ∘ (S ∘ F ∘ S.symm) ∘ S = F := by funext x; simp
  have hU : S.symm '' (S '' U) = U := by rw [image_image]; simp
  unfold D' at h
  rw [hF,hU,S.symm_apply_apply] at h
  exact h

end FourVolumeAnalysis.AN17.Brouwer
