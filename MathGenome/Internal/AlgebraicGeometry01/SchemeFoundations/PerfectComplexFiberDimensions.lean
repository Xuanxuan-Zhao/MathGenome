import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PerfectComplexFiberDimensions
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeFoundations.PerfectComplex

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

@[reassoc (attr := simp)]
lemma cycleComparison_i (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    cycleComparison f S ≫ (S.map (extend f)).iCycles = (extend f).map S.iCycles :=
  ShortComplex.liftCycles_i _ _ _

private noncomputable def mappedHomologyCokernel (f : A →+* B)
    (S : ShortComplex (ModuleCat.{u} A)) :=
  CokernelCofork.mapIsColimit _ S.homologyIsCokernel (extend f)

@[reassoc (attr := simp)]
lemma comparison_π (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    (extend f).map S.homologyπ ≫ comparison f S =
      cycleComparison f S ≫ (S.map (extend f)).homologyπ := by
  exact Cofork.IsColimit.π_desc (mappedHomologyCokernel f S)

private lemma epi_map_homologyπ (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    Epi ((extend f).map S.homologyπ) :=
  epi_of_isColimit_cofork (mappedHomologyCokernel f S)

private lemma cycleComparison_comp (f : A →+* B) (g : B →+* C)
    (S : ShortComplex (ModuleCat.{u} A)) :
    let e : extend (g.comp f) ≅ extend f ⋙ extend g := ModuleCat.extendScalarsComp f g
    cycleComparison (g.comp f) S ≫ ShortComplex.cyclesMap (S.mapNatTrans e.hom) =
      e.hom.app S.cycles ≫ (extend g).map (cycleComparison f S) ≫
        cycleComparison g (S.map (extend f)) := by
  let e : extend (g.comp f) ≅ extend f ⋙ extend g := ModuleCat.extendScalarsComp f g
  change cycleComparison (g.comp f) S ≫ ShortComplex.cyclesMap (S.mapNatTrans e.hom) =
    e.hom.app S.cycles ≫ (extend g).map (cycleComparison f S) ≫
      cycleComparison g (S.map (extend f))
  rw [← cancel_mono (S.map (extend f ⋙ extend g)).iCycles, Category.assoc,
    ShortComplex.cyclesMap_i, cycleComparison_i_assoc]
  change (extend (g.comp f)).map S.iCycles ≫ e.hom.app S.X₂ =
    (e.hom.app S.cycles ≫ (extend g).map (cycleComparison f S) ≫
      cycleComparison g (S.map (extend f))) ≫ ((S.map (extend f)).map (extend g)).iCycles
  simp only [Category.assoc, cycleComparison_i, ← Functor.map_comp]
  exact (ModuleCat.extendScalarsComp f g).hom.naturality S.iCycles

theorem cohomology_baseChange_comp : Specs.CohomologyBaseChangeComposition.{u} := by
  intro A B C _ _ _ f g K i
  let S := K.sc i
  let e : extend (g.comp f) ≅ extend f ⋙ extend g := ModuleCat.extendScalarsComp f g
  change comparison (g.comp f) S ≫ ShortComplex.homologyMap (S.mapNatTrans e.hom) =
    e.hom.app S.homology ≫ (extend g).map (comparison f S) ≫
      comparison g (S.map (extend f))
  have := epi_map_homologyπ (g.comp f) S
  rw [← cancel_epi ((extend (g.comp f)).map S.homologyπ), comparison_π_assoc,
    ShortComplex.homologyπ_naturality, ← Category.assoc, cycleComparison_comp,
    Category.assoc, Category.assoc, e.hom.naturality_assoc]
  change e.hom.app S.cycles ≫ (extend g).map (cycleComparison f S) ≫
    cycleComparison g (S.map (extend f)) ≫ ((S.map (extend f)).map (extend g)).homologyπ =
    e.hom.app S.cycles ≫ (extend g).map ((extend f).map S.homologyπ) ≫
    (extend g).map (comparison f S) ≫ comparison g (S.map (extend f))
  rw [← Functor.map_comp_assoc, comparison_π, Functor.map_comp, Category.assoc, comparison_π]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

private lemma extend_additive (f : A →+* B) : (extend f).Additive :=
  (extend f).additive_of_preservesBinaryBiproducts

private lemma isIso_comparison_of_isIso_cycles (f : A →+* B)
    (S : ShortComplex (ModuleCat.{u} A)) [IsIso (cycleComparison f S)] :
    IsIso (comparison f S) := by
  let T := S.map (extend f)
  have bound : T.toCycles ≫ inv (cycleComparison f S) ≫ (extend f).map S.homologyπ = 0 := by
    rw [← toCycles_cycleComparison f S, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Functor.map_comp, ShortComplex.toCycles_comp_homologyπ, Functor.map_zero]
  let d := T.descHomology (inv (cycleComparison f S) ≫ (extend f).map S.homologyπ) bound
  have := epi_map_homologyπ f S
  refine ⟨⟨d, ?_, ?_⟩⟩
  · rw [← cancel_epi ((extend f).map S.homologyπ), comparison_π_assoc]
    change cycleComparison f S ≫ T.homologyπ ≫ d = _
    rw [ShortComplex.π_descHomology, IsIso.hom_inv_id_assoc]
    simp
  · rw [← cancel_epi T.homologyπ]
    change T.homologyπ ≫ d ≫ comparison f S = _
    rw [ShortComplex.π_descHomology_assoc, Category.assoc, comparison_π]
    simp [T]

private lemma cycles_of_zero_differential (f : A →+* B)
    (S : ShortComplex (ModuleCat.{u} A)) (h : S.g = 0) [Projective S.X₂] :
    Projective S.cycles ∧ IsSplitMono S.iCycles ∧ IsIso (cycleComparison f S) := by
  have : IsIso S.iCycles := S.leftHomologyData.isIso_i h
  have h' : (S.map (extend f)).g = 0 := by
    change (extend f).map S.g = 0
    rw [h, Functor.map_zero]
  have : IsIso (S.map (extend f)).iCycles := (S.map (extend f)).leftHomologyData.isIso_i h'
  refine ⟨Projective.of_iso (asIso S.iCycles).symm inferInstance, inferInstance, ?_⟩
  have : IsIso (cycleComparison f S ≫ (S.map (extend f)).iCycles) := by
    rw [cycleComparison_i]
    infer_instance
  exact IsIso.of_isIso_comp_right (cycleComparison f S) (S.map (extend f)).iCycles

private lemma mappedCycles_zero (f : A →+* B) (S : ShortComplex (ModuleCat.{u} A)) :
    (extend f).map S.iCycles ≫ (S.map (extend f)).g = 0 := by
  change _ ≫ (extend f).map S.g = 0
  rw [← Functor.map_comp, S.iCycles_g, Functor.map_zero]

private lemma isIso_cycleComparison_of_isLimit (f : A →+* B)
    (S : ShortComplex (ModuleCat.{u} A))
    (h : IsLimit (KernelFork.ofι ((extend f).map S.iCycles) (mappedCycles_zero f S))) :
    IsIso (cycleComparison f S) := by
  let T := S.map (extend f)
  have he : cycleComparison f S = (T.isoCyclesOfIsLimit h).hom := by
    rw [← cancel_mono T.iCycles]
    exact (cycleComparison_i f S).trans (T.isoCyclesOfIsLimit_hom_iCycles h).symm
  rw [he]
  infer_instance

private lemma cycles_of_next_projective (f : A →+* B) (S T : ShortComplex (ModuleCat.{u} A))
    (h : Arrow.mk S.g = Arrow.mk T.f) [Projective S.X₂] [Projective T.cycles]
    [Projective T.homology] [IsSplitMono T.iCycles] :
    Projective S.cycles ∧ IsSplitMono S.iCycles ∧ IsIso (cycleComparison f S) := by
  rcases S with @⟨X₁, X₂, X₃, d, e, hS⟩
  rcases T with @⟨Y₁, Y₂, Y₃, e', g, hT⟩
  cases h
  let S := ShortComplex.mk _ _ hS
  let T := ShortComplex.mk _ _ hT
  -- The next boundary module is the kernel of the quotient to homology.
  let boundarySequence := ShortComplex.mk (kernel.ι T.homologyπ) T.homologyπ (kernel.condition _)
  let boundarySplit : boundarySequence.Splitting := ShortComplex.ShortExact.splittingOfProjective
    { exact := ShortComplex.exact_kernel _, mono_f := inferInstance, epi_g := inferInstance }
  have : Projective (kernel T.homologyπ) :=
    (show Retract (kernel T.homologyπ) T.cycles from ⟨boundarySequence.f, boundarySplit.r, boundarySplit.f_r⟩).projective
  let q := kernel.lift T.homologyπ T.toCycles T.toCycles_comp_homologyπ
  have qEpi : Epi q :=
    ((ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ).exact_iff_epi_kernel_lift).mp
      (ShortComplex.exact_of_g_is_cokernel _ T.homologyIsCokernel)
  let j := kernel.ι T.homologyπ ≫ T.iCycles
  have jMono : Mono j := inferInstanceAs (Mono (kernel.ι T.homologyπ ≫ T.iCycles))
  have factor : S.g = q ≫ j := by simp [S, T, q, j]
  have w : S.iCycles ≫ q = 0 := by
    rw [← cancel_mono j, Category.assoc, ← factor, ShortComplex.iCycles_g, zero_comp]
  let cycleSequence := ShortComplex.mk S.iCycles q w
  have cycleKernel : IsLimit (KernelFork.ofι S.iCycles w) := by
    apply Fork.IsLimit.mk _ (fun c => S.liftCycles c.ι (by
      rw [factor, ← Category.assoc, c.condition, comp_zero, zero_comp]))
    · intro c
      apply ShortComplex.liftCycles_i
    · intro c m hm
      rw [← cancel_mono S.iCycles, ShortComplex.liftCycles_i]
      exact hm
  let cycleSplit : cycleSequence.Splitting := ShortComplex.ShortExact.splittingOfProjective
    { exact := ShortComplex.exact_of_f_is_kernel _ cycleKernel, mono_f := inferInstance, epi_g := qEpi }
  have : (extend f).Additive := extend_additive f
  have : IsSplitMono ((extend f).map (kernel.ι T.homologyπ)) :=
    (boundarySplit.map (extend f)).isSplitMono_f
  have : IsSplitMono ((extend f).map T.iCycles) :=
    ⟨⟨(extend f).map (retraction T.iCycles), by
      rw [← Functor.map_comp, IsSplitMono.id]
      exact (extend f).map_id _⟩⟩
  have : Mono ((extend f).map j) := by
    change Mono ((extend f).map (kernel.ι T.homologyπ ≫ T.iCycles))
    rw [Functor.map_comp]
    infer_instance
  have mappedFactor : (S.map (extend f)).g = (extend f).map q ≫ (extend f).map j := by
    change (extend f).map S.g = _
    rw [← Functor.map_comp, factor]
  have preserved : IsLimit (KernelFork.ofι ((extend f).map S.iCycles) (mappedCycles_zero f S)) :=
    isKernelCompMono (cycleSplit.map (extend f)).fIsKernel ((extend f).map j) mappedFactor
  change Projective S.cycles ∧ IsSplitMono S.iCycles ∧ IsIso (cycleComparison f S)
  have retract : Retract S.cycles S.X₂ := ⟨cycleSequence.f, cycleSplit.r, cycleSplit.f_r⟩
  exact ⟨retract.projective, cycleSplit.isSplitMono_f,
    isIso_cycleComparison_of_isLimit f S preserved⟩

private lemma up_next (i : ℤ) : (ComplexShape.up ℤ).next i = i + 1 :=
  (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk i (i + 1) rfl)

private lemma up_prev_add_one (i : ℤ) : (ComplexShape.up ℤ).prev (i + 1) = i :=
  (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk i (i + 1) rfl)

lemma isIso_cohomology_comparison_of_projective (f : A →+* B) (K : Cochain A)
    (h : BoundedFiniteProjective K) (hH : ∀ i, Module.Projective A (K.homology i))
    (i : ℤ) : IsIso (comparison f (K.sc i)) := by
  have projectiveTerm (j : ℤ) : Projective (K.X j) := by
    have := (h.2 j).2
    infer_instance
  have projectiveHomology (j : ℤ) : Projective (K.homology j) := by
    have := hH j
    infer_instance
  obtain ⟨_, b, hb⟩ := h.1
  let P (j : ℤ) := Projective (K.cycles j) ∧ IsSplitMono (K.iCycles j) ∧
    IsIso (cycleComparison f (K.sc j))
  have high (j : ℤ) (hj : b ≤ j) : P j := by
    have zeroTarget : IsZero (K.X ((ComplexShape.up ℤ).next j)) := by
      apply hb _ ∘ Or.inr
      rw [up_next]
      omega
    have : Projective (K.sc j).X₂ := projectiveTerm j
    exact cycles_of_zero_differential f (K.sc j) (zeroTarget.eq_of_tgt _ _)
  have descend (j : ℤ) (hj : P j) : P (j - 1) := by
    obtain ⟨hc, hs, _⟩ := hj
    have edge : Arrow.mk (K.sc (j - 1)).g = Arrow.mk (K.sc j).f := by
      change Arrow.mk (K.d (j - 1) ((ComplexShape.up ℤ).next (j - 1))) =
        Arrow.mk (K.d ((ComplexShape.up ℤ).prev j) j)
      have hj' : j - 1 + 1 = j := by omega
      rw [up_next, hj', ← hj', up_prev_add_one, hj']
    have : Projective (K.sc (j - 1)).X₂ := projectiveTerm (j - 1)
    have : Projective (K.sc j).cycles := hc
    have : IsSplitMono (K.sc j).iCycles := hs
    have : Projective (K.sc j).homology := projectiveHomology j
    exact cycles_of_next_projective f (K.sc (j - 1)) (K.sc j) edge
  have result : P i := by
    if hi : i ≤ b then
      exact Int.leInductionDown (motive := fun j _ => P j) (high b le_rfl)
        (fun j _ => descend j) i hi
    else
      exact high i (by omega)
  have := result.2.2
  exact isIso_comparison_of_isIso_cycles f (K.sc i)

private lemma comparison_of_flat (f : A →+* B) (hf : f.Flat)
    (S : ShortComplex (ModuleCat.{u} A)) : IsIso (comparison f S) := by
  have : PreservesFiniteLimits (extend f) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have preserved : IsLimit (KernelFork.ofι ((extend f).map S.iCycles) (mappedCycles_zero f S)) :=
    KernelFork.mapIsLimit _ S.cyclesIsKernel (extend f)
  have := isIso_cycleComparison_of_isLimit f S preserved
  exact isIso_comparison_of_isIso_cycles f S

open scoped TensorProduct in
private lemma finite_extend (f : A →+* B) (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite B ((extend f).obj M) := by
  let : Algebra A B := f.toAlgebra
  change Module.Finite B (B ⊗[A] M)
  infer_instance

open scoped TensorProduct in
private lemma projective_extend (f : A →+* B) (M : ModuleCat.{u} A) [Module.Projective A M] :
    Module.Projective B ((extend f).obj M) := by
  let : Algebra A B := f.toAlgebra
  change Module.Projective B (B ⊗[A] M)
  infer_instance

private lemma boundedFiniteProjective_baseChange (f : A →+* B) (K : Cochain A)
    (h : BoundedFiniteProjective K) : BoundedFiniteProjective (baseChange f K) := by
  obtain ⟨a, b, hb⟩ := h.1
  refine ⟨⟨a, b, fun j hj => (extend f).map_isZero (hb j hj)⟩, fun j => ?_⟩
  obtain ⟨hf, hp⟩ := h.2 j
  exact ⟨finite_extend f (K.X j), projective_extend f (K.X j)⟩

private lemma finite_homology [IsNoetherianRing A] (S : ShortComplex (ModuleCat.{u} A))
    [Module.Finite A S.X₂] : Module.Finite A S.homology := by
  have : Module.Finite A S.cycles := Module.Finite.of_injective S.iCycles.hom
    ((ModuleCat.mono_iff_injective S.iCycles).mp inferInstance)
  exact Module.Finite.of_surjective S.homologyπ.hom
    ((ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance)

open scoped TensorProduct in
theorem affineOpen_cohomology_baseChange : Specs.AffineOpenCohomologyBaseChange.{u} := by
  intro A B C _ _ _ _ K h U hFree f hOpen hRange g i
  let : IsLocallyNoetherian (Spec (CommRingCat.of B)) :=
    isLocallyNoetherian_of_isOpenImmersion (Spec.map (CommRingCat.ofHom f))
  have : IsNoetherianRing B := (isLocallyNoetherian_Spec (R := CommRingCat.of B)).mp inferInstance
  have hflat : f.Flat := (Flat.SpecMap_iff (f := CommRingCat.ofHom f)).mp inferInstance
  have hB := boundedFiniteProjective_baseChange f K h
  apply isIso_cohomology_comparison_of_projective g (baseChange f K) hB _ i
  intro j
  have : Module.Finite B ((baseChange f K).sc j).X₂ := (hB.2 j).1
  have : Module.Finite B ((baseChange f K).homology j) := finite_homology ((baseChange f K).sc j)
  have := Module.finitePresentation_of_finite B ((baseChange f K).homology j)
  have := comparison_of_flat f hflat (K.sc j)
  let : Algebra A B := f.toAlgebra
  let e : B ⊗[A] (K.homology j) ≃ₗ[B] (baseChange f K).homology j :=
    (asIso (comparison f (K.sc j))).toLinearEquiv
  apply Module.freeLocus_eq_univ_iff.mp
  rw [← Module.freeLocus_congr e, Set.eq_univ_iff_forall]
  intro q
  apply Module.comap_freeLocus_le
  exact hFree j (hRange ⟨q, rfl⟩)

open Filter Module Submodule
open scoped TensorProduct Topology

private lemma fiber_finrank_eventually_le (M : ModuleCat.{u} A) [Module.Finite A M]
    (p : PrimeSpectrum A) :
    ∀ᶠ q in 𝓝 p, finrank q.asIdeal.ResidueField (q.asIdeal.Fiber M) ≤
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) := by
  classical
  let k := p.asIdeal.ResidueField
  let unitTensor := TensorProduct.mk A k M 1
  have spanAll : span k (Set.range unitTensor) = ⊤ := by
    rw [← Set.image_univ]
    change span k (TensorProduct.mk A k M 1 '' Set.univ) = ⊤
    rw [← Submodule.baseChange_span, Submodule.span_univ, Submodule.baseChange_top]
  let ι := Fin (finrank k (span k (Set.range unitTensor)))
  have hcard : Fintype.card ι = finrank k (k ⊗[A] M) := by
    change Fintype.card (Fin _) = _
    rw [Fintype.card_fin, spanAll, finrank_top]
  obtain ⟨v, hv, hvspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range unitTensor)
  choose m hm using hv
  let N : Submodule A M := span A (Set.range m)
  have hN : N.baseChange k = ⊤ := by
    change (span A (Set.range m)).baseChange k = ⊤
    rw [Submodule.baseChange_span, ← Set.range_comp, show unitTensor ∘ m = v from funext hm]
    exact hvspan.trans spanAll
  have quotientTop (q : PrimeSpectrum A) :
      Subsingleton (q.asIdeal.Fiber (M ⧸ N)) ↔ N.baseChange q.asIdeal.ResidueField = ⊤ := by
    let L := q.asIdeal.ResidueField
    let e : L ⊗[A] (M ⧸ N) ≃ₗ[L] (L ⊗[A] M) ⧸ N.baseChange L :=
      TensorProduct.AlgebraTensorModule.tensorQuotientEquiv L A L N
    exact e.toEquiv.subsingleton_congr.trans Submodule.Quotient.subsingleton_iff
  have outsideSupport (q : PrimeSpectrum A) :
      q ∉ Module.support A (M ⧸ N) ↔ N.baseChange q.asIdeal.ResidueField = ⊤ := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact quotientTop q
  have hn : (Module.support A (M ⧸ N))ᶜ ∈ 𝓝 p :=
    (Module.isClosed_support (R := A) (M := M ⧸ N)).isOpen_compl.mem_nhds
      ((outsideSupport p).mpr hN)
  filter_upwards [hn] with q hq
  let L := q.asIdeal.ResidueField
  let w : ι → L ⊗[A] M := (TensorProduct.mk A L M 1) ∘ m
  have htop : span L (Set.range w) = ⊤ := by
    rw [show Set.range w = TensorProduct.mk A L M 1 '' Set.range m from Set.range_comp _ _]
    rw [← Submodule.baseChange_span]
    exact (outsideSupport q).mp hq
  change finrank L (L ⊗[A] M) ≤ finrank k (k ⊗[A] M)
  have hw := finrank_range_le_card (R := L) w
  change finrank L (span L (Set.range w)) ≤ Fintype.card ι at hw
  rw [htop, finrank_top, hcard] at hw
  exact hw

private lemma finite_cokernel {X Y : ModuleCat.{u} A} (d : X ⟶ Y) [Module.Finite A Y] :
    Module.Finite A ↑(cokernel d : ModuleCat.{u} A) :=
  Module.Finite.of_surjective (cokernel.π d).hom
    ((ModuleCat.epi_iff_surjective (cokernel.π d)).mp inferInstance)

private lemma finrank_shortComplex {k : Type u} [Field k]
    (S : ShortComplex (ModuleCat.{u} k)) [Module.Finite k S.X₂] [Module.Finite k S.X₃] :
    finrank k S.homology + finrank k S.X₃ =
      finrank k ↑(cokernel S.f : ModuleCat.{u} k) + finrank k ↑(cokernel S.g : ModuleCat.{u} k) := by
  have h := Submodule.finrank_quotient_add_finrank S.moduleCatToCycles.range
  change finrank k (S.g.hom.ker ⧸ S.moduleCatToCycles.range) +
    finrank k S.moduleCatToCycles.range = _ at h
  have hH : finrank k S.homology = finrank k (S.g.hom.ker ⧸ S.moduleCatToCycles.range) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have hRange : finrank k (LinearMap.range S.moduleCatToCycles) = finrank k (LinearMap.range S.f.hom) := by
    have he : S.g.hom.ker.subtype.comp S.moduleCatToCycles = S.f.hom := rfl
    rw [← he, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
  have hf := Submodule.finrank_quotient_add_finrank (LinearMap.range S.f.hom)
  have hg := Submodule.finrank_quotient_add_finrank (LinearMap.range S.g.hom)
  have hF : finrank k ↑(cokernel S.f : ModuleCat.{u} k) = finrank k (S.X₂ ⧸ LinearMap.range S.f.hom) :=
    (ModuleCat.cokernelIsoRangeQuotient S.f).toLinearEquiv.finrank_eq
  have hG : finrank k ↑(cokernel S.g : ModuleCat.{u} k) = finrank k (S.X₃ ⧸ LinearMap.range S.g.hom) :=
    (ModuleCat.cokernelIsoRangeQuotient S.g).toLinearEquiv.finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker S.g.hom
  omega

private lemma finrank_extend_algebraMap [Algebra A B] (M : ModuleCat.{u} A) :
    finrank B ↑((extend (algebraMap A B)).obj M) = finrank B (B ⊗[A] M) := by
  exact congrArg (fun alg : Algebra A B =>
    letI := alg
    finrank B (B ⊗[A] M)) (toAlgebra_algebraMap (R := A) (S := B))

private lemma fiber_dim_formula (K : Cochain A) (hK : BoundedFiniteProjective K)
    (i : ℤ) (p : PrimeSpectrum A) :
    let S := K.sc i
    let k := p.asIdeal.ResidueField
    fiberDimension K i p + rankAtStalk S.X₃ p =
      finrank k (p.asIdeal.Fiber ↑(cokernel S.f : ModuleCat.{u} A)) + finrank k (p.asIdeal.Fiber ↑(cokernel S.g : ModuleCat.{u} A)) := by
  let S := K.sc i
  let k := p.asIdeal.ResidueField
  let f := algebraMap A k
  let T := S.map (extend f)
  have h₂ : Module.Finite A S.X₂ := (hK.2 i).1
  have h₃ : Module.Finite A S.X₃ := (hK.2 ((ComplexShape.up ℤ).next i)).1
  have : Module.Projective A S.X₃ := (hK.2 ((ComplexShape.up ℤ).next i)).2
  have : Module.Finite k T.X₂ := finite_extend f S.X₂
  have : Module.Finite k T.X₃ := finite_extend f S.X₃
  have e₁ : finrank k (p.asIdeal.Fiber ↑(cokernel S.f : ModuleCat.{u} A)) = finrank k ↑(cokernel T.f : ModuleCat.{u} k) := by
    change finrank k (k ⊗[A] ↑(cokernel S.f : ModuleCat.{u} A)) = _
    exact (finrank_extend_algebraMap (B := k) (cokernel S.f)).symm.trans
      (PreservesCokernel.iso (extend f) S.f).toLinearEquiv.finrank_eq
  have e₂ : finrank k (p.asIdeal.Fiber ↑(cokernel S.g : ModuleCat.{u} A)) = finrank k ↑(cokernel T.g : ModuleCat.{u} k) := by
    change finrank k (k ⊗[A] ↑(cokernel S.g : ModuleCat.{u} A)) = _
    exact (finrank_extend_algebraMap (B := k) (cokernel S.g)).symm.trans
      (PreservesCokernel.iso (extend f) S.g).toLinearEquiv.finrank_eq
  change finrank k T.homology + rankAtStalk S.X₃ p = _
  rw [e₁, e₂, Module.rankAtStalk_eq]
  change finrank k T.homology + finrank k (k ⊗[A] S.X₃) = _
  rw [← finrank_extend_algebraMap (B := k) S.X₃]
  exact finrank_shortComplex T

/-- The two fibre cokernel dimensions can only decrease near the given point,
while the fibre dimension of the third projective term is locally constant. -/
theorem fiberDimension_upperSemicontinuous : Specs.FiberDimensionUpperSemicontinuous.{u} := by
  intro A _ _ K hK i p r hr
  let S := K.sc i
  have h₂ : Module.Finite A S.X₂ := (hK.2 i).1
  have h₃ : Module.Finite A S.X₃ := (hK.2 ((ComplexShape.up ℤ).next i)).1
  have : Module.Projective A S.X₃ := (hK.2 ((ComplexShape.up ℤ).next i)).2
  have : Module.FinitePresentation A S.X₃ := Module.finitePresentation_of_finite A S.X₃
  have : Module.Finite A ↑(cokernel S.f : ModuleCat.{u} A) := finite_cokernel S.f
  have : Module.Finite A ↑(cokernel S.g : ModuleCat.{u} A) := finite_cokernel S.g
  have eq (q : PrimeSpectrum A) :
      fiberDimension K i q + rankAtStalk S.X₃ q =
        finrank q.asIdeal.ResidueField (q.asIdeal.Fiber ↑(cokernel S.f : ModuleCat.{u} A)) +
        finrank q.asIdeal.ResidueField (q.asIdeal.Fiber ↑(cokernel S.g : ModuleCat.{u} A)) :=
    fiber_dim_formula K hK i q
  filter_upwards [fiber_finrank_eventually_le (cokernel S.f) p,
    fiber_finrank_eventually_le (cokernel S.g) p,
    (Module.isLocallyConstant_rankAtStalk (R := A) (M := S.X₃)).eventually_eq p] with q hf hg he
  have hp := eq p
  have hq := eq q
  omega

end SchemeFoundations.PerfectComplex
