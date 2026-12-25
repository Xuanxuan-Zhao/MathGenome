import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_SkeletalPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FilteredPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra
open FilteredPage
open scoped unitInterval

universe u

namespace JointGeometry.PathSerre

open JointGeometry.PathSerre.Specs
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (object)

variable {B : BasedCW.{u}} {X : TopCat.{u}}

open JointGeometry.PathSerre.SkeletalSpecs (baseFiltration)
abbrev skeletalFiltration : SkeletalSpecs.Expected.skeletalFiltration_type :=
  @SkeletalSpecs.skeletalFiltration

abbrev skeletalLayerComparison : SkeletalSpecs.Expected.skeletalLayerComparison_type :=
  @SkeletalSpecs.skeletalLayerComparison

abbrev firstPageLayerIso : SkeletalSpecs.Expected.firstPageLayerIso_type :=
  @SkeletalSpecs.firstPageLayerIso

abbrev baseCellCoordinates : SkeletalSpecs.Expected.baseCellCoordinates_type :=
  @SkeletalSpecs.baseCellCoordinates
theorem skeletalFiltration_isSkeletal : SkeletalSpecs.Expected.skeletalFiltration_isSkeletal :=
  @SkeletalSpecs.skeletalFiltration_isSkeletal

theorem skeletalTriple_shortExact : SkeletalSpecs.Expected.skeletalTriple_shortExact :=
  @SkeletalSpecs.skeletalTriple_shortExact

open private totalPair pairSeq stepIso stepIso_comm from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_SkeletalPages
open FiniteFiltrationConvergence
open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202Specs.RelativeFundamentalClass.Triple
open P202Specs.CohomologyPairs (cochainSequenceMap)
open P202Specs.ChainLES (DegreewiseShortExact)
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The contraction of the based path space by restriction to initial intervals. -/
def contractPaths (B : BasedCW.{u}) :
    (ContinuousMap.const (pathSpace B)
      (⟨ContinuousMap.const unitInterval B.point, rfl⟩ : pathSpace B)).Homotopy
      (ContinuousMap.id (pathSpace B)) where
  toFun x := ⟨⟨fun s => x.2.val (x.1 * s), by fun_prop⟩, by simp [x.2.property]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (unitInterval × pathSpace B) × unitInterval =>
      x.1.2.val (x.1.1 * x.2))
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    ext s
    simp [x.property]
  map_one_left x := by
    apply Subtype.ext
    ext s
    change x.val (1 * s) = x.val s
    rw [one_mul]

/-- Collapse to the point induces the cohomology isomorphism of the path space. -/
theorem collapsePaths_isIso (B : BasedCW.{u}) (k : ℤ) :
    IsIso ((cohomologyFunctor F₂ k).map (collapse (pathSpace B)).op) := by
  let g : pointSpace.{u} ⟶ pathSpace B :=
    TopCat.ofHom (ContinuousMap.const _ ⟨ContinuousMap.const unitInterval B.point, rfl⟩)
  let f := collapse (pathSpace B)
  let T := cohomologyFunctor F₂ k
  have h₁ := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
    (show TopCat.Homotopy (f ≫ g) (𝟙 _) from contractPaths B) k
  change T.map (f ≫ g).op = T.map (𝟙 _).op at h₁
  simp only [op_comp, Functor.map_comp, op_id] at h₁
  rw [T.map_id] at h₁
  have h₂ : g ≫ f = 𝟙 _ := by ext
  change IsIso (T.map f.op)
  refine ⟨T.map g.op, ?_, h₁⟩
  simp only [← T.map_comp, ← op_comp, h₂, op_id, T.map_id]

/-- Vanishing off the first quadrant propagates through all later pages. -/
theorem firstQuadrant_of_first {F : Filtration (pathCochains B)} (D : F03Specs.PageData F)
    (C : PageCohomology.Data F D)
    (h : ∀ p k : ℤ, (p < 0 ∨ k < p) → IsZero (object D 1 p k)) :
    FirstQuadrant D := by
  have step (t : ℕ) (p k : ℤ) (hp : p < 0 ∨ k < p) :
      IsZero (object D ((t : ℤ) + 1) p k) := by
    induction t with
    | zero => simpa using h p k hp
    | succ t ih =>
      let r : ℤ := (t : ℤ) + 1
      let a := p - r
      let b := k - 1
      have ha : a + r = p := by dsimp [a]; omega
      have hb : b + 1 = k := by dsimp [b]; omega
      let S := PageCohomology.shortComplex F D r (by dsimp [r]; omega) a b
      have hmid : IsZero S.X₂ := by
        change IsZero (object D r (a+r) (b+1))
        rw [ha, hb]
        exact ih
      have hs : IsZero S.homology := S.isZero_homology_of_isZero_X₂ hmid
      have hnext := hs.of_iso (C.nextIso r (by dsimp [r]; omega) a b)
      change IsZero (object D (r+1) (a+r) (b+1)) at hnext
      rw [ha, hb] at hnext
      simpa [r, Nat.cast_succ] using hnext
  intro r p k hr hp
  have he : ((r-1).toNat : ℤ) + 1 = r := by omega
  simpa only [he] using step (r-1).toNat p k hp

/-- The filtration induced on total cohomology is the kernel filtration. -/
theorem cohomologyPiece_skeletal (f : X ⟶ B.space) (p k : ℤ) :
    cohomologyPiece (skeletalFiltration f) p k =
      kernelSubobject (restrictTotal f k p.toNat) := by
  let S := pairSeq f p
  let h := P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f p)
  have he := (P202.ChainLES.exactness S h).1 k
  have hk := (ShortComplex.exact_iff_image_eq_kernel _).mp (he.exact 0)
  change imageSubobject (HomologicalComplex.homologyMap S.f k) =
      kernelSubobject (restrictTotal f k p.toNat) at hk
  have hcomp : ((skeletalFiltration f).inclusion p) = (stepIso f p).hom ≫ S.f :=
    (stepIso_comm f p).symm
  have hm := HomologicalComplex.homologyMap_comp (stepIso f p).hom S.f k
  have hi : imageSubobject (HomologicalComplex.homologyMap ((skeletalFiltration f).inclusion p) k) =
      imageSubobject (HomologicalComplex.homologyMap S.f k) := by
    have hh := congrArg (fun g => HomologicalComplex.homologyMap g k) hcomp
    have hi := congrArg (fun a => imageSubobject a) (hh.trans hm)
    let e := HomologicalComplex.homologyMap (stepIso f p).hom k
    let g := HomologicalComplex.homologyMap S.f k
    have he : IsIso e := ((HomologicalComplex.homologyFunctor _ _ k).mapIso (stepIso f p)).isIso_hom
    have h₁ := imageSubobject_comp_le e g
    have h₂ := imageSubobject_comp_le (inv e) (e ≫ g)
    have h₃ : imageSubobject g ≤ imageSubobject (e ≫ g) := by
      simpa only [IsIso.inv_hom_id_assoc] using h₂
    exact hi.trans (le_antisymm h₁ h₃)
  exact hi.trans hk

private instance stageZero_isEmpty (f : X ⟶ B.space) : IsEmpty (stage f 0) := by
  let := B.hausdorff
  let := B.cells
  refine ⟨fun x => ?_⟩
  have hx : f x.val ∈ skeletonBelow B 0 := x.property
  exact Set.notMem_empty _ (by
    simpa only [skeletonBelow, Nat.cast_zero, Topology.CWComplex.skeletonLT_zero_eq_empty] using hx)

theorem skeletalFiltration_piece_of_nonpos (f : X ⟶ B.space)
    (p k : ℤ) (hp : p ≤ 0) : (skeletalFiltration f).piece p k = ⊤ := by
  have h₀ : p.toNat = 0 := Int.toNat_eq_zero.mpr hp
  have hz : IsZero ((Cochains (stage f p.toNat)).X k) := by
    rw [h₀]
    exact P202.CohomologyPairs.dual_isZero F₂ F₂ _
      (P202.SingularDegreeZero.emptyOrdinaryX F₂ F₂ (stage f 0) k)
  change kernelSubobject ((cochainRestriction f p).f k) = ⊤
  rw [hz.eq_of_tgt ((cochainRestriction f p).f k) 0, kernelSubobject_zero]

theorem firstQuadrant_skeletal_conditional
    (layers : JointGeometry.PathLayers.Specs.Expected.layers.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D)
    (L : LayerComparison (endpoint B) (skeletalFiltration (endpoint B))) :
    FirstQuadrant D := by
  let F := skeletalFiltration (endpoint B)
  obtain ⟨_, _, _, _, _, _, _, vanish, _⟩ := layers n hn B hB
  apply firstQuadrant_of_first D C
  intro p k hp
  apply IsZero.of_iso _ (C.firstIso p k)
  by_cases hn : p < 0
  · have h (j : ℤ) : F.piece (p+1) j = F.piece p j :=
      (skeletalFiltration_piece_of_nonpos _ _ _ (by omega)).trans
        (skeletalFiltration_piece_of_nonpos _ _ _ (by omega)).symm
    have (j : ℤ) : IsIso ((F.transition p).f j) := by
      change IsIso (Subobject.ofLE _ _ (F.decreasing p j))
      exact (Subobject.isoOfEq _ _ (h j)).isIso_hom
    apply HomologicalComplex.ExactAt.isZero_homology
    apply HomologicalComplex.ExactAt.of_isZero
    exact IsZero.of_iso (isZero_zero _) (cokernel.ofEpi ((F.transition p).f k))
  · have hk : k < p := hp.resolve_left hn
    lift p to ℕ using (by omega)
    exact (vanish p k hk).of_iso
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso (L.iso p))


/-- On total degree k a sufficiently long differential vanishes because its
source or target lies outside the first quadrant. -/
theorem differential_zero_of_firstQuadrant {F : Filtration (pathCochains B)}
    (D : F03Specs.PageData F) (hD : FirstQuadrant D) (r p k : ℤ)
    (hr : 1 ≤ r) (hk : k + 1 < r) :
    D.differential r (by omega) p k = 0 := by
  by_cases hp : p < 0
  · exact (hD r p k hr (Or.inl hp)).eq_of_src _ _
  · exact (hD r (p+r) (k+1) hr (Or.inr (by omega))).eq_of_tgt _ _

/-- The skeletal cohomology filtration vanishes above the stable restriction
range supplied by the path-layer convergence result. -/
theorem cohomologyPiece_eq_bot_conditional
    (convergence : JointGeometry.PathLayers.Specs.Expected.convergence.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (p k : ℤ) (hp : 0 ≤ p) (hk : k + 1 < p) :
    cohomologyPiece (skeletalFiltration (endpoint B)) p k = ⊥ := by
  rw [cohomologyPiece_skeletal]
  have he : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
  let f := restrictTotal (endpoint B) k p.toNat
  have hf : IsIso f := ((convergence n hn B hB k).2 p.toNat (by rwa [he])).1
  change Subobject.mk (kernel.ι f) = ⊥
  exact Subobject.mk_eq_bot_iff_zero.mpr ((isZero_kernel_of_mono f).eq_of_src _ _)


private theorem cohomologyStep_isZero (f : X ⟶ B.space) (p k : ℤ)
    [hp : Epi (restrictTotal f (k-1) p.toNat)] [hq : Mono (restrictTotal f k p.toNat)] :
    IsZero (((skeletalFiltration f).step p).homology k) := by
  let S := pairSeq f p
  let h := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f p))
  let δ := h.δ (k-1) k (by simp)
  have hex₁ := h.homology_exact₁ (k-1) k (by simp)
  have hg (j : ℤ) : HomologicalComplex.homologyMap S.g j = restrictTotal f j p.toNat := rfl
  have : Epi (HomologicalComplex.homologyMap S.g (k-1)) := by
    rw [hg]
    exact hp
  have : Mono (HomologicalComplex.homologyMap S.g k) := by
    rw [hg]
    exact hq
  have hδ : δ = 0 := zero_of_epi_comp _ (h.comp_δ (k-1) k (by simp))
  have hf : HomologicalComplex.homologyMap S.f k = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap S.g k)).mp
    exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans (by simp [S.zero])
  have hm : Mono (HomologicalComplex.homologyMap S.f k) :=
    (ShortComplex.exact_iff_mono _ hδ).mp hex₁
  have hz : IsZero (S.X₁.homology k) :=
    IsZero.of_iso (isZero_zero _) (isoZeroOfMonoEqZero hf)
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ _ k).mapIso (stepIso f p))

open AdvancedHomologicalAlgebra.MultiplicativePages
  (carrier mem_carrier_inf mem_carrier_kernel mem_carrier_image mem_carrier_iff mem_almost_iff
    piece_mem_mono)

private theorem mem_gradedImage_iff
    {K : CochainComplex (ModuleCat.{u} F₂) ℤ} (F : Filtration K)
    (p k : ℤ) (S : Subobject (K.X k)) (hS : S ≤ F.piece p k) (z : (F.graded p).X k) :
    z ∈ carrier (imageSubobject (gradedRepresentative F p k S hS)) ↔
      ∃ x : (F.piece p k : ModuleCat F₂), (F.piece p k).arrow x ∈ carrier S ∧
        (F.projection p).f k x = z := by
  rw [mem_carrier_image]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Subobject.ofLE _ _ hS x, (mem_carrier_iff _ _).mpr ⟨x, ?_⟩, rfl⟩
    exact (ConcreteCategory.congr_hom (Subobject.ofLE_arrow hS) x).symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := (mem_carrier_iff _ _).mp hx
    refine ⟨y, ?_⟩
    change (F.projection p).f k (Subobject.ofLE _ _ hS y) = (F.projection p).f k x
    congr 1
    apply (ModuleCat.mono_iff_injective (F.piece p k).arrow).mp inferInstance
    exact (ConcreteCategory.congr_hom (Subobject.ofLE_arrow hS) y).trans hy

/-- An acyclic outgoing filtration step allows an almost cocycle to be corrected
by a cochain in the next filtration step. Its graded representative is preserved. -/
private theorem stableCycles_of_step_isZero
    {K : CochainComplex (ModuleCat.{u} F₂) ℤ} (F : Filtration K)
    (r p k : ℤ) (hr : 1 ≤ r) (h : IsZero ((F.step (p+r)).homology (k+1))) :
    cycles F r p k = stableCycles F p k := by
  apply (ModuleCat.subobjectModule _).injective
  ext z
  change (_ ∈ carrier _) ↔ (_ ∈ carrier _)
  rw [mem_gradedImage_iff F p k (almost F r p k) inf_le_left,
    mem_gradedImage_iff F p k (closed F p k) inf_le_left]
  constructor
  · rintro ⟨x, hx, hzx⟩
    let x₀ := (F.piece p k).arrow x
    obtain ⟨_, hdx⟩ := (mem_almost_iff F r p k x₀).mp hx
    obtain ⟨y, hy⟩ := (mem_carrier_iff _ _).mp hdx
    let J := F.step (p+r)
    have hd : J.d (k+1) (k+1+1) y = 0 := by
      apply (ModuleCat.mono_iff_injective (F.piece (p+r) (k+1+1)).arrow).mp inferInstance
      have hcomm := ConcreteCategory.congr_hom
        (F.differential_arrow (p+r) (k+1) (k+1+1)) y
      change (F.piece (p+r) (k+1+1)).arrow (F.differential (p+r) (k+1) (k+1+1) y) = _
      refine hcomm.trans ?_
      change K.d (k+1) (k+1+1) ((F.piece (p+r) (k+1)).arrow y) = _
      erw [hy, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
      exact (map_zero (F.piece (p+r) (k+1+1)).arrow.hom).symm
    have hxact : J.ExactAt (k+1) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
    have hxact' := (J.exactAt_iff' (i := k) (j := k+1) (k := k+1+1)
      (by simp) (by simp)).mp hxact
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp hxact' y hd
    let c := (F.piece (p+r) k).arrow v
    have hc : c ∈ carrier (F.piece (p+1) k) :=
      piece_mem_mono F (by omega) ((mem_carrier_iff _ _).mpr ⟨v, rfl⟩)
    obtain ⟨v', hv'⟩ := (mem_carrier_iff _ _).mp hc
    have hdc : K.d k (k+1) c = K.d k (k+1) x₀ := by
      rw [← hy]
      exact (ConcreteCategory.congr_hom (F.differential_arrow (p+r) k (k+1)) v).symm.trans
        (congrArg _ hv)
    let x' : (F.piece p k : ModuleCat F₂) := x - Subobject.ofLE _ _ (F.decreasing p k) v'
    refine ⟨x', ?_, ?_⟩
    · apply (mem_carrier_inf _ _ _).mpr
      refine ⟨(mem_carrier_iff _ _).mpr ⟨x', rfl⟩, (mem_carrier_kernel _ _).mpr ?_⟩
      have hh := ConcreteCategory.congr_hom (Subobject.ofLE_arrow (F.decreasing p k)) v'
      change (F.piece p k).arrow ((F.transition p).f k v') = _ at hh
      change K.d k (k+1) ((F.piece p k).arrow (x - Subobject.ofLE _ _ (F.decreasing p k) v')) = 0
      erw [map_sub, map_sub, hh, hv', hdc, sub_self]
    · change (F.projection p).f k (x - Subobject.ofLE _ _ (F.decreasing p k) v') = z
      erw [map_sub, hzx]
      have hz : (F.projection p).f k (Subobject.ofLE _ _ (F.decreasing p k) v') = 0 :=
        ConcreteCategory.congr_hom (cokernel.condition ((F.transition p).f k)) v'
      erw [hz, sub_zero]
  · rintro ⟨x, hx, hzx⟩
    obtain ⟨hx₁, hx₂⟩ := (mem_carrier_inf _ _ _).mp hx
    refine ⟨x, (mem_almost_iff F r p k _).mpr ⟨hx₁, ?_⟩, hzx⟩
    rw [(mem_carrier_kernel _ _).mp hx₂]
    exact Submodule.zero_mem _

/-- In each total degree, convergence of the restrictions yields the canonical
stable isomorphism. In the effective range an almost cocycle is corrected in
a deep acyclic step. Above that range both the page and the graded piece vanish. -/
theorem stabilization_conditional
    (convergence : JointGeometry.PathLayers.Specs.Expected.convergence.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B))) (hD : FirstQuadrant D) :
    ∀ k : ℤ, ∃ R : ℤ, 1 ≤ R ∧ ∀ r, R ≤ r → ∀ p,
      Nonempty (LimitIso (skeletalFiltration (endpoint B)) D r p k) ∧
        ∀ hr, D.differential r hr p k = 0 := by
  intro k
  refine ⟨max 1 (k+3), le_max_left _ _, ?_⟩
  intro r hr p
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₂ : k+3 ≤ r := (le_max_right _ _).trans hr
  let F := skeletalFiltration (endpoint B)
  refine ⟨?_, fun _ => differential_zero_of_firstQuadrant D hD r p k hr₁ (by omega)⟩
  by_cases hp : p < 0
  · have h : F.piece (p+1) k = F.piece p k :=
      (skeletalFiltration_piece_of_nonpos _ _ _ (by omega)).trans
        (skeletalFiltration_piece_of_nonpos _ _ _ (by omega)).symm
    exact ⟨limitIso F D r p k (stabilized_of_adjacent_eq F r p k h)⟩
  by_cases hpk : k + 1 < p
  · have h₀ := cohomologyPiece_eq_bot_conditional convergence n hn hB p k (by omega) hpk
    have z₀ : IsZero (cohomologyPiece F p k : ModuleCat F₂) :=
      (isZero_zero _).of_iso (Subobject.isoOfEq _ _ h₀ ≪≫ Subobject.botCoeIsoZero)
    let f := Subobject.ofLE _ _ (cohomologyPiece_decreasing F p k)
    have zg : IsZero (gradedCohomology F p k) := by
      have hf : f = 0 := z₀.eq_of_tgt _ _
      exact z₀.of_iso (cokernelIsoOfEq hf ≪≫ cokernelZeroIsoTarget)
    have zp := hD r p k hr₁ (Or.inr (by omega))
    exact ⟨⟨zp.iso zg, zg.eq_of_tgt _ _⟩⟩
  · have he : ((p+r).toNat : ℤ) = p+r := Int.toNat_of_nonneg (by omega)
    have h₀ : IsIso (restrictTotal (endpoint B) k (p+r).toNat) :=
      ((convergence n hn B hB k).2 _ (by rw [he]; omega)).1
    have h₁ : IsIso (restrictTotal (endpoint B) (k+1) (p+r).toNat) :=
      ((convergence n hn B hB (k+1)).2 _ (by rw [he]; omega)).1
    have hz : IsZero ((F.step (p+r)).homology (k+1)) := by
      have hk : (k+1)-1 = k := by omega
      let : Epi (restrictTotal (endpoint B) ((k+1)-1) (p+r).toNat) := by
        rw [hk]
        infer_instance
      exact cohomologyStep_isZero (endpoint B) (p+r) (k+1)
    have hin : F.piece (p-r+1) (k-1) = ⊤ :=
      skeletalFiltration_piece_of_nonpos _ _ _ (by omega)
    refine ⟨limitIso F D r p k ⟨stableCycles_of_step_isZero F r p k hr₁ hz, ?_⟩⟩
    exact gradedImage_eq F p k _ _ (boundarySource_eq_exactPart F r p k hin)


private theorem basepoint_mem_skeleton (B : BasedCW.{u}) (p : ℕ) (hp : 1 ≤ p) :
    B.point ∈ skeletonBelow B p := by
  let := B.hausdorff
  let := B.cells
  obtain ⟨i, hi⟩ := B.pointCell
  apply skeletonBelow_mono B hp
  simpa only [skeletonBelow, Nat.cast_one, Nat.cast_zero, zero_add] using
    Topology.RelCWComplex.openCell_subset_skeletonLT
      (C := (Set.univ : Set B.toBasedSpace)) 0 i hi

private def stagePoint (B : BasedCW.{u}) (p : ℕ) (hp : 1 ≤ p) :
    pointSpace.{u} ⟶ stage (endpoint B) p :=
  TopCat.ofHom (ContinuousMap.const _ ⟨⟨ContinuousMap.const unitInterval B.point, rfl⟩,
    basepoint_mem_skeleton B p hp⟩)

private theorem restrictPaths_mono (B : BasedCW.{u}) (p : ℕ) (hp : 1 ≤ p) (k : ℤ) :
    Mono (restrictTotal (endpoint B) k p) := by
  let f := collapse (pathSpace B)
  let e := stagePoint B p hp
  let j := stageToTotal (endpoint B) p
  have hj : e ≫ j ≫ f = 𝟙 _ := by ext
  let T := cohomologyFunctor F₂ k
  have hf : IsIso (T.map f.op) := collapsePaths_isIso B k
  have h := congrArg (fun m => T.map m.op) hj
  simp only [op_comp, Functor.map_comp, op_id, T.map_id] at h
  have hcomp : T.map j.op ≫ T.map e.op = inv (T.map f.op) := by
    apply (cancel_epi (T.map f.op)).mp
    simp only [← Category.assoc, IsIso.hom_inv_id]
    erw [h]
  have hi : IsIso (T.map j.op ≫ T.map e.op) := hcomp ▸ inferInstance
  have hm : Mono (T.map j.op ≫ T.map e.op) := inferInstance
  exact @mono_of_mono _ _ _ _ _ (T.map j.op) (T.map e.op) hm

private theorem cohomologyPiece_paths_pos (B : BasedCW.{u}) (p k : ℤ) (hp : 0 < p) :
    cohomologyPiece (skeletalFiltration (endpoint B)) p k = ⊥ := by
  rw [cohomologyPiece_skeletal]
  let f := restrictTotal (endpoint B) k p.toNat
  let : Mono f := restrictPaths_mono B p.toNat (by omega) k
  change Subobject.mk (kernel.ι f) = ⊥
  exact Subobject.mk_eq_bot_iff_zero.mpr ((isZero_kernel_of_mono f).eq_of_src _ _)

private theorem cohomologyPiece_paths_nonpos (B : BasedCW.{u}) (p k : ℤ) (hp : p ≤ 0) :
    cohomologyPiece (skeletalFiltration (endpoint B)) p k = ⊤ := by
  rw [cohomologyPiece_skeletal]
  have h₀ : p.toNat = 0 := Int.toNat_eq_zero.mpr hp
  have hz : IsZero (HC F₂ (stage (endpoint B) p.toNat) k) := by
    rw [h₀]
    apply HomologicalComplex.ExactAt.isZero_homology
    apply HomologicalComplex.ExactAt.of_isZero
    exact P202.CohomologyPairs.dual_isZero F₂ F₂ _
      (P202.SingularDegreeZero.emptyOrdinaryX F₂ F₂ (stage (endpoint B) 0) k)
  change kernelSubobject (restrictTotal (endpoint B) k p.toNat) = ⊤
  rw [hz.eq_of_tgt (restrictTotal (endpoint B) k p.toNat) 0, kernelSubobject_zero]

private def pointIso : pointSpace.{u} ≅ P202Specs.SingularDegreeZero.point.{u} where
  hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  inv := TopCat.ofHom (ContinuousMap.const _ ⟨PUnit.unit⟩)
  hom_inv_id := by ext
  inv_hom_id := by ext

private def pathCohomologyIso (B : BasedCW.{u}) (k : ℤ) :
    HC F₂ P202Specs.SingularDegreeZero.point.{u} k ≅ HC F₂ (pathSpace B) k :=
  (cohomologyFunctor F₂ k).mapIso pointIso.op ≪≫
    @asIso _ _ _ _ _ (collapsePaths_isIso B k)

private theorem pathCohomology_isZero (B : BasedCW.{u}) (k : ℤ) (hk : k ≠ 0) :
    IsZero (HC F₂ (pathSpace B) k) := by
  let Y := P202Specs.SingularDegreeZero.point.{u}
  let A := (chains F₂).obj Y
  let ev := kronecker F₂ Y k
  have hH : Subsingleton (H F₂ Y k) :=
    ModuleCat.subsingleton_of_isZero (P202.SingularDegreeZero.pointOrdinaryOther F₂ F₂ k hk :
      IsZero (H F₂ Y k))
  have hdual : Subsingleton (H F₂ Y k →ₗ[F₂] F₂) := ⟨fun a b => by
    apply LinearMap.ext
    intro x
    rw [show x = 0 from hH.elim x 0, map_zero, map_zero]⟩
  have he : Function.Injective ev := (P202.UniversalCoefficients.evaluation_bijective F₂ A k).1
  have hz : IsZero (HC F₂ Y k) := ModuleCat.isZero_iff_subsingleton.mpr he.subsingleton
  exact hz.of_iso (pathCohomologyIso B k).symm

private def pathCohomologyZeroIso (B : BasedCW.{u}) :
    HC F₂ (pathSpace B) 0 ≅ ModuleCat.of F₂ (ULift.{u} F₂) := by
  let Y := P202Specs.SingularDegreeZero.point.{u}
  let eH : H F₂ Y 0 ≃ₗ[F₂] F₂ := Classical.choice
    (P202.SingularDegreeZero.pointOrdinaryZero F₂ F₂)
  let ev := kronecker F₂ Y 0
  let e : HC F₂ Y 0 ≃ₗ[F₂] (H F₂ Y 0 →ₗ[F₂] F₂) :=
    LinearEquiv.ofBijective ev (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj Y) 0)
  let e' : (F₂ →ₗ[F₂] F₂) ≃ₗ[F₂] F₂ := LinearMap.ringLmapEquivSelf F₂ F₂ F₂
  let E := e.trans ((LinearEquiv.arrowCongr eH (LinearEquiv.refl F₂ F₂)).trans
    (e'.trans (ULift.moduleEquiv (R := F₂)).symm))
  exact (pathCohomologyIso B 0).symm ≪≫ E.toModuleIso


private def gradedCohomologyZeroIso (B : BasedCW.{u}) (k : ℤ) :
    gradedCohomology (skeletalFiltration (endpoint B)) 0 k ≅ HC F₂ (pathSpace B) k := by
  let F := skeletalFiltration (endpoint B)
  let A := cohomologyPiece F 0 k
  let A' := cohomologyPiece F 1 k
  have hA : A = ⊤ := cohomologyPiece_paths_nonpos B 0 k (by omega)
  have hA' : A' = ⊥ := cohomologyPiece_paths_pos B 1 k (by omega)
  have hz : IsZero (A' : ModuleCat F₂) :=
    (isZero_zero _).of_iso (Subobject.isoOfEq _ _ hA' ≪≫ Subobject.botCoeIsoZero)
  let f : (A' : ModuleCat F₂) ⟶ (A : ModuleCat F₂) :=
    Subobject.ofLE _ _ (cohomologyPiece_decreasing F 0 k)
  have hi : IsIso A.arrow := (Subobject.isIso_arrow_iff_eq_top A).mpr hA
  exact cokernelIsoOfEq (hz.eq_of_src f 0) ≪≫ cokernelZeroIsoTarget ≪≫ @asIso _ _ _ _ A.arrow hi

private theorem gradedCohomology_isZero (B : BasedCW.{u}) (p k : ℤ)
    (h : p ≠ 0 ∨ k ≠ 0) :
    IsZero (gradedCohomology (skeletalFiltration (endpoint B)) p k) := by
  let F := skeletalFiltration (endpoint B)
  by_cases hp : p = 0
  · subst p
    exact (pathCohomology_isZero B k (h.resolve_left (by simp))).of_iso
      (gradedCohomologyZeroIso B k)
  · have hEq : cohomologyPiece F (p+1) k = cohomologyPiece F p k := by
      by_cases hp' : 0 < p
      · exact (cohomologyPiece_paths_pos B (p+1) k (by omega)).trans
          (cohomologyPiece_paths_pos B p k hp').symm
      · exact (cohomologyPiece_paths_nonpos B (p+1) k (by omega)).trans
          (cohomologyPiece_paths_nonpos B p k (by omega)).symm
    let f := Subobject.ofLE _ _ (cohomologyPiece_decreasing F p k)
    have : IsIso f := (Subobject.isoOfEq _ _ hEq).isIso_hom
    exact isZero_cokernel_of_epi f

/-- The conditional layer vanishing and convergence give the full additive
abutment, including the canonical stable isomorphisms. -/
theorem abutment_conditional
    (layers : JointGeometry.PathLayers.Specs.Expected.layers.{u})
    (convergence : JointGeometry.PathLayers.Specs.Expected.convergence.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D) :
    Abutment D where
  imageFiltration := cohomologyPiece_skeletal (endpoint B)
  stabilization := stabilization_conditional convergence n hn hB D
    (firstQuadrant_skeletal_conditional layers n hn hB D C (skeletalLayerComparison (endpoint B)))
  point := collapsePaths_isIso B
  unitPiece := ⟨gradedCohomologyZeroIso B 0 ≪≫ pathCohomologyZeroIso B⟩
  zeroPieces := gradedCohomology_isZero B


open private AdvancedHomologicalAlgebra.Filtration.projection_gradedToTwoStep from
  MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.FiltrationExactSequences
open private AdvancedHomologicalAlgebra.Filtration.twoStepProjection_toGraded from
  MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.FiltrationExactSequences

private abbrev tripleMiddlePair (f : X ⟶ B.space) (p : ℕ) :=
  boundaryPair (stageSet f (p+2)) (Subtype.val ⁻¹' stageSet f p)

private abbrev relativeToAbsolute (P : Pair.{u}) :
    (relativeCochains F₂).obj (op P) ⟶ Cochains P.space :=
  (P202Specs.CohomologyPairs.cochainSequence F₂ F₂ P).f

private instance relativeToAbsolute_mono (P : Pair.{u}) :
    Mono (relativeToAbsolute P) :=
  (HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.CohomologyPairs.short_exact F₂ F₂ P)).mono_f

private def tripleStageRestriction (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).step p ⟶ (relativeCochains F₂).obj (op (tripleMiddlePair f p)) :=
  (stepIso f p).hom ≫ (relativeCochains F₂).map
    (tripleInclusion (stageSet f p) (stageSet f (p+2))).op

private theorem tripleStageRestriction_absolute (f : X ⟶ B.space) (p : ℕ) :
    tripleStageRestriction f p ≫ relativeToAbsolute (tripleMiddlePair f p) =
      (skeletalFiltration f).inclusion p ≫ cochainRestriction f ((p+2 : ℕ) : ℤ) := by
  have h := (cochainSequenceMap F₂ F₂
    (tripleInclusion (stageSet f p) (stageSet f (p+2)))).comm₁₂
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun g => (stepIso f p).hom ≫ g) h).trans
      ((Category.assoc _ _ _).symm.trans (congrArg
        (fun g => g ≫ cochainRestriction f ((p+2 : ℕ) : ℤ)) (stepIso_comm f p))))

private theorem step_inclusion_naturality (f : X ⟶ B.space) (p : ℤ) :
    (skeletalFiltration f).transition p ≫ (skeletalFiltration f).inclusion p =
      (skeletalFiltration f).inclusion (p+1) := by
  apply HomologicalComplex.Hom.ext
  funext k
  exact Subobject.ofLE_arrow _

private theorem step_restriction_zero (f : X ⟶ B.space) (p : ℤ) :
    (skeletalFiltration f).inclusion p ≫ cochainRestriction f p = 0 := by
  apply HomologicalComplex.Hom.ext
  funext k
  exact kernelSubobject_arrow_comp _

private def tripleMiddleMap (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).twoStepQuotient p ⟶
      (relativeCochains F₂).obj (op (tripleMiddlePair f p)) :=
  cokernel.desc _ (tripleStageRestriction f p) (by
    apply (cancel_mono (relativeToAbsolute (tripleMiddlePair f p))).mp
    change ((skeletalFiltration f).doubleTransition p ≫ tripleStageRestriction f p) ≫
      relativeToAbsolute (tripleMiddlePair f p) = 0 ≫ _
    erw [Category.assoc, tripleStageRestriction_absolute, Filtration.doubleTransition,
      Category.assoc, ← Category.assoc ((skeletalFiltration f).transition p),
      step_inclusion_naturality, ← Category.assoc, step_inclusion_naturality, zero_comp]
    exact step_restriction_zero f ((p : ℤ) + 1 + 1))

private theorem tripleMiddleMap_projection (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).twoStepProjection p ≫ tripleMiddleMap f p =
      tripleStageRestriction f p := cokernel.π_desc _ _ _

private def upperTripleMap (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).graded ((p : ℤ)+1) ⟶ (tripleCochains f p).X₁ :=
  ((skeletalLayerComparison f).iso (p+1)).hom

private def lowerTripleMap (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).graded p ⟶ (tripleCochains f p).X₃ :=
  ((skeletalLayerComparison f).iso p).hom ≫ (relativeCochains F₂).map (tripleLowerMap f p).op

private theorem projection_epi (f : X ⟶ B.space) (p : ℤ) :
    Epi ((skeletalFiltration f).projection p) :=
  HomologicalComplex.epi_of_epi_f _ (fun _ => inferInstanceAs (Epi (cokernel.π _)))

set_option maxHeartbeats 800000 in
private theorem upperTripleMap_comm (f : X ⟶ B.space) (p : ℕ) :
    upperTripleMap f p ≫ (tripleCochains f p).f =
      (skeletalFiltration f).gradedToTwoStep p ≫ tripleMiddleMap f p := by
  let F := skeletalFiltration f
  let r := cochainRestriction f ((p+2 : ℕ) : ℤ)
  let v : (tripleCochains f p).X₂ ⟶ Cochains (stage f (p+2)) :=
    relativeToAbsolute (tripleMiddlePair f p)
  have hp : Epi (F.projection ((p : ℤ)+1)) := projection_epi _ _
  have hm : Mono v := inferInstanceAs (Mono (relativeToAbsolute (tripleMiddlePair f p)))
  apply (cancel_mono v).mp
  apply (cancel_epi (F.projection ((p : ℤ)+1))).mp
  have hnat : (tripleCochains f p).f ≫ v = relativeToAbsolute (layer f (p+1)) := by
    let : TopologicalSpace (stageSet f (p+2)) := (stage f (p+2)).str
    let h := Set.preimage_mono (f := @Subtype.val X (stageSet f (p + 2)))
      (Set.preimage_mono (f := f) (skeletonBelow_mono B (Nat.le_succ p)))
    have hcomm := (cochainSequenceMap F₂ F₂ (tripleProjection (M := stageSet f (p+2)) h)).comm₁₂
    change (tripleCochains f p).f ≫ v = relativeToAbsolute (layer f (p+1)) ≫
      (cochains F₂).map (𝟙 (stage f (p+2))).op at hcomm
    erw [op_id, (cochains F₂).map_id, Category.comp_id] at hcomm
    exact hcomm
  let a := upperTripleMap f p
  let v₁ : (tripleCochains f p).X₁ ⟶ Cochains (stage f (p+2)) :=
    relativeToAbsolute (layer f (p+1))
  have hL : F.projection ((p : ℤ)+1) ≫ a ≫ v₁ = F.inclusion ((p : ℤ)+1) ≫ r :=
    (skeletalLayerComparison f).restriction (p+1)
  calc
    _ = F.projection ((p : ℤ)+1) ≫ a ≫ v₁ := by
      erw [Category.assoc, hnat]
      rfl
    _ = F.inclusion ((p : ℤ)+1) ≫ r := hL
    _ = F.transition p ≫ F.inclusion p ≫ r := by
      erw [← Category.assoc, step_inclusion_naturality]
    _ = F.transition p ≫ tripleStageRestriction f p ≫ v :=
      congrArg (fun m => F.transition p ≫ m) (tripleStageRestriction_absolute f p).symm
    _ = _ := by
      let π := F.projection ((p : ℤ)+1)
      let g := F.gradedToTwoStep p
      let m := tripleMiddleMap f p
      let w := F.twoStepProjection p
      let t := F.transition p
      have h₁ : π ≫ g = t ≫ w := F.projection_gradedToTwoStep p
      have h₂ : w ≫ m = tripleStageRestriction f p := tripleMiddleMap_projection f p
      have hs : π ≫ g ≫ m = t ≫ tripleStageRestriction f p :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun a => a ≫ m) h₁).trans
            ((Category.assoc _ _ _).trans (congrArg (fun a => t ≫ a) h₂)))
      change t ≫ tripleStageRestriction f p ≫ v = π ≫ (g ≫ m) ≫ v
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun a => a ≫ v) hs.symm).trans (Category.assoc _ _ _))

set_option maxHeartbeats 800000 in
private theorem lowerTripleMap_comm (f : X ⟶ B.space) (p : ℕ) :
    tripleMiddleMap f p ≫ (tripleCochains f p).g =
      (skeletalFiltration f).twoStepToGraded p ≫ lowerTripleMap f p := by
  let F := skeletalFiltration f
  let M := tripleMiddlePair f p
  let N := tripleLower f p
  let v := relativeToAbsolute N
  have hp : Epi (F.twoStepProjection p) := inferInstanceAs (Epi (cokernel.π _))
  have hm : Mono v := inferInstanceAs (Mono (relativeToAbsolute N))
  apply (cancel_mono v).mp
  apply (cancel_epi (F.twoStepProjection p)).mp
  let j : N.space ⟶ M.space := (tripleInclusion _ _ (M := stageSet f (p+2))).map
  let l := (tripleLowerMap f p).map
  have ej : j ≫ stageToTotal f (p+2) = l ≫ stageToTotal f (p+1) := rfl
  have h₁ : (tripleCochains f p).g ≫ v =
      relativeToAbsolute M ≫ (cochains F₂).map j.op :=
    (cochainSequenceMap F₂ F₂ (tripleInclusion _ _ (M := stageSet f (p+2)))).comm₁₂
  have h₂ : (relativeCochains F₂).map (tripleLowerMap f p).op ≫ v =
      relativeToAbsolute (layer f p) ≫ (cochains F₂).map l.op :=
    (cochainSequenceMap F₂ F₂ (tripleLowerMap f p)).comm₁₂
  have h₃ : cochainRestriction f ((p+2 : ℕ) : ℤ) ≫ (cochains F₂).map j.op =
      cochainRestriction f ((p+1 : ℕ) : ℤ) ≫ (cochains F₂).map l.op := by
    change (cochains F₂).map (stageToTotal f (p+2)).op ≫ _ =
      (cochains F₂).map (stageToTotal f (p+1)).op ≫ _
    erw [← (cochains F₂).map_comp, ← (cochains F₂).map_comp]
    rfl
  let j' : Cochains (stage f (p+1)) ⟶ Cochains N.space := (cochains F₂).map l.op
  have hL : F.projection p ≫ ((skeletalLayerComparison f).iso p).hom ≫
        relativeToAbsolute (layer f p) = F.inclusion p ≫ cochainRestriction f ((p+1 : ℕ) : ℤ) :=
    (skeletalLayerComparison f).restriction p
  let v' := relativeToAbsolute M ≫ (cochains F₂).map j.op
  calc
    _ = F.twoStepProjection p ≫ tripleMiddleMap f p ≫ (tripleCochains f p).g ≫ v := by
      erw [Category.assoc]
    _ = tripleStageRestriction f p ≫ v' := by
      erw [← Category.assoc (F.twoStepProjection p), tripleMiddleMap_projection, h₁]
    _ = (F.inclusion p ≫ cochainRestriction f ((p+1 : ℕ) : ℤ)) ≫ (cochains F₂).map l.op := by
      let j₀ : Cochains (stage f (p+2)) ⟶ Cochains N.space := (cochains F₂).map j.op
      let v₀ : (relativeCochains F₂).obj (op M) ⟶ Cochains (stage f (p+2)) :=
        relativeToAbsolute M
      let a := F.inclusion p
      let b := cochainRestriction f ((p+2 : ℕ) : ℤ)
      let c := cochainRestriction f ((p+1 : ℕ) : ℤ)
      have hA : tripleStageRestriction f p ≫ v₀ = a ≫ b := tripleStageRestriction_absolute f p
      have hB : b ≫ j₀ = c ≫ j' := h₃
      change tripleStageRestriction f p ≫ (v₀ ≫ j₀) = (a ≫ c) ≫ j'
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ j₀) hA).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun g => a ≫ g) hB).trans (Category.assoc _ _ _).symm)))
    _ = F.projection p ≫ lowerTripleMap f p ≫ v := by
      have hh := congrArg (fun g => g ≫ j') hL
      refine hh.symm.trans ?_
      let a := ((skeletalLayerComparison f).iso p).hom
      let b := (relativeCochains F₂).map (tripleLowerMap f p).op
      change (F.projection p ≫ a ≫ relativeToAbsolute (layer f p)) ≫
        (cochains F₂).map l.op = F.projection p ≫ (a ≫ b) ≫ v
      simp only [Category.assoc]
      exact congrArg (fun m => F.projection p ≫ a ≫ m) h₂.symm
    _ = _ := by
      erw [← F.twoStepProjection_toGraded p, Category.assoc, ← Category.assoc (F.twoStepProjection p)]


private def skeletalSecondSequenceMap (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).secondSequence p ⟶ tripleCochains f p :=
  ShortComplex.Hom.mk (upperTripleMap f p) (tripleMiddleMap f p) (lowerTripleMap f p)
    (upperTripleMap_comm f p) (lowerTripleMap_comm f p)

open P202Specs.ChainLES (connecting)

private theorem firstDifferential_triple
    (f : X ⟶ B.space) (p : ℕ) (k : ℤ)
    (D : F03Specs.PageData (skeletalFiltration f))
    (C : PageCohomology.Data (skeletalFiltration f) D) :
    D.differential 1 (by omega) p k ≫ (C.firstIso ((p : ℤ)+1) (k+1)).hom ≫
        HomologicalComplex.homologyMap (upperTripleMap f p) (k+1) =
      (C.firstIso p k).hom ≫ HomologicalComplex.homologyMap (lowerTripleMap f p) k ≫
        connecting (skeletalTriple_shortExact f p) k (k+1) (by simp) := by
  let F := skeletalFiltration f
  let h := F.secondSequence_shortExact p
  let hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h
  have hnat := (P202.ChainLES.naturality (skeletalSecondSequenceMap f p) hd
    (skeletalTriple_shortExact f p)).2.2 k (k+1) (by simp)
  change h.δ k (k+1) (by simp) ≫ HomologicalComplex.homologyMap (upperTripleMap f p) (k+1) =
    HomologicalComplex.homologyMap (lowerTripleMap f p) k ≫
      connecting (skeletalTriple_shortExact f p) k (k+1) (by simp) at hnat
  erw [← Category.assoc, C.first_differential p k h, Category.assoc, hnat]
  rfl


open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)

/-- Under the canonical graded-complex identifications, the first differential
is the connecting map for the actual consecutive skeletal layers. -/
theorem firstDifferential_skeletal
    (f : X ⟶ B.space) (p : ℕ) (k m : ℤ) (hm : k+1 = m)
    (D : F03Specs.PageData (skeletalFiltration f))
    (C : PageCohomology.Data (skeletalFiltration f) D)
    (x : object D 1 p k) :
    ((C.firstIso (p+1 : ℕ) m) ≪≫
      (HomologicalComplex.homologyFunctor _ _ m).mapIso
        ((skeletalLayerComparison f).iso (p+1))).hom
      (reindex (object D 1) (by norm_cast) hm (D.differential 1 (by omega) p k x)) =
    connecting (skeletalTriple_shortExact f p) k m (by simp [← hm])
      (((C.firstIso p k) ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso
        ((skeletalLayerComparison f).iso p)).hom x |>
          (relativeCohomologyFunctor F₂ k).map (tripleLowerMap f p).op) := by
  subst m
  have h := ConcreteCategory.congr_hom (firstDifferential_triple f p k D C) x
  have hr (y : object D 1 ((p : ℤ)+1) (k+1)) :
      reindex (object D 1) (by norm_cast : (p : ℤ) + 1 = ((p+1 : ℕ) : ℤ)) rfl y = y := by
    unfold reindex
    rw [eqToHom_refl]
    rfl
  rw [hr]
  simp only [lowerTripleMap] at h
  have he := HomologicalComplex.homologyMap_comp ((skeletalLayerComparison f).iso p).hom
    ((relativeCochains F₂).map (tripleLowerMap f p).op) k
  erw [he] at h
  simp only [ConcreteCategory.comp_apply] at h
  exact h
/-- The actual E₁ page in the geometric cell coordinates, with the ordinary
cellular incidence coefficients and a constant fiber cohomology module. -/
theorem firstDifferential_cellular_conditional
    (layers : JointGeometry.PathLayers.Specs.Expected.layers.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D) :
    ∃ (b : ∀ p : ℕ, Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (e : ∀ p q : ℕ, object D 1 p ((p+q : ℕ) : ℤ) ≃ₗ[F₂] (Cell B p → HC F₂ (fiber B) q)),
      ∀ p : ℕ, ∃ hb : DegreewiseShortExact (tripleChains (𝟙 B.space) p),
        ∀ (q : ℕ) (x : object D 1 p ((p+q : ℕ) : ℤ)) (i : Cell B (p+1)),
          let a := (b p).repr (layerBoundary (𝟙 B.space) p hb (b (p+1) i))
          e (p+1) q (reindex (object D 1) (by norm_cast) (by push_cast; omega)
            (D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) x)) i =
            a.sum (fun j c => c • e p q x j) := by
  obtain ⟨g, b, l, e, _, _, _, _, _, hd⟩ := layers n hn B hB
  refine ⟨b, fun p q => (firstPageLayerIso (endpoint B) C p ((p+q : ℕ) : ℤ)).toLinearEquiv.trans
    (e p q), ?_⟩
  intro p
  obtain ⟨hb, he, hh⟩ := hd p
  refine ⟨hb, ?_⟩
  intro q x i
  change e (p+1) q ((firstPageLayerIso (endpoint B) C (p+1) (((p+1)+q : ℕ) : ℤ)).hom
      (reindex (object D 1) (by norm_cast) (by push_cast; omega)
        (D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) x))) i = _
  have h := firstDifferential_skeletal (endpoint B) p ((p+q : ℕ) : ℤ) (((p+1)+q : ℕ) : ℤ)
    (by push_cast; omega) D C x
  change (firstPageLayerIso (endpoint B) C (p+1) (((p+1)+q : ℕ) : ℤ)).hom _ =
    layerCoboundary (endpoint B) p q he ((firstPageLayerIso (endpoint B) C p ((p+q : ℕ) : ℤ)).hom x) at h
  erw [h]
  exact hh q _ i


section BaseComparison

open private JointGeometry.SpaceCofibers.skeletonLT_eq from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open P202Specs.CellularChains (skeletalSpace skeletalPair)
open P202Specs.CellularComparison (skeletonToSpace)

local instance cellStructure (B : BasedCW.{u}) : P202.Cellular.CWStructure B.toBasedSpace :=
  JointGeometry.SpaceCofibers.cwStructure B

private theorem baseStageSet_eq (B : BasedCW.{u}) (p : ℕ) :
    stageSet (𝟙 B.space) p = P202.Cellular.skeletonLT B.toBasedSpace p :=
  (JointGeometry.SpaceCofibers.skeletonLT_eq B p).symm

private def baseStageIso (B : BasedCW.{u}) (p : ℕ) :
    stage (𝟙 B.space) p ≅ skeletalSpace B.toBasedSpace p :=
  TopCat.isoOfHomeo (Homeomorph.setCongr (baseStageSet_eq B p))

private theorem baseStageIso_comp (B : BasedCW.{u}) (p : ℕ) :
    (baseStageIso B p).hom ≫ skeletonToSpace B.toBasedSpace p =
      stageToTotal (𝟙 B.space) p := rfl

private lemma baseLayer_eq (B : BasedCW.{u}) (p : ℕ) :
    layer (𝟙 B.space) p = skeletalPair B.toBasedSpace p := by
  have ha := baseStageSet_eq B p
  have hb := baseStageSet_eq B (p+1)
  change subspacePair (stageSet (𝟙 B.space) p) (stageSet (𝟙 B.space) (p+1)) = _
  rw [ha, hb]
  rfl

private theorem cohomology_isZero_of_homology {Y : TopCat.{u}} (k : ℤ)
    (h : IsZero (H F₂ Y k)) : IsZero (HC F₂ Y k) := by
  let ev := kronecker F₂ Y k
  have hs := ModuleCat.subsingleton_of_isZero h
  have hdual : Subsingleton (H F₂ Y k →ₗ[F₂] F₂) := ⟨fun a b => by
    ext x
    have hx : x = 0 := hs.elim x 0
    simp [hx]⟩
  have hi : Function.Injective ev :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj Y) k).1
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun _ _ => hi (hdual.elim _ _)⟩

/-- In the base filtration the only nonzero row of the first page is the
row of grading zero in the fiber direction. -/
theorem baseLayer_cohomology_isZero (B : BasedCW.{u}) (p : ℕ) (k : ℤ) (h : k ≠ p) :
    IsZero (HCR F₂ (layer (𝟙 B.space) p) k) := by
  rw [baseLayer_eq]
  let P := skeletalPair B.toBasedSpace p
  have hz : IsZero (HR F₂ P k) := by
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      exact P202.Homology.cellularRelativeVanishing B.toBasedSpace F₂ F₂ p k (by exact_mod_cast h)
    · exact (P202.RelativeSingularChains.ordinary_negative F₂ F₂ P k (by omega)).2
  let hs := ModuleCat.subsingleton_of_isZero hz
  have hdual : Subsingleton (HR F₂ P k →ₗ[F₂] F₂) := ⟨fun a b => by
    ext x
    have hx : x = 0 := hs.elim x 0
    simp [hx]⟩
  have hi : Function.Injective (layerEval P k) :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ (relativeChains F₂ P) k).1
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun _ _ => hi (hdual.elim _ _)⟩

theorem baseStage_cohomology_isZero (B : BasedCW.{u}) (p k : ℕ) (h : p ≤ k) :
    IsZero (HC F₂ (stage (𝟙 B.space) p) k) := by
  have hz := P202.Homology.CellularComparison.skeletalVanishing B.toBasedSpace F₂ F₂ p k h
  exact (cohomology_isZero_of_homology k hz).of_iso
    ((cohomologyFunctor F₂ (k : ℤ)).mapIso (baseStageIso B p).op).symm

private theorem kronecker_naturality {A Y : TopCat.{u}} (f : A ⟶ Y) (k : ℤ)
    (a : HC F₂ Y k) (z : H F₂ A k) :
    kronecker F₂ A k ((cohomologyFunctor F₂ k).map f.op a) z =
      kronecker F₂ Y k a ((homologyFunctor F₂ k).map f z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    ((chains F₂).map f) LinearMap.id k a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

private theorem cohomologyMap_injective_of_homologyMap_surjective {A Y : TopCat.{u}}
    (f : A ⟶ Y) (k : ℤ) (h : Function.Surjective ((homologyFunctor F₂ k).map f)) :
    Function.Injective ((cohomologyFunctor F₂ k).map f.op) := by
  intro a b hab
  have hi : Function.Injective (kronecker F₂ Y k) :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj Y) k).1
  apply hi
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := h z
  rw [← kronecker_naturality f k a w, ← kronecker_naturality f k b w, hab]

private theorem cohomologyMap_surjective_of_homologyMap_injective {A Y : TopCat.{u}}
    (f : A ⟶ Y) (k : ℤ) (h : Function.Injective ((homologyFunctor F₂ k).map f)) :
    Function.Surjective ((cohomologyFunctor F₂ k).map f.op) := by
  intro a
  let m := (homologyFunctor F₂ k).map f
  obtain ⟨r, hr⟩ := m.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have hs : Function.Surjective (kronecker F₂ Y k) :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj Y) k).2
  obtain ⟨b, hb⟩ := hs ((kronecker F₂ A k a).comp r)
  refine ⟨b, ?_⟩
  have hi : Function.Injective (kronecker F₂ A k) :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj A) k).1
  apply hi
  apply LinearMap.ext
  intro z
  rw [kronecker_naturality]
  change kronecker F₂ Y k b (m z) = _
  rw [show kronecker F₂ Y k b = (kronecker F₂ A k a).comp r from hb]
  change kronecker F₂ A k a (r (m.hom z)) = _
  exact congrArg (kronecker F₂ A k a) (LinearMap.congr_fun hr z)

theorem baseRestriction_isIso (B : BasedCW.{u}) (p k : ℕ) (h : k+2 ≤ p) :
    IsIso (restrictTotal (𝟙 B.space) k p) := by
  let j := stageToTotal (𝟙 B.space) p
  let T := homologyFunctor F₂ (k : ℤ)
  have hj : IsIso (T.map j) := by
    change IsIso (T.map (stageToTotal (𝟙 B.space) p))
    rw [← baseStageIso_comp B p, T.map_comp]
    have := P202.Homology.CellularComparison.skeletalStabilization B.toBasedSpace F₂ F₂ k p h
    infer_instance
  have hbij := ConcreteCategory.bijective_of_isIso (T.map j)
  change IsIso ((cohomologyFunctor F₂ (k : ℤ)).map j.op)
  let : Mono ((cohomologyFunctor F₂ (k : ℤ)).map j.op) :=
    (ModuleCat.mono_iff_injective _).mpr (cohomologyMap_injective_of_homologyMap_surjective j k hbij.2)
  let : Epi ((cohomologyFunctor F₂ (k : ℤ)).map j.op) :=
    (ModuleCat.epi_iff_surjective _).mpr (cohomologyMap_surjective_of_homologyMap_injective j k hbij.1)
  exact isIso_of_mono_of_epi _

/-- Restriction to the p-skeleton detects ordinary degree-p cohomology. -/
theorem baseRestriction_mono (B : BasedCW.{u}) (p : ℕ) :
    Mono (restrictTotal (𝟙 B.space) (p : ℤ) (p+1)) := by
  let Y := B.toBasedSpace
  let T := homologyFunctor F₂ (p : ℤ)
  let K := P202.Homology.CellularComparison.skeletalShortExact Y F₂ F₂ (p+1)
  let g := P202Specs.CellularChains.lowerMap Y (p+1)
  let i := P202Specs.CellularComparison.skeletonInclusion Y (Nat.le_succ (p+1))
  let j := skeletonToSpace Y (p+2)
  let a := (baseStageIso B (p+1)).hom
  have hz := P202.Homology.cellularRelativeVanishing Y F₂ F₂ (p+1) p (by omega)
  have hE : Epi (HomologicalComplex.homologyMap
      (P202Specs.RelativeSingularChains.inclusion (chains F₂) (skeletalPair Y (p+1))) (p : ℤ)) :=
    (K.homology_exact₂ (p : ℤ)).epi_f (hz.eq_zero_of_tgt _)
  have hgi : Epi (T.map g ≫ T.map i) := by
    rw [← T.map_comp]
    exact hE
  have : Epi (T.map i) := epi_of_epi (T.map g) _
  have hj : IsIso (T.map j) :=
    P202.Homology.CellularComparison.skeletalStabilization Y F₂ F₂ p (p+2) (by omega)
  have hj' : a ≫ i ≫ j = stageToTotal (𝟙 B.space) (p+1) := rfl
  have hE' : Epi (T.map (stageToTotal (𝟙 B.space) (p+1))) := by
    rw [← hj', T.map_comp, T.map_comp]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).mpr
    (cohomologyMap_injective_of_homologyMap_surjective _ _
      ((ModuleCat.epi_iff_surjective _).mp hE'))

private theorem baseCohomologyPiece_top (B : BasedCW.{u}) (p : ℕ) :
    cohomologyPiece (skeletalFiltration (𝟙 B.space)) p p = ⊤ := by
  rw [cohomologyPiece_skeletal]
  let j := restrictTotal (𝟙 B.space) p p
  change kernelSubobject j = ⊤
  have hz := baseStage_cohomology_isZero B p p le_rfl
  rw [hz.eq_of_tgt j 0, kernelSubobject_zero]

private theorem baseCohomologyPiece_next_bot (B : BasedCW.{u}) (p : ℕ) :
    cohomologyPiece (skeletalFiltration (𝟙 B.space)) ((p : ℤ)+1) p = ⊥ := by
  rw [cohomologyPiece_skeletal]
  let j := restrictTotal (𝟙 B.space) (p : ℤ) (p+1)
  let : Mono j := baseRestriction_mono B p
  change Subobject.mk (kernel.ι j) = ⊥
  exact Subobject.mk_eq_bot_iff_zero.mpr ((isZero_kernel_of_mono j).eq_of_src _ _)

private lemma stepBoundary_eq_of_restriction_isZero (f : X ⟶ B.space) (r p k : ℤ)
    (hr : 1 ≤ r) (h : IsZero (HC F₂ (stage f (p-r+1).toNat) (k-1))) :
    boundarySource (skeletalFiltration f) r p k = exactPart (skeletalFiltration f) p k := by
  let F := skeletalFiltration f
  let K := Cochains X
  let s := p-r+1
  let A := Cochains (stage f s.toNat)
  let ρ := cochainRestriction f s
  change F.piece p k ⊓ imageSubobject ((F.piece s (k-1)).arrow ≫ K.d (k-1) k) =
    F.piece p k ⊓ imageSubobject (K.d (k-1) k)
  apply (ModuleCat.subobjectModule _).injective
  ext x
  change x ∈ carrier (_ ⊓ _) ↔ x ∈ carrier (_ ⊓ _)
  simp only [mem_carrier_inf, mem_carrier_image]
  constructor
  · rintro ⟨hx, a, ha⟩
    exact ⟨hx, (F.piece s (k-1)).arrow a, ha⟩
  · rintro ⟨hx, a, rfl⟩
    let d := K.d (k-1) k
    have hm := piece_mem_mono F (show s ≤ p by dsimp [s]; omega) hx
    have hz : ρ.f k (d a) = 0 :=
      (mem_carrier_kernel ((cochainRestriction f s).f k) _).mp hm
    have hza : A.d (k-1) k (ρ.f (k-1) a) = 0 :=
      (ConcreteCategory.congr_hom (ρ.comm (k-1) k) a).trans hz
    have hex : A.ExactAt (k-1) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
    have hex' := (A.exactAt_iff' (i := k-2) (j := k-1) (k := k) (by simp; omega)
      (by simp)).mp hex
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex' _ hza
    have hs := P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f s) (k-2)
    have hsurj : Function.Surjective (ρ.f (k-2)) := hs.moduleCat_surjective_g
    obtain ⟨c, rfl⟩ := hsurj b
    let a' : K.X (k-1) := a - K.d (k-2) (k-1) c
    have ha' : a' ∈ carrier (F.piece s (k-1)) := by
      apply (AdvancedHomologicalAlgebra.MultiplicativePages.mem_carrier_kernel _ _).mpr
      change ρ.f (k-1) (a - K.d (k-2) (k-1) c) = 0
      have he := (ConcreteCategory.congr_hom (ρ.comm (k-2) (k-1)) c).symm
      change ρ.f (k-1) (K.d (k-2) (k-1) c) = A.d (k-2) (k-1) (ρ.f (k-2) c) at he
      erw [map_sub, he, hb, sub_self]
    obtain ⟨v, hv⟩ := (mem_carrier_iff _ _).mp ha'
    refine ⟨hx, v, ?_⟩
    change d ((F.piece s (k-1)).arrow v) = d a
    rw [hv]
    change d (a - K.d (k-2) (k-1) c) = d a
    rw [map_sub, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
    simp

private theorem baseStage_cohomology_isZero_int (B : BasedCW.{u}) (p : ℕ) (k : ℤ)
    (h : k < 0 ∨ (p : ℤ) ≤ k) : IsZero (HC F₂ (stage (𝟙 B.space) p) k) := by
  by_cases hk : k < 0
  · apply cohomology_isZero_of_homology
    exact P202.SingularChains.ordinary_negative_homology F₂ F₂ _ k hk
  · lift k to ℕ using (by omega)
    exact baseStage_cohomology_isZero B p k (by have := h.resolve_left hk; omega)

private theorem basePage_stabilized_two (B : BasedCW.{u}) (p : ℕ) :
    Stabilized (skeletalFiltration (𝟙 B.space)) 2 p p := by
  let f := 𝟙 B.space
  let F := skeletalFiltration f
  have hE : Epi (restrictTotal f (((p : ℤ)+1)-1) (((p : ℤ)+2).toNat)) := by
    have h : IsIso (restrictTotal f (p : ℤ) (p+2)) := baseRestriction_isIso B (p+2) p le_rfl
    have he : ((p : ℤ)+1)-1 = (p : ℤ) := by omega
    rw [he]
    change Epi (restrictTotal f (p : ℤ) (p+2))
    infer_instance
  have hM : Mono (restrictTotal f ((p : ℤ)+1) (((p : ℤ)+2).toNat)) :=
    baseRestriction_mono B (p+1)
  have hz : IsZero ((F.step ((p : ℤ)+2)).homology ((p : ℤ)+1)) :=
    cohomologyStep_isZero f ((p : ℤ)+2) ((p : ℤ)+1)
  have hb : IsZero (HC F₂ (stage f (((p : ℤ)-2+1).toNat)) ((p : ℤ)-1)) :=
    baseStage_cohomology_isZero_int B _ _ (by omega)
  exact ⟨stableCycles_of_step_isZero F 2 p p (by omega) hz,
    gradedImage_eq F p p _ _ (stepBoundary_eq_of_restriction_isZero f 2 p p (by omega) hb)⟩


private def baseGradedIso (B : BasedCW.{u}) (p : ℕ) :
    gradedCohomology (baseFiltration B) p p ≅ HC F₂ B.space p := by
  let F := baseFiltration B
  let A := cohomologyPiece F p p
  let A' := cohomologyPiece F ((p : ℤ)+1) p
  have ht : IsIso A.arrow :=
    (Subobject.isIso_arrow_iff_eq_top A).mpr (baseCohomologyPiece_top B p)
  have hz : IsZero (A' : ModuleCat F₂) := (isZero_zero _).of_iso
    (Subobject.isoOfEq _ _ (baseCohomologyPiece_next_bot B p) ≪≫ Subobject.botCoeIsoZero)
  let f := Subobject.ofLE _ _ (cohomologyPiece_decreasing F p p)
  exact cokernelIsoOfEq (hz.eq_of_src f 0) ≪≫ cokernelZeroIsoTarget ≪≫
    @asIso _ _ _ _ A.arrow ht

/-- The diagonal of the second page for the identity fibration computes base
cohomology with the canonical closed-representative comparison. -/
def baseSecondPageIso (B : BasedCW.{u}) (D : F03Specs.PageData (baseFiltration B))
    (p : ℕ) : object D 2 p p ≅ HC F₂ B.space p :=
  (limitIso (baseFiltration B) D 2 p p (basePage_stabilized_two B p)).iso ≪≫ baseGradedIso B p

theorem baseSecondPage_closed (B : BasedCW.{u}) (D : F03Specs.PageData (baseFiltration B))
    (p : ℕ) :
    closedToPage (baseFiltration B) D 2 p p ≫ (baseSecondPageIso B D p).hom =
      closedClass (baseFiltration B) p p ≫ (cohomologyPiece (baseFiltration B) p p).arrow := by
  let F := baseFiltration B
  let L := limitIso F D 2 p p (basePage_stabilized_two B p)
  change closedToPage F D 2 p p ≫ L.iso.hom ≫ (baseGradedIso B p).hom = _
  rw [← Category.assoc, L.representative_formula]
  unfold gradedClass baseGradedIso
  simp only [Iso.trans_hom, Category.assoc, π_comp_cokernelIsoOfEq_hom_assoc,
    ← cokernelZeroIsoTarget_inv, Iso.inv_hom_id_assoc]
  rfl

end BaseComparison

theorem baseSecondPage : SkeletalSpecs.Expected.baseSecondPage := by
  intro B D p
  exact ⟨baseSecondPageIso B D p, baseSecondPage_closed B D p⟩

theorem baseCellCoordinates_apply : SkeletalSpecs.Expected.baseCellCoordinates_apply := by
  intro B p b x i
  rfl

theorem baseFirstDifferential : SkeletalSpecs.Expected.baseFirstDifferential := by
  intro B D C p hb b x i
  let f := 𝟙 B.space
  let x₁ := (firstPageLayerIso f C p p).hom x
  have hD := firstDifferential_skeletal f p (p : ℤ) ((p+1 : ℕ) : ℤ)
    (by norm_cast) D C x
  change (firstPageLayerIso f C (p+1) (p+1 : ℕ)).hom _ =
    layerCoboundary f p 0 (skeletalTriple_shortExact f p) x₁ at hD
  dsimp only
  rw [baseCellCoordinates_apply, hD]
  have h := JointGeometry.PathLayers.layerCoboundary_evaluation f p 0 hb
    (skeletalTriple_shortExact f p) x₁ (b (p+1) i)
  let z := layerBoundary f p hb (b (p+1) i)
  let ev : HR F₂ (layer f p) p →ₗ[F₂] F₂ := layerEval (layer f p) p x₁
  let a := (b p).repr z
  change layerEval (layer f (p+1)) (p+1 : ℕ)
    (layerCoboundary f p 0 (skeletalTriple_shortExact f p) x₁) (b (p+1) i) = ev z at h
  rw [h]
  change ev z = a.sum (fun j c => c • baseCellCoordinates B p (b p) x₁ j)
  calc
    ev z = ev (a.sum fun j c => c • b p j) :=
      congrArg (fun w => ev w) (by
        simpa only [Finsupp.linearCombination_apply] using ((b p).linearCombination_repr z).symm)
    _ = _ := by
      simp only [Finsupp.sum, map_sum, map_smul]
      rfl

theorem firstQuadrant_skeletal : SkeletalSpecs.Expected.firstQuadrant_skeletal := by
  intro B n hn hB D C
  exact firstQuadrant_skeletal_conditional JointGeometry.PathLayers.layers n hn hB D C
    (skeletalLayerComparison (endpoint B))

theorem abutment_skeletal : SkeletalSpecs.Expected.abutment_skeletal := by
  intro B n hn hB D C
  exact abutment_conditional JointGeometry.PathLayers.layers JointGeometry.PathLayers.convergence
    n hn hB D C

end JointGeometry.PathSerre
