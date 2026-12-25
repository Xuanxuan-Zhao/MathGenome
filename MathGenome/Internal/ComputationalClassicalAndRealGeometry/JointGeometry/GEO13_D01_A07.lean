import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A07_ThomPreimageBordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WedgeMap
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.LinearAlgebra.Dimension.Constructions

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A07_ThomCollarPreparation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A07_ThomPreimageBordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOSplitting
namespace JointGeometry.Bordism

open EMSpaces.Specs (F₂)
open _root_.JointGeometry.GradedModule (quotientMap)
open P202Specs.AlexanderWhitney (Diagonal)
open _root_.Specs.JointGeometry.GEO13 (hilbertProduct steenrodParts bordismParts RestrictedPartition)
open scoped BigOperators DirectSum TensorProduct

private theorem series_mul_of_degreewise_equiv {A Q M : ℕ → Type*}
    [∀ d, AddCommGroup (A d)] [∀ d, Module F₂ (A d)] [∀ d, FiniteDimensional F₂ (A d)]
    [∀ d, AddCommGroup (Q d)] [∀ d, Module F₂ (Q d)] [∀ d, FiniteDimensional F₂ (Q d)]
    [∀ d, AddCommGroup (M d)] [∀ d, Module F₂ (M d)]
    (e : ∀ d, (⨁ i : Diagonal d, A i.val.1 ⊗[F₂] Q i.val.2) ≃ₗ[F₂] M d) :
    PowerSeries.mk (fun d => (Module.finrank F₂ (M d) : ℤ)) =
      PowerSeries.mk (fun d => (Module.finrank F₂ (A d) : ℤ)) *
      PowerSeries.mk (fun d => (Module.finrank F₂ (Q d) : ℤ)) := by
  apply PowerSeries.ext
  intro d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, ← (e d).finrank_eq,
    Module.finrank_directSum]
  simp only [Module.finrank_tensorProduct, Nat.cast_sum, Nat.cast_mul, PowerSeries.coeff_mk]
  exact (Finset.sum_subtype (s := Finset.HasAntidiagonal.antidiagonal d)
    (p := fun i : ℕ × ℕ => i.1 + i.2 = d) (fun _ => Finset.HasAntidiagonal.mem_antidiagonal)
    (fun i => (Module.finrank F₂ (A i.1) : ℤ) * Module.finrank F₂ (Q i.2))).symm

private theorem restrictedPartition_zero_card (allowed : Set ℕ) :
    Nat.card (RestrictedPartition allowed 0) = 1 := by
  let : Nonempty (RestrictedPartition allowed 0) :=
    ⟨⟨default, by simp⟩⟩
  exact Nat.card_unique

set_option maxHeartbeats 2000000 in
/-- The coefficient calculation from the graded tensor decomposition and the
degreewise generator count supplied by the Thom spectrum splitting. -/
theorem dimensionSeriesCoefficients_of_moSplitting
    (splitting : MOSplitting.Specs.Expected.moSplitting) :
    PowerSeries.mk (fun d => (Module.finrank F₂ (N d) : ℤ)) =
      hilbertProduct bordismParts ∧
    (∀ d : ℕ, Module.finrank F₂ (N d) = Nat.card (RestrictedPartition bordismParts d)) ∧
    Module.finrank F₂ (N 0) = 1 := by
  classical
  rcases splitting with ⟨W, S, G, g, B, C, act, Agrade, Mgrade, r, cross, β, δ,
    _, _, _, _, _, _, _, _, hFinite, hA, hM, hSplit⟩
  rcases hSplit with ⟨σ, basis, free, _, _, _, degrees, lifts⟩
  rcases lifts with ⟨x, _, _, hN⟩
  let := W.preadditive
  let := G
  let := g
  let A := OperationCoproduct.Specs.Total S W.D
  let : Ring A := MOSplitting.Specs.operationRing S W.D
  let := B
  let : Module F₂ A := Algebra.toModule
  let : Module A (MOCoalgebra.Specs.Total W) := Module.compHom _ act.toRingHom
  let : IsScalarTower F₂ A (MOCoalgebra.Specs.Total W) :=
    IsScalarTower.of_algebraMap_smul (fun t x => show act (algebraMap F₂ A t) x = t • x by
      rw [AlgHom.commutes]
      rfl)
  let Qgrade (d : ℕ) := (Mgrade d).map (quotientMap (A := A) Agrade)
  let (d : ℕ) : FiniteDimensional F₂ (Agrade d) := (hFinite d).1
  let (d : ℕ) : FiniteDimensional F₂ (Mgrade d) := (hFinite d).2
  let (d : ℕ) : FiniteDimensional F₂ (Qgrade d) := by
    dsimp [Qgrade]
    infer_instance
  have product := series_mul_of_degreewise_equiv (A := fun d => Agrade d)
    (Q := fun d => Qgrade d) (M := fun d => Mgrade d)
    (fun d => (degrees d).choose)
  rw [hM, hA] at product
  have quotientSeries := (_root_.JointGeometry.GEO13.hilbertProduct_bordism_cancel _).mp product
  have bordismSeries : PowerSeries.mk (fun d => (Module.finrank F₂ (N d) : ℤ)) =
      hilbertProduct bordismParts := by
    calc
      _ = PowerSeries.mk (fun d => (Module.finrank F₂ (Qgrade d) : ℤ)) :=
        congrArg PowerSeries.mk (funext fun d => congrArg (fun n : ℕ => (n : ℤ)) (hN d))
      _ = _ := quotientSeries
  have count (d : ℕ) :
      Module.finrank F₂ (N d) = Nat.card (RestrictedPartition bordismParts d) := by
    have h := congrArg (PowerSeries.coeff d) bordismSeries
    rw [PowerSeries.coeff_mk] at h
    exact Int.ofNat_inj.mp
      (h.trans (_root_.JointGeometry.GEO13.coeff_hilbertProduct_eq_partition_card _ _))
  exact ⟨bordismSeries, count, (count 0).trans (restrictedPartition_zero_card _)⟩

private theorem smallBordismParts : (2 : ℕ) ∈ bordismParts ∧ (5 : ℕ) ∈ bordismParts := by
  have bound (k : ℕ) (hk : 2 ≤ k) : 8 ≤ (2 : ℕ) ^ (k + 1) :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega : 3 ≤ k + 1)
  constructor <;> refine ⟨by decide, ?_⟩ <;> rintro ⟨k, hk⟩ <;>
    change (2 : ℕ) ^ (k + 1) - 1 = _ at hk <;>
    rcases k with _ | _ | k
  all_goals first | contradiction | have h := bound (k + 2) (by omega); omega

private theorem restrictedPartition_nonempty_of_ne_one_three (d : ℕ)
    (h₁ : d ≠ 1) (h₃ : d ≠ 3) : Nonempty (RestrictedPartition bordismParts d) := by
  obtain ⟨h₂, h₅⟩ := smallBordismParts
  by_cases he : d % 2 = 0
  · let parts := Multiset.replicate (d / 2) (2 : ℕ)
    have hsum : parts.sum = d := by
      simp [parts]
      omega
    refine ⟨⟨Nat.Partition.ofSums d parts hsum, fun i hi => ?_⟩⟩
    rw [Nat.Partition.ofSums_parts] at hi
    have hmem := Multiset.mem_filter.mp hi
    rwa [Multiset.eq_of_mem_replicate hmem.1]
  · let parts := (5 : ℕ) ::ₘ Multiset.replicate ((d - 5) / 2) 2
    have hsum : parts.sum = d := by
      simp [parts]
      omega
    refine ⟨⟨Nat.Partition.ofSums d parts hsum, fun i hi => ?_⟩⟩
    rw [Nat.Partition.ofSums_parts] at hi
    rcases Multiset.mem_cons.mp (Multiset.mem_filter.mp hi).1 with rfl | hi
    · exact h₅
    · rwa [Multiset.eq_of_mem_replicate hi]

/-- Given the splitting, only degrees one and three need a separate
finite-dimensionality argument. All other degrees have a partition and
therefore positive finrank. -/
theorem dimensionSeries_iff_finiteDimensional_one_three
    (splitting : MOSplitting.Specs.Expected.moSplitting) :
    Specs.Expected.dimensionSeries ↔
      FiniteDimensional F₂ (N 1) ∧ FiniteDimensional F₂ (N 3) := by
  constructor
  · intro h
    exact ⟨h.1 1, h.1 3⟩
  · rintro ⟨h₁, h₃⟩
    have coefficients := dimensionSeriesCoefficients_of_moSplitting splitting
    refine ⟨fun d => ?_, coefficients⟩
    by_cases hd₁ : d = 1
    · subst d
      exact h₁
    by_cases hd₃ : d = 3
    · subst d
      exact h₃
    have := restrictedPartition_nonempty_of_ne_one_three d hd₁ hd₃
    apply Module.finite_of_finrank_pos (R := F₂)
    rw [coefficients.2.1 d]
    exact Nat.card_pos

private theorem restrictedPartition_isEmpty_of_one_or_three {d : ℕ}
    (hd : d = 1 ∨ d = 3) : IsEmpty (RestrictedPartition bordismParts d) := by
  refine ⟨fun p => ?_⟩
  have hd_le : d ≤ 3 := by omega
  have all_twos (i : ℕ) (hi : i ∈ p.val.parts) : i = 2 := by
    have hi_le := Nat.Partition.le_of_mem_parts hi
    obtain ⟨hi_pos, hi_not_steenrod⟩ := p.property i hi
    have hi_ne_one : i ≠ 1 := by
      rintro rfl
      exact hi_not_steenrod ⟨0, rfl⟩
    have hi_ne_three : i ≠ 3 := by
      rintro rfl
      exact hi_not_steenrod ⟨1, rfl⟩
    omega
  have hsum := p.val.parts_sum
  rw [Multiset.eq_replicate_card.mpr all_twos, Multiset.sum_replicate] at hsum
  simp only [nsmul_eq_mul] at hsum
  omega

private theorem bordismFinrank_one_or_three
    (splitting : MOSplitting.Specs.Expected.moSplitting) {d : ℕ} (hd : d = 1 ∨ d = 3) :
    Module.finrank F₂ (N d) = 0 := by
  have := restrictedPartition_isEmpty_of_one_or_three hd
  rw [(dimensionSeriesCoefficients_of_moSplitting splitting).2.1 d, Nat.card_of_isEmpty]

/-- The remaining geometric claim is that both zero-coefficient groups vanish. -/
theorem dimensionSeries_iff_subsingleton_one_three
    (splitting : MOSplitting.Specs.Expected.moSplitting) :
    Specs.Expected.dimensionSeries ↔ Subsingleton (N 1) ∧ Subsingleton (N 3) := by
  rw [dimensionSeries_iff_finiteDimensional_one_three splitting]
  constructor
  · rintro ⟨h₁, h₃⟩
    exact ⟨(Module.finrank_zero_iff (R := F₂)).mp (bordismFinrank_one_or_three splitting (Or.inl rfl)),
      (Module.finrank_zero_iff (R := F₂)).mp (bordismFinrank_one_or_three splitting (Or.inr rfl))⟩
  · rintro ⟨h₁, h₃⟩
    exact ⟨inferInstance, inferInstance⟩

section SpectrumComparison

open CategoryTheory
open MOCoalgebra.Specs (StableModel)
open Spectra.Specs
open StableWedges.Specs (productSpectrum)
open WedgeMap.Specs (summands)
open MOSplitting.Specs (Generator)
open Telescope.Specs (localizedPi localized)

private theorem thomHomotopyEquiv
    (productPi : WedgeMap.Specs.Expected.productHomotopy.{0})
    (W : StableModel) (r : ℕ → ℕ)
    (f : stableMap W.E (productSpectrum (summands W.D (Sigma.fst : Generator r → ℕ))))
    (hf : IsIso f) (d : ℕ) :
    Nonempty (stablePi W.E.obj (d : ℤ) ≃+ ({i : Generator r // (i.fst : ℤ) = (d : ℤ)} → F₂)) := by
  let P := productSpectrum (summands W.D (Sigma.fst : Generator r → ℕ))
  let f' : localized W.E ⟶ localized P := f
  let : IsIso f' := hf
  let comparison : stableLocalization ⋙ localizedPi (d : ℤ) ≅
      convenientStages.ι ⋙ stablePiFunctor (d : ℤ) :=
    Localization.fac (convenientStages.ι ⋙ stablePiFunctor (d : ℤ))
      (W := convenientStableEquivalence) (fun _ _ _ h => h (d : ℤ)) convenientStableEquivalence.Q
  let fromIso : stablePi W.E.obj (d : ℤ) ≃+ stablePi P.obj (d : ℤ) :=
    ((comparison.app W.E).symm ≪≫ (localizedPi (d : ℤ)).mapIso (asIso f') ≪≫
      comparison.app P).addCommGroupIsoToAddEquiv
  obtain ⟨_, toCoordinates, _⟩ := productPi W.D (Sigma.fst : Generator r → ℕ) (d : ℤ)
  exact ⟨fromIso.trans toCoordinates⟩

set_option maxHeartbeats 2000000 in
/-- The splitting already gives vanishing of stable Thom homotopy in both
degrees with zero partition count. -/
theorem exists_thomModel_with_trivial_lowDegreeHomotopy
    (splitting : MOSplitting.Specs.Expected.moSplitting) :
    ∃ W : StableModel, ∀ d : ℕ, d = 1 ∨ d = 3 → Subsingleton (stablePi W.E.obj (d : ℤ)) := by
  have zeroRank (d : ℕ) (hd : d = 1 ∨ d = 3) : Module.finrank F₂ (N d) = 0 :=
    bordismFinrank_one_or_three splitting hd
  rcases splitting with ⟨W, S, G, g, B, C, act, Agrade, Mgrade, r, cross, β, δ,
    _, _, _, _, _, _, _, _, _, _, _, hSplit⟩
  rcases hSplit with ⟨σ, basis, free, _, _, _, _, lifts⟩
  rcases lifts with ⟨x, _, realizes, hN⟩
  rcases realizes with ⟨_, _, C, c, h, f, _, _, _, _, _, _, hf⟩
  refine ⟨W, fun d hd => ?_⟩
  obtain ⟨coordinates⟩ := thomHomotopyEquiv WedgeMap.productHomotopy W _ f hf d
  have emptyFiber {r : ℕ → ℕ} (ranks : ∀ j, Module.finrank F₂ (N j) = r j) :
      IsEmpty {i : Generator r // (i.fst : ℤ) = (d : ℤ)} := by
    refine ⟨fun ⟨⟨j, i⟩, hj⟩ => ?_⟩
    have h : j = d := Int.natCast_inj.mp hj
    subst j
    have hr := (ranks d).symm.trans (zeroRank d hd)
    exact (Nat.not_lt_zero i.val) (hr ▸ i.isLt)
  have := emptyFiber hN
  exact coordinates.injective.subsingleton

end SpectrumComparison

section StageComparison

open CategoryTheory Limits
open MO.Specs PTCollapse.Specs Spectra.Specs
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative)
open private castLoop castLoop_mapSuspend stableClass_formula onePieceDiffeomorph
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private finiteDiffeomorph_trans from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private noncomputable abbrev thomTail (maps : StructureMaps) (d : ℕ) :=
  stablePiDiagram (thomSpectrum maps) (d : ℤ)

private theorem thomTailDegree (d k : ℕ) :
    d + (tailStart (d : ℤ) + k) = excessDegree (d : ℤ) + k + 2 := by
  have := tail_degree (d : ℤ) k
  omega

private noncomputable def thomTailClass {d k : ℕ} (maps : StructureMaps)
    (f : CubicalLoop (d + (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k))) :
    (thomTail maps d).obj k :=
  Additive.ofMul (Quotient.mk'' (castLoop (thomTailDegree d k) rfl f))

private theorem castLoop_homotopic_iff {a b : ℕ} {X : BasedSpace.{0}} (hab : a = b)
    {f g : CubicalLoop a X} :
    GenLoop.Homotopic (castLoop hab rfl f) (castLoop hab rfl g) ↔ GenLoop.Homotopic f g := by
  cases hab
  rfl

private theorem castLoop_const {a b : ℕ} {X : BasedSpace.{0}} (hab : a = b) :
    castLoop hab rfl (GenLoop.const : CubicalLoop a X) = GenLoop.const := by
  cases hab
  rfl

private theorem thomTailClass_succ {d k : ℕ} (maps : StructureMaps)
    {f : CubicalLoop (d + (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k))}
    {g : CubicalLoop (d + (tailStart (d : ℤ) + (k + 1)))
      (thomStage (tailStart (d : ℤ) + (k + 1)))}
    (h : GenLoop.Homotopic (mapLoop (maps (tailStart (d : ℤ) + k)) (suspendLoop f)) g) :
    (thomTail maps d).map (homOfLE (Nat.le_succ k)) (thomTailClass maps f) =
      thomTailClass maps g := by
  let cd := castLoop (X := thomStage (tailStart (d : ℤ) + (k + 1))) (thomTailDegree d (k + 1)) rfl
  dsimp only [thomTail, stablePiDiagram]
  rw [Functor.ofSequence_map_homOfLE_succ]
  change Additive.ofMul (Quotient.mk'' (mapLoop (maps (tailStart (d : ℤ) + k))
    (suspendLoop (castLoop (thomTailDegree d k) rfl f)))) =
      Additive.ofMul (Quotient.mk'' (cd g))
  rw [← castLoop_mapSuspend (thomTailDegree d k) rfl rfl _ _ HEq.rfl]
  exact congrArg Additive.ofMul
    (Quotient.sound ((castLoop_homotopic_iff (thomTailDegree d (k + 1))).mpr h))

private theorem thomTailClass_eventually_zero {d k : ℕ} (maps : StructureMaps)
    (f : CubicalLoop (d + (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k)))
    (h : stableClass maps (by omega : tailStart (d : ℤ) ≤ tailStart (d : ℤ) + k) f = 0) :
    ∃ (m : ℕ) (hm : k ≤ m), (thomTail maps d).map (homOfLE hm) (thomTailClass maps f) = 0 := by
  have hι : colimit.ι (thomTail maps d) k (thomTailClass maps f) =
      colimit.ι (thomTail maps d) k 0 := by
    have hleft : (colimit.ι (thomTail maps d) k).hom (thomTailClass maps f) =
        stableClass maps (by omega : tailStart (d : ℤ) ≤ tailStart (d : ℤ) + k) f :=
      (stableClass_formula maps _ (by omega) rfl (thomTailDegree d k) f).symm
    exact (hleft.trans h).trans (map_zero (colimit.ι (thomTail maps d) k).hom).symm
  obtain ⟨m, fkm, hf⟩ := ((colimit.isColimit (thomTail maps d)).eq_iff' _ _).mp hι
  refine ⟨m, leOfHom fkm, ?_⟩
  have hmor : homOfLE (leOfHom fkm) = fkm := Subsingleton.elim _ _
  rw [hmor]
  exact hf.trans (map_zero ((thomTail maps d).map fkm).hom)

private theorem thomTailClass_eq_zero_iff {d k : ℕ} (maps : StructureMaps)
    (f : CubicalLoop (d + (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k))) :
    thomTailClass maps f = 0 ↔ GenLoop.Homotopic f GenLoop.const := by
  have eq_const : thomTailClass maps (GenLoop.const :
      CubicalLoop (d + (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k))) = 0 := by
    change Additive.ofMul (Quotient.mk'' (castLoop (thomTailDegree d k)
      (rfl : thomStage (tailStart (d : ℤ) + k) = thomStage (tailStart (d : ℤ) + k))
      (GenLoop.const : CubicalLoop (d + (tailStart (d : ℤ) + k))
        (thomStage (tailStart (d : ℤ) + k))))) = _
    rw [castLoop_const]
    rfl
  rw [← eq_const]
  exact Quotient.eq.trans (castLoop_homotopic_iff (thomTailDegree d k))

set_option maxHeartbeats 2000000 in
private theorem realize_stabilized_thomTailClass {d k m : ℕ} (maps : StructureMaps)
    (hm : UsesLineStabilization maps) (hkm : k ≤ m) {A : Representative d}
    {E : Embedded d (tailStart (d : ℤ) + k)}
    {f : CubicalLoop (d + (tailStart (d : ℤ) + k)) (thomStage (tailStart (d : ℤ) + k))}
    (he : IsRealization E A.manifold) (hf : IsEmbeddedCollapse E f) :
    ∃ (F : Embedded d (tailStart (d : ℤ) + m))
      (g : CubicalLoop (d + (tailStart (d : ℤ) + m)) (thomStage (tailStart (d : ℤ) + m))),
      IsRealization F A.manifold ∧ IsEmbeddedCollapse F g ∧
        (thomTail maps d).map (homOfLE hkm) (thomTailClass maps f) = thomTailClass maps g := by
  induction m, hkm using Nat.le_induction with
  | base =>
    exact ⟨E, f, he, hf, by simp⟩
  | succ m hkm ih =>
    obtain ⟨F, g, ⟨e⟩, hg, hclass⟩ := ih
    obtain ⟨G, hG⟩ := PTCollapse.Closed.zeroStabilization_exists F
    obtain ⟨u, hu⟩ := PTCollapse.gaussCollapseExists G
    have hcollapse := PTCollapse.Closed.gaussCollapse_isEmbeddedCollapse hu
    have hhom := PTCollapse.stabilization maps hm hG hg hcollapse
    obtain ⟨_, e', _⟩ := hG
    refine ⟨G, u, ⟨finiteDiffeomorph_trans e (onePieceDiffeomorph e')⟩, hcollapse, ?_⟩
    rw [← homOfLE_comp hkm (Nat.le_succ m), Functor.map_comp]
    change (thomTail maps d).map (homOfLE (Nat.le_succ m))
      ((thomTail maps d).map (homOfLE hkm) (thomTailClass maps f)) = _
    rw [hclass]
    exact thomTailClass_succ maps hhom

/-- A representative with trivial stable collapse has an embedded collapse
which is already nullhomotopic at a single Thom rank. -/
theorem exists_nullhomotopic_collapse_of_collapseHom_eq_zero
    {d : ℕ} (maps : StructureMaps) (hm : UsesLineStabilization maps) (A : Representative d)
    (hzero : PTCollapse.collapseHom d maps hm (classOf A) = 0) :
    ∃ (m : ℕ) (F : Embedded d m) (g : CubicalLoop (d + m) (thomStage m)),
      IsRealization F A.manifold ∧ IsEmbeddedCollapse F g ∧
        GenLoop.Homotopic g GenLoop.const := by
  obtain ⟨⟨n, hn, E, f, he, hGauss, _⟩, _⟩ :=
    (PTCollapse.descends d maps hm).choose_spec.2.2 A
  have hf := PTCollapse.Closed.gaussCollapse_isEmbeddedCollapse hGauss
  have hclass := (PTCollapse.collapseHom_classOf maps hm hn A he hf).symm.trans hzero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨m, hkm, hmap⟩ := thomTailClass_eventually_zero maps f hclass
  obtain ⟨F, g, hF, hg, hstable⟩ := realize_stabilized_thomTailClass maps hm hkm he hf
  exact ⟨_, F, g, hF, hg, (thomTailClass_eq_zero_iff maps g).mp (hstable.symm.trans hmap)⟩

/-- In the two exceptional degrees every geometric representative has a
nullhomotopic collapse at some Thom rank. -/
theorem exists_nullhomotopic_collapse_of_lowDegree
    (splitting : MOSplitting.Specs.Expected.moSplitting)
    {d : ℕ} (hd : d = 1 ∨ d = 3) (A : Representative d) :
    ∃ (m : ℕ) (F : Embedded d m) (g : CubicalLoop (d + m) (thomStage m)),
      IsRealization F A.manifold ∧ IsEmbeddedCollapse F g ∧ GenLoop.Homotopic g GenLoop.const := by
  obtain ⟨W, hW⟩ := exists_thomModel_with_trivial_lowDegreeHomotopy splitting
  have hzero : PTCollapse.collapseHom d W.maps W.geometricStructure (classOf A) = 0 :=
    (hW d hd).elim _ _
  exact exists_nullhomotopic_collapse_of_collapseHom_eq_zero W.maps W.geometricStructure A hzero

end StageComparison

section FiniteThomHomotopy

open MO.Specs Spectra.Specs UniversalBundle
open ThomNullbordism.Specs (pointInCube openTubeImage)
open scoped unitInterval
open private finiteToUniversal_closedEmbedding from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

open private advance isClosedEmbedding_advance closedEmbeddingIncludeThom from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private advanceThom_universal finiteToUniversal_pushDisk_castLE
  coordinateMatrix pushDisk from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- A based nullhomotopy in a universal Thom stage lifts as a whole to one
finite stage. The lift is constant in time on both end collars and sends
the side faces of the cube to the basepoint. -/
theorem exists_collared_finiteThom_nullhomotopy_ge {q n : ℕ} (m : ℕ)
    {f : CubicalLoop q (thomStage n)} (h : GenLoop.Homotopic f GenLoop.const) :
    ∃ (N : ℕ) (g : CubicalLoop q (finiteThomStage n N))
      (H : C(I × (Fin q → I), finiteThomStage n N)),
      m ≤ N ∧ (∀ x, finiteToUniversalThom n N (g x) = f x) ∧
      (∀ (t : I), (t : ℝ) ≤ 1 / 3 → ∀ x, H (t, x) = g x) ∧
      (∀ (t : I), 2 / 3 ≤ (t : ℝ) → ∀ x, H (t, x) = (finiteThomStage n N).point) ∧
      ∀ (t : I) (x : Fin q → I), x ∈ Cube.boundary (Fin q) →
        H (t, x) = (finiteThomStage n N).point := by
  obtain ⟨h⟩ := h
  let H : C(I × (Fin q → I), UniversalThom n) := h.toHomotopy.toContinuousMap
  obtain ⟨K, J₀, hJ₀⟩ := Grassmann.finiteStageThom n _ H
  let N := max K m
  let i : C(FiniteThom n (Fin K), FiniteThom n (Fin N)) :=
    ⟨advance (includeThom n) (le_max_left K m),
      (isClosedEmbedding_advance (includeThom n) (closedEmbeddingIncludeThom n) _).continuous⟩
  let J := i.comp J₀
  have hJ (x : I × (Fin q → I)) : finiteToUniversalThom n N (J x) = H x :=
    (advanceThom_universal (le_max_left K m) (J₀ x)).trans (hJ₀ x)
  have injective := (finiteToUniversal_closedEmbedding n N).injective
  have hfirst (x : Fin q → I) : finiteToUniversalThom n N (J (0, x)) = f x :=
    (hJ (0, x)).trans (h.toHomotopy.apply_zero x)
  have hlast (x : Fin q → I) : J (1, x) = (finiteThomStage n N).point := by
    apply injective
    exact (hJ (1, x)).trans (h.toHomotopy.apply_one x)
  have hside (t : I) (x : Fin q → I) (hx : x ∈ Cube.boundary (Fin q)) :
      J (t, x) = (finiteThomStage n N).point := by
    apply injective
    exact (hJ (t, x)).trans ((h.eq_fst t hx).trans (GenLoop.boundary f x hx))
  let g : CubicalLoop q (finiteThomStage n N) :=
    ⟨J.comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩, hside 0⟩
  let time (t : I) : I := Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)
  have ht : Continuous time := by
    exact continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  let L : C(I × (Fin q → I), finiteThomStage n N) :=
    J.comp ⟨fun p => (time p.1, p.2), (ht.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨N, g, L, le_max_right K m, hfirst, ?_, ?_, ?_⟩
  · intro t h₀ x
    change J (time t, x) = J (0, x)
    rw [show time t = 0 from Set.projIcc_of_le_left zero_le_one (by linarith)]
  · intro t h₁ x
    change J (time t, x) = _
    rw [show time t = 1 from Set.projIcc_of_right_le zero_le_one (by linarith)]
    exact hlast x
  · intro t x hx
    exact hside (time t) x hx

open PTCollapse.Specs
open RelativeSmoothing (zeroSection)
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative)

open SmoothManifolds.EuclideanTubularData (NormalTotal normalZero normalAddition)
open scoped Matrix
open private squaredLength_eq_dotProduct normalMap_length from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed

private def collapseSquaredLength {D : Type} (length : D → ℝ) :
    BasedCollapse (fun x => length x = 1) → ℝ :=
  Quot.lift (Sum.elim (fun _ => 1) length) (by
    rintro (a | a) (b | b) ⟨ha, hb⟩
    · rfl
    · exact hb.symm
    · exact ha
    · exact ha.trans hb.symm)

private theorem squaredLength_zero_iff {q : ℕ} (v : Fin q → ℝ) :
    squaredLength v = 0 ↔ v = 0 := by
  rw [squaredLength_eq_dotProduct]
  exact dotProduct_self_eq_zero

private theorem finiteThom_mem_zeroSection_iff (n N : ℕ) (x : FiniteThom n (Fin N)) :
    x ∈ zeroSection n N ↔ collapseSquaredLength (universalSquaredLength n)
      (finiteToUniversalThom n N x) = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    change squaredLength z.val.val.2 = 0
    exact (squaredLength_zero_iff _).mpr hz
  · induction x using Quot.ind with
    | mk z =>
      rcases z with _ | z
      · change (1 : ℝ) = 0 → _
        exact fun h => (one_ne_zero h).elim
      · intro h
        change squaredLength z.val.val.2 = 0 at h
        exact ⟨z, (squaredLength_zero_iff _).mp h, rfl⟩

/-- The zero section on the lifted initial end cuts out the original
embedded manifold in cube coordinates, regardless of the finite lift. -/
theorem zeroSection_preimage_of_lifted_collapse {d n M N : ℕ}
    {E : Embedded d n} {G : GaussMap E} {U : Placement E} {A : NormalMap G M}
    {f : CubicalLoop (d + n) (thomStage n)}
    {g : CubicalLoop (d + n) (finiteThomStage n N)}
    (hf : IsCollapse U A f) (hg : ∀ x, finiteToUniversalThom n N (g x) = f x) :
    g ⁻¹' zeroSection n N = cubePoint U.extent ⁻¹' E.carrier := by
  ext x
  change g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier
  refine (finiteThom_mem_zeroSection_iff n N (g x)).trans ?_
  rw [hg x]
  constructor
  · intro hx
    have h : ∃ z : NormalTotal E.manifold Subtype.val, squaredLength z.val.2 < U.radius ^ 2 ∧
        cubePoint U.extent x = normalAddition E.manifold Subtype.val z := by
      by_contra hn
      rw [hf.2 x hn] at hx
      exact one_ne_zero hx
    obtain ⟨z, hz, hcoord⟩ := h
    obtain ⟨p, _, hp, hpoint⟩ := hf.1 x z hz.le hcoord
    rw [hpoint] at hx
    change squaredLength p.val.val.2 = 0 at hx
    rw [hp, squaredLength_smul, normalMap_length A] at hx
    have hr : U.radius⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero U.radius_pos.ne')
    have hz0 := (squaredLength_zero_iff _).mp ((mul_eq_zero.mp hx).resolve_left hr)
    rw [hcoord]
    simp [normalAddition, hz0]
  · intro hx
    let z := normalZero E.manifold Subtype.val ⟨cubePoint U.extent x, hx⟩
    have hz : squaredLength z.val.2 ≤ U.radius ^ 2 := by
      change squaredLength (0 : Fin (d + n) → ℝ) ≤ _
      rw [(squaredLength_zero_iff _).mpr rfl]
      exact sq_nonneg _
    have hcoord : cubePoint U.extent x = normalAddition E.manifold Subtype.val z := by
      simp [z, normalAddition, normalZero]
    obtain ⟨p, _, hp, hpoint⟩ := hf.1 x z hz hcoord
    rw [hpoint]
    change squaredLength p.val.val.2 = 0
    rw [hp, squaredLength_smul, normalMap_length A, (squaredLength_zero_iff _).mpr (rfl : z.val.2 = 0),
      mul_zero]

open private gauss inclusionNormalMap projectorMatrix from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private isometric_squaredLength from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- A nullhomotopic collapse can use the orthogonal normal projector of
the embedded manifold as its classifying map. The finite-stage homotopy
can be taken in an ambient dimension at least that of the embedding. -/
theorem exists_collared_gauss_nullhomotopy_of_lowDegree
    (splitting : MOSplitting.Specs.Expected.moSplitting) {d : ℕ}
    (hd : d = 1 ∨ d = 3) (A : Representative d) :
    ∃ (n : ℕ) (E : Embedded d n) (U : Placement E)
      (f : CubicalLoop (d + n) (thomStage n)) (N : ℕ)
      (g : CubicalLoop (d + n) (finiteThomStage n N))
      (H : C(I × (Fin (d + n) → I), finiteThomStage n N)),
      IsRealization E A.manifold ∧ IsCollapse U (inclusionNormalMap (gauss E)) f ∧
      d + n ≤ N ∧ (∀ x, finiteToUniversalThom n N (g x) = f x) ∧
      (∀ (t : I), (t : ℝ) ≤ 1 / 3 → ∀ x, H (t, x) = g x) ∧
      (∀ (t : I), 2 / 3 ≤ (t : ℝ) → ∀ x, H (t, x) = (finiteThomStage n N).point) ∧
      ∀ (t : I) (x : Fin (d + n) → I), x ∈ Cube.boundary (Fin (d + n)) →
        H (t, x) = (finiteThomStage n N).point := by
  obtain ⟨n, E, l, hE, hl, hnull⟩ := exists_nullhomotopic_collapse_of_lowDegree splitting hd A
  obtain ⟨U⟩ := PTCollapse.Closed.placementExists E
  obtain ⟨f, hf⟩ := PTCollapse.Closed.collapseExists U (inclusionNormalMap (gauss E))
  have hfl := PTCollapse.Closed.tubeAndNormalIndependence
    (show IsEmbeddedCollapse E f from ⟨gauss E, U, d + n, _, hf⟩) hl
  obtain ⟨N, g, H, hN, hg, h₀, h₁, hside⟩ :=
    exists_collared_finiteThom_nullhomotopy_ge (d + n) (hfl.trans hnull)
  exact ⟨n, E, U, f, N, g, H, hE, hf, hN, hg, h₀, h₁, hside⟩

open scoped Matrix.Norms.Elementwise
open Set Topology

/-- On the initial tube the finite-stage coordinates are the rescaled
normal vector and conjugated orthogonal projector, with the quotient
scaling factor written explicitly. -/
theorem gauss_lift_coordinates {d n N : ℕ} {E : Embedded d n} {U : Placement E}
    {f : CubicalLoop (d + n) (thomStage n)}
    {g : CubicalLoop (d + n) (finiteThomStage n N)}
    (hf : IsCollapse U (inclusionNormalMap (gauss E)) f)
    (hg : ∀ x, finiteToUniversalThom n N (g x) = f x) (hN : d + n ≤ N)
    (x : Fin (d + n) → I) (z : NormalTotal E.manifold Subtype.val)
    (hz : squaredLength z.val.2 ≤ U.radius ^ 2)
    (hx : cubePoint U.extent x = normalAddition E.manifold Subtype.val z) :
    let J := (coordinateMatrix (Fin.castLEEmb hN)).val
    let v := U.radius⁻¹ • z.val.2
    let a := 1 - squaredLength v
    RelativeSmoothing.coordinates (g x) =
      (a, a • (J * projectorMatrix E z.val.1 * Jᵀ), a • (J *ᵥ v)) := by
  dsimp only
  obtain ⟨p, hp, hv, he⟩ := hf.1 x z hz hx
  let J := coordinateMatrix (Fin.castLEEmb hN)
  have hclass : g x = diskClass onSphere (pushDisk J p) := by
    apply (finiteToUniversal_closedEmbedding n N).injective
    exact (hg x).trans (he.trans (finiteToUniversal_pushDisk_castLE hN p).symm)
  have hp' : p.val.val.1.val = projectorMatrix E z.val.1 :=
    congrArg Subtype.val hp
  have hv' : p.val.val.2 = U.radius⁻¹ • z.val.2 := by
    rw [hv]
    congr 1
    have hmem : z.val.2 ∈ plane ((gauss E).toContinuousMap z.val.1) :=
      ((gauss E).plane_eq z.val.1).symm ▸ z.property
    exact (memPlane _ _).mp hmem
  rw [hclass]
  change (1 - squaredLength (J.val *ᵥ p.val.val.2),
    (1 - squaredLength (J.val *ᵥ p.val.val.2)) • (J.val * p.val.val.1.val * J.valᵀ),
    (1 - squaredLength (J.val *ᵥ p.val.val.2)) • (J.val *ᵥ p.val.val.2)) = _
  rw [isometric_squaredLength J, hp', hv']

private theorem cubePoint_pointInCube {q : ℕ} {L : ℝ} (hL : 0 < L)
    {y : Fin q → ℝ} (hy : ∀ i, |y i| ≤ L) :
    cubePoint L (pointInCube L y) = y := by
  funext i
  obtain ⟨h₀, h₁⟩ := abs_le.mp (hy i)
  have h : (y i / L + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hl : -1 ≤ y i / L := (le_div_iff₀ hL).mpr (by simpa using h₀)
    have hr : y i / L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using h₁)
    constructor <;> linarith
  simp only [cubePoint, pointInCube, Set.projIcc_of_mem zero_le_one h]
  field_simp
  ring

/-- At an initial zero the derivative of the finite-stage vector coordinate
along a normal line is the included, rescaled normal vector. -/
theorem gauss_lift_vector_deriv_normal {d n N : ℕ} {E : Embedded d n} {U : Placement E}
    {f : CubicalLoop (d + n) (thomStage n)}
    {g : CubicalLoop (d + n) (finiteThomStage n N)}
    (hf : IsCollapse U (inclusionNormalMap (gauss E)) f)
    (hg : ∀ x, finiteToUniversalThom n N (g x) = f x) (hN : d + n ≤ N)
    (p : E.carrier) (w : JointGeometry.Smooth.normalFiber E.manifold Subtype.val p) :
    HasDerivAt (fun t : ℝ => (RelativeSmoothing.coordinates
      (g (pointInCube U.extent (p.val + t • w.val)))).2.2)
      ((coordinateMatrix (Fin.castLEEmb hN)).val *ᵥ (U.radius⁻¹ • w.val)) 0 := by
  let J := (coordinateMatrix (Fin.castLEEmb hN)).val
  let v := U.radius⁻¹ • w.val
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have ha : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * squaredLength v) 0 0 := by
    simpa only [Pi.sub_apply, zero_mul, sub_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hpow.mul_const (squaredLength v))
  have hw : HasDerivAt (fun t : ℝ => t • (J *ᵥ v)) (J *ᵥ v) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (J *ᵥ v)
  have hp : HasDerivAt (fun t : ℝ => (1 - t ^ 2 * squaredLength v) •
      (t • (J *ᵥ v))) (J *ᵥ v) 0 := by
    simpa only [Pi.smul_apply, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, one_smul,
      zero_smul, add_zero] using ha.fun_smul hw
  apply hp.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => t ^ 2 * squaredLength w.val) :=
    (continuous_id.pow 2).mul continuous_const
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 * squaredLength w.val < U.radius ^ 2 :=
    (isOpen_lt hc continuous_const).mem_nhds (by
      change (0 : ℝ) ^ 2 * squaredLength w.val < U.radius ^ 2
      simpa using pow_pos U.radius_pos 2)
  filter_upwards [hsmall] with t ht
  let z : NormalTotal E.manifold Subtype.val :=
    ⟨(p, t • w.val), (JointGeometry.Smooth.normalFiber E.manifold Subtype.val p).smul_mem
      t w.property⟩
  have hz : squaredLength z.val.2 ≤ U.radius ^ 2 := by
    change squaredLength (t • w.val) ≤ _
    rw [squaredLength_smul]
    exact ht.le
  have hpos : cubePoint U.extent (pointInCube U.extent (p.val + t • w.val)) =
      normalAddition E.manifold Subtype.val z := by
    apply cubePoint_pointInCube U.extent_pos
    exact fun i => (U.inside z hz i).le
  have heq := congrArg (fun x : RelativeSmoothing.ThomCoordinates N => x.2.2)
    (gauss_lift_coordinates hf hg hN _ z hz hpos)
  change _ = (1 - squaredLength (U.radius⁻¹ • (t • w.val))) •
    (J *ᵥ (U.radius⁻¹ • (t • w.val))) at heq
  change _ = (1 - t ^ 2 * squaredLength v) • (t • (J *ᵥ v))
  rw [heq, smul_comm U.radius⁻¹ t w.val, squaredLength_smul, Matrix.mulVec_smul]

open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.EuclideanTubular (ambient_extension_of_smooth)
open Filter
open scoped ContDiff
open private tube innerImage_open ClosedDisk closedDisk_mem_tube
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open private ambientBaseExtension from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Tube

private theorem gauss_projector_on_tube {d n : ℕ} {E : Embedded d n} (U : Placement E) :
    ∃ P : Euclidean (d + n) → Matrix (Fin (d + n)) (Fin (d + n)) ℝ,
      ContDiffOn ℝ ∞ P U.tube.neighborhood ∧
      ∀ x : U.tube.neighborhood, P x.val = projectorMatrix E (U.tube.base x) := by
  classical
  let P := fun x : Euclidean (d + n) =>
    if hx : x ∈ U.tube.neighborhood then projectorMatrix E (U.tube.base ⟨x, hx⟩) else 0
  have hP (x : U.tube.neighborhood) : P x.val = projectorMatrix E (U.tube.base x) :=
    dite_eq_left x.property
  refine ⟨P, ?_, hP⟩
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  let column (p : E.carrier) := (tube E).projector p (Pi.single j 1)
  have hcolumn : JointGeometry.Smooth.IsSmoothMap E.manifold E.ambient column := by
    intro p
    have h := (tube E).isProjector.2.2.2 (Pi.single j 1) p
    obtain ⟨e, he, hp⟩ := E.manifold.smoothStructure.property.1.1 p
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
      E.manifold.smoothStructure.property.1 E.ambient.smoothStructure.property.1 column p).mpr
    exact ⟨h.1, e, he, euclideanChart _, E.standard, hp, mem_univ _, h.2 e he hp⟩
  have hcomp := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    E.manifold.smoothStructure.property.1.1 U.tube.base column U.tube.smoothBase hcolumn
  obtain ⟨V, hV, hxV, f, hf, heq⟩ := ambient_extension_of_smooth E.ambient E.standard
    U.tube.neighborhood U.tube.openNeighborhood (column ∘ U.tube.base) hcomp ⟨x, hx⟩
  have hi := (contDiff_apply ℝ (fun _ : Fin (d + n) => ℝ) i).contDiffAt.comp x
    (hf.contDiffAt (hV.mem_nhds hxV))
  apply hi.congr_of_eventuallyEq
  filter_upwards [(hV.inter U.tube.openNeighborhood).mem_nhds ⟨hxV, hx⟩] with y hy
  have h := congrFun (heq ⟨y, hy.2⟩ hy.1) i
  rw [hP ⟨y, hy.2⟩]
  simp only [projectorMatrix, LinearMap.toMatrix'_apply]
  exact h.symm

private theorem tube_base_eq_of_normalAddition {d n : ℕ} {E : Embedded d n}
    (U : Placement E) (z : ClosedDisk E U.radius) :
    ∃ hx : normalAddition E.manifold Subtype.val z.val ∈ U.tube.neighborhood,
      U.tube.base ⟨_, hx⟩ = z.val.val.1 := by
  let w : Specs.JointGeometry.GEO13_Tube.normalDisk E.manifold U.tube.radius :=
    ⟨z.val, closedDisk_mem_tube U z⟩
  have h := U.tube.addition_eq w
  refine ⟨h ▸ (U.tube.addition w).property, ?_⟩
  have he : (⟨_, h ▸ (U.tube.addition w).property⟩ : U.tube.neighborhood) =
      U.tube.addition w := Subtype.ext h.symm
  rw [he, U.tube.base_eq, Homeomorph.symm_apply_apply]

/-- The finite Gauss collapse is smooth in the ambient coordinates throughout
the open image of the normal disk tube. -/
theorem gauss_lift_contDiffOn {d n N : ℕ} {E : Embedded d n} {U : Placement E}
    {f : CubicalLoop (d + n) (thomStage n)}
    {g : CubicalLoop (d + n) (finiteThomStage n N)}
    (hf : IsCollapse U (inclusionNormalMap (gauss E)) f)
    (hg : ∀ x, finiteToUniversalThom n N (g x) = f x) (hN : d + n ≤ N) :
    ContDiffOn ℝ ∞ (fun y => RelativeSmoothing.coordinates (g (pointInCube U.extent y)))
      (openTubeImage U) := by
  obtain ⟨P, hP, hPeq⟩ := gauss_projector_on_tube U
  obtain ⟨b, hb, hbeq⟩ := ambientBaseExtension E.manifold E.ambient E.standard E.embedding.1 U.tube
  let J := (coordinateMatrix (Fin.castLEEmb hN)).val
  let v (y : Euclidean (d + n)) := U.radius⁻¹ • (y - b y)
  let a (y : Euclidean (d + n)) := 1 - squaredLength (v y)
  intro y hy
  have hy' : y ∈ U.tube.neighborhood := by
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hp, _⟩ := tube_base_eq_of_normalAddition U ⟨z, hz.le⟩
    exact hp
  have hny := U.tube.openNeighborhood.mem_nhds hy'
  have hv : ContDiffAt ℝ ∞ v y :=
    contDiffAt_const.fun_smul (contDiffAt_id.sub (hb.contDiffAt hny))
  have ha : ContDiffAt ℝ ∞ a y := by
    apply contDiffAt_const.sub
    unfold squaredLength
    exact ContDiffAt.sum fun i _ => ((contDiff_apply ℝ _ i).contDiffAt.comp y hv).pow 2
  have hJv : ContDiffAt ℝ ∞ (fun w => J *ᵥ v w) y :=
    J.toLin'.toContinuousLinearMap.contDiff.contDiffAt.comp y hv
  have hJPJ : ContDiffAt ℝ ∞ (fun w => J * P w * Jᵀ) y := by
    have hPi := contDiffAt_pi.mp (hP.contDiffAt hny)
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
      contDiffAt_const.mul (contDiffAt_pi.mp (hPi l) k)).mul contDiffAt_const
  have hformula : ContDiffAt ℝ ∞ (fun w =>
      (a w, a w • (J * P w * Jᵀ), a w • (J *ᵥ v w))) y :=
    ha.prodMk ((ha.fun_smul hJPJ).prodMk (ha.fun_smul hJv))
  apply ContDiffAt.contDiffWithinAt
  apply hformula.congr_of_eventuallyEq
  filter_upwards [(innerImage_open U).mem_nhds hy] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  let p := normalAddition E.manifold Subtype.val z
  obtain ⟨hp, hbase⟩ := tube_base_eq_of_normalAddition U ⟨z, hz.le⟩
  have hPz : P p = projectorMatrix E z.val.1 := (hPeq ⟨p, hp⟩).trans (congrArg _ hbase)
  have hbz : b p = z.val.1.val := (hbeq ⟨p, hp⟩).trans (congrArg Subtype.val hbase)
  have hvz : v p = U.radius⁻¹ • z.val.2 := by
    unfold v
    rw [hbz]
    change U.radius⁻¹ • (z.val.1.val + z.val.2 - z.val.1.val) = _
    rw [add_sub_cancel_left]
  have hx : cubePoint U.extent (pointInCube U.extent p) = p :=
    cubePoint_pointInCube U.extent_pos (fun i => (U.inside z hz.le i).le)
  change _ = (a p, a p • (J * P p * Jᵀ), a p • (J *ᵥ v p))
  rw [hPz]
  simpa only [a, hvz] using gauss_lift_coordinates hf hg hN _ z hz.le hx

/-- The normal derivative of the finite lift agrees with the scaled
coordinate inclusion on the entire normal space of the original embedding. -/
theorem gauss_lift_fderiv_normal {d n N : ℕ} {E : Embedded d n} {U : Placement E}
    {f : CubicalLoop (d + n) (thomStage n)}
    {g : CubicalLoop (d + n) (finiteThomStage n N)}
    (hf : IsCollapse U (inclusionNormalMap (gauss E)) f)
    (hg : ∀ x, finiteToUniversalThom n N (g x) = f x) (hN : d + n ≤ N)
    (p : E.carrier) (w : JointGeometry.Smooth.normalFiber E.manifold Subtype.val p) :
    fderiv ℝ (fun y => (RelativeSmoothing.coordinates
      (g (pointInCube U.extent y))).2.2) p.val w.val =
      (coordinateMatrix (Fin.castLEEmb hN)).val *ᵥ (U.radius⁻¹ • w.val) := by
  let V := fun y => (RelativeSmoothing.coordinates (g (pointInCube U.extent y))).2.2
  have hmem : p.val ∈ openTubeImage U := by
    refine ⟨normalZero E.manifold Subtype.val p, ?_, ?_⟩
    · change squaredLength (0 : Euclidean (d + n)) < U.radius ^ 2
      rw [(squaredLength_zero_iff _).mpr rfl]
      exact pow_pos U.radius_pos 2
    · simp [normalAddition, normalZero]
  have hsm := (gauss_lift_contDiffOn hf hg hN).contDiffAt ((innerImage_open U).mem_nhds hmem)
  have hdiff : DifferentiableAt ℝ V p.val := hsm.snd.snd.differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => p.val + t • w.val) w.val 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w.val).const_add p.val
  have hder := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hder.unique (gauss_lift_vector_deriv_normal hf hg hN p w)

open private coordinate_mulVec_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- At each initial zero, the scaled vector differential has rank at least
the codimension of the original embedded manifold. -/
theorem gauss_lift_rank_at_least {d n N : ℕ} {E : Embedded d n} {U : Placement E}
    {f : CubicalLoop (d + n) (thomStage n)}
    {g : CubicalLoop (d + n) (finiteThomStage n N)}
    (hf : IsCollapse U (inclusionNormalMap (gauss E)) f)
    (hg : ∀ x, finiteToUniversalThom n N (g x) = f x) (hN : d + n ≤ N)
    (p : E.carrier) :
    n ≤ Module.finrank ℝ ((fderiv ℝ (fun y =>
      (RelativeSmoothing.coordinates (g (pointInCube U.extent y))).2.2) p.val).toLinearMap.range) := by
  let V := JointGeometry.Smooth.normalFiber E.manifold Subtype.val p
  let D := (fderiv ℝ (fun y =>
    (RelativeSmoothing.coordinates (g (pointInCube U.extent y))).2.2) p.val).toLinearMap
  let L : V →ₗ[ℝ] D.range :=
    (D.comp V.subtype).codRestrict D.range (fun x => ⟨x.val, rfl⟩)
  have hL : Function.Injective L := by
    intro u v huv
    have h := congrArg Subtype.val huv
    change D u.val = D v.val at h
    change fderiv ℝ _ p.val u.val = fderiv ℝ _ p.val v.val at h
    rw [gauss_lift_fderiv_normal hf hg hN p u, gauss_lift_fderiv_normal hf hg hN p v] at h
    apply Subtype.ext
    apply smul_right_injective (Fin (d + n) → ℝ) (inv_ne_zero U.radius_pos.ne')
    funext i
    exact (coordinate_mulVec_range (Fin.castLEEmb hN) _ i).symm.trans
      ((congrFun h _).trans (coordinate_mulVec_range (Fin.castLEEmb hN) _ i))
  have hdim := SmoothManifolds.EuclideanTubular.normalFiber_finrank
    E.manifold Subtype.val E.ambient E.standard E.embedding p
  change Module.finrank ℝ V = _ at hdim
  change n ≤ Module.finrank ℝ D.range
  calc
    n = Module.finrank ℝ V := by simpa only [Nat.add_sub_cancel_left] using hdim.symm
    _ ≤ Module.finrank ℝ D.range := LinearMap.finrank_le_finrank_of_injective hL

open private hasBordism_changeEnds finiteDiffeomorph_symm finiteDiffeomorph_refl
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private theorem lowDegree_bordant_empty
    (prepare : ThomNullbordism.Specs.prepareNullbordismType)
    (bordism : ThomNullbordism.Specs.nullbordismOfPreparedNullbordismType)
    (splitting : MOSplitting.Specs.Expected.moSplitting)
    {d : ℕ} (hd : d = 1 ∨ d = 3) (A : Representative d) :
    Bordant A (empty d) := by
  obtain ⟨n, E, U, f, N, g, H, ⟨realization⟩, hf, hN, hg, h₀, h₁, hside⟩ :=
    exists_collared_gauss_nullhomotopy_of_lowDegree splitting hd A
  have hzero := Set.ext_iff.mp (zeroSection_preimage_of_lifted_collapse hf hg)
  obtain ⟨prepared⟩ := prepare E U g H h₀ h₁ hside hzero
    (gauss_lift_contDiffOn hf hg hN) (gauss_lift_rank_at_least hf hg hN)
  exact hasBordism_changeEnds (bordism prepared) (finiteDiffeomorph_symm realization)
    (finiteDiffeomorph_refl _)

/-- The Thom splitting and the relative nullbordism construction give
the dimension series of geometric unoriented bordism. -/
theorem dimensionSeries_conditional
    (prepare : ThomNullbordism.Specs.prepareNullbordismType)
    (bordism : ThomNullbordism.Specs.nullbordismOfPreparedNullbordismType)
    (splitting : MOSplitting.Specs.Expected.moSplitting) :
    Specs.Expected.dimensionSeries := by
  have trivial (d : ℕ) (hd : d = 1 ∨ d = 3) : Subsingleton (N d) := by
    have eq_zero (x : N d) : x = 0 := by
      obtain ⟨A, rfl⟩ := classOfSurjective d x
      exact (classOf_eq_of_bordant (lowDegree_bordant_empty prepare bordism splitting hd A)).trans
        (classOf_empty d)
    exact ⟨fun x y => (eq_zero x).trans (eq_zero y).symm⟩
  exact (dimensionSeries_iff_subsingleton_one_three splitting).mpr
    ⟨trivial 1 (Or.inl rfl), trivial 3 (Or.inr rfl)⟩

end FiniteThomHomotopy

end JointGeometry.Bordism

theorem _root_.«JointGeometry».«Bordism».«dimensionSeries» : _root_.«JointGeometry».«Bordism».«Specs».«Expected».«dimensionSeries» :=
  @_root_.«JointGeometry».«Bordism».«dimensionSeries_conditional» (@_root_.«JointGeometry».«ThomNullbordism».«prepareNullbordism») (@_root_.«JointGeometry».«ThomNullbordism».«nullbordismOfPreparedNullbordism») (@_root_.«JointGeometry».«MOSplitting».«moSplitting»)
