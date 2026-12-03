import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialAcyclicModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRectangleChains
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialNormalization
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import MathGenome.Internal.GroupTheorySupplement.ALG02GroupTheory.Homology.IntegralBar
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.OrdinaryHomologyAxioms
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import Mathlib.Topology.Category.TopCat.EpiMono
import Batteries.Tactic.OpenPrivate

/-! Homology comparisons for simplicial realization, bisimplicial totals,
and the nerve of a discrete group. -/

noncomputable section

open CategoryTheory CategoryTheory.Category Opposite Finsupp
open scoped Simplicial
open CategoryTheory.Limits MonoidalCategory

universe u r

namespace KTheoryFoundations.SimplicialHomology

abbrev normalizedChains (R : Type r) [CommRing R] :
    ModuleCat.{u} R ⥤ SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  SimplicialHomologySpec.normalizedChains R

abbrev doubleNormalized (R : Type r) [CommRing R] (A : ModuleCat.{u} R) :
    TopologyModelSpec.BisimplicialSet.{u} ⥤ ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ :=
  SimplicialHomologySpec.doubleNormalized R A

abbrev totalNormalized (R : Type r) [CommRing R] :
    ModuleCat.{u} R ⥤ TopologyModelSpec.BisimplicialSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  SimplicialHomologySpec.totalNormalized R

open SimplicialHomologySpec hiding normalizedChains doubleNormalized totalNormalized
open ALG02GroupTheory.IntegralBar

private def prefixProduct {G : Type u} [Group G] {n : ℕ} (g : Fin n → G) :
    Fin (n + 1) → G :=
  Fin.induction (motive := fun _ => G) 1 fun i p => p * g i

@[simp]
private theorem prefixProduct_succ {G : Type u} [Group G] {n : ℕ} (g : Fin n → G) (i : Fin n) :
    prefixProduct g i.succ = prefixProduct g i.castSucc * g i :=
  Fin.induction_succ ..

private def simplexOfTuple (G : GrpCat.{u}) {n : ℕ} (g : Fin n → G) :
    (groupNerve G) _⦋n⦌ :=
  show ComposableArrows (SingleObj G) n from
    { obj := fun _ => SingleObj.star G
      map := fun {a b} _ => (prefixProduct g b)⁻¹ * prefixProduct g a
      map_id := fun a => (inv_mul_cancel (prefixProduct g a) : (_ : G) = _)
      map_comp := by
        intro a b c _ _
        change (prefixProduct g c)⁻¹ * prefixProduct g a =
          ((prefixProduct g c)⁻¹ * prefixProduct g b) *
            ((prefixProduct g b)⁻¹ * prefixProduct g a)
        group }

private theorem barLabel_simplexOfTuple (G : GrpCat.{u}) {n : ℕ} (g : Fin n → G) :
    barLabel G n (simplexOfTuple G g) = g := by
  funext i
  change ((prefixProduct g i.succ)⁻¹ * prefixProduct g i.castSucc)⁻¹ = g i
  simp [mul_inv_rev, mul_assoc]

/-- An n-simplex in a group nerve is exactly a tuple of n group elements. -/
def barLabelEquiv (G : GrpCat.{u}) (n : ℕ) : (groupNerve G) _⦋n⦌ ≃ (Fin n → G) where
  toFun := barLabel G n
  invFun := simplexOfTuple G
  left_inv s := by
    change (show ComposableArrows (SingleObj G) n from simplexOfTuple G (barLabel G n s)) = s
    apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
    intro i hi
    simp only [eqToHom_refl, id_comp, comp_id]
    let j : Fin n := ⟨i, hi⟩
    exact inv_injective (G := G) (congrFun (barLabel_simplexOfTuple G (barLabel G n s)) j)
  right_inv := barLabel_simplexOfTuple G

private theorem barLabel_face_zero (G : GrpCat.{u}) {n : ℕ} (s : (groupNerve G) _⦋n+1⦌) :
    barLabel G n ((groupNerve G).δ 0 s) = fun i => barLabel G (n+1) s i.succ :=
  rfl

private def edgeLabel (G : GrpCat.{u}) {n : ℕ} (s : (groupNerve G) _⦋n⦌)
    (a b : Fin (n + 1)) (hab : a ≤ b) : G :=
  (show G from (show ComposableArrows (SingleObj G) n from s).map (homOfLE hab))⁻¹

private theorem edgeLabel_comp (G : GrpCat.{u}) {n : ℕ} (s : (groupNerve G) _⦋n⦌)
    (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    edgeLabel G s a c (hab.trans hbc) = edgeLabel G s a b hab * edgeLabel G s b c hbc := by
  let S : ComposableArrows (SingleObj G) n := s
  have h : (show G from S.map (homOfLE (hab.trans hbc))) =
      (show G from S.map (homOfLE hbc)) * (show G from S.map (homOfLE hab)) :=
    S.map_comp (homOfLE hab) (homOfLE hbc)
  unfold edgeLabel
  exact (congrArg Inv.inv h).trans (mul_inv_rev ..)

private theorem barLabel_face_succ (G : GrpCat.{u}) {n : ℕ} (s : (groupNerve G) _⦋n+1⦌)
    (j : Fin (n+1)) :
    barLabel G n ((groupNerve G).δ j.succ s) =
      Fin.contractNth j (· * ·) (barLabel G (n+1) s) := by
  funext i
  change edgeLabel G s (j.succ.succAbove i.castSucc) (j.succ.succAbove i.succ)
    ((Fin.succAboveOrderEmb j.succ).monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))) = _
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    have h₁ : j.succ.succAbove i.castSucc = i.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by change i.val < j.val + 1; omega)
    have h₂ : j.succ.succAbove i.succ = i.succ.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by change i.val + 1 < j.val + 1; omega)
    simp only [h₁, h₂]
    rfl
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    have h₁ : j.succ.succAbove i.castSucc = i.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by change i.val < j.val + 1; omega)
    have h₂ : j.succ.succAbove i.succ = i.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_iff_val_le_val] using h.ge)
    simp only [h₁, h₂]
    exact edgeLabel_comp G s _ i.succ.castSucc _ (Fin.le_iff_val_le_val.mpr (by simp))
      (Fin.le_iff_val_le_val.mpr (by simp))
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    have h₁ : j.succ.succAbove i.castSucc = i.castSucc.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)
    have h₂ : j.succ.succAbove i.succ = i.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val]; omega)
    simp only [h₁, h₂]
    rfl


open P202Specs.SingularChains (finsuppFunctor)

private def barDegreeIso (G : GrpCat.{u}) (n : ℕ) :
    (unnormalizedIntegralChains.obj (groupNerve G)).X n ≅ (restrictedBarChains G).X n :=
  (AddEquiv.toIntLinearEquiv
    ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (barLabelEquiv G n)).toAddEquiv.trans
      (Finsupp.mapRange.addEquiv (ULift.ringEquiv.symm.toAddEquiv)))).toModuleIso

private theorem barDegreeIso_single (G : GrpCat.{u}) (n : ℕ) (s : (groupNerve G) _⦋n⦌) (a : ℤ) :
    (barDegreeIso G n).hom (single s a) = single (barLabel G n s) (ULift.up a) := by
  change Finsupp.mapRange ULift.up (by rfl) ((Finsupp.domLCongr (R := ℤ) (barLabelEquiv G n)) (single s a)) = _
  rw [Finsupp.domLCongr_single, Finsupp.mapRange_single]
  rfl

private theorem unnormalizedBoundary_single (X : SSet.{u}) (n : ℕ) (s : X _⦋n+1⦌) (a : ℤ) :
    (unnormalizedIntegralChains.obj X).d (n+1) n (single s a) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • single (X.δ i s) a := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.obj
    (X ⋙ finsuppFunctor ℤ ℤ)).d (n+1) n).hom (single s a) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      Finsupp.lmapDomain ℤ ℤ (X.δ i)) (single s a) = _
  simp [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply]

private theorem barDegreeIso_comm (G : GrpCat.{u}) (n : ℕ) :
    (barDegreeIso G (n+1)).hom ≫ (restrictedBarChains G).d (n+1) n =
      (unnormalizedIntegralChains.obj (groupNerve G)).d (n+1) n ≫ (barDegreeIso G n).hom := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro s a
  change (restrictedBarChains G).d (n+1) n ((barDegreeIso G (n+1)).hom (single s a)) =
    (barDegreeIso G n).hom ((unnormalizedIntegralChains.obj (groupNerve G)).d (n+1) n (single s a))
  rw [barDegreeIso_single, unnormalizedBoundary_single]
  change _ = (barDegreeIso G n).hom.hom (∑ i : Fin (n+2), _)
  erw [map_sum, Fin.sum_univ_succ]
  change (chains G).d (n+1) n (single (barLabel G (n+1) s) (ULift.up a)) = _
  rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_single]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  change single (fun i => barLabel G (n+1) s i.succ) (ULift.up a) + _ =
    (barDegreeIso G n).hom.hom (single ((groupNerve G).δ 0 s) a) + _
  congr 1
  · rw [show (barDegreeIso G n).hom.hom (single ((groupNerve G).δ 0 s) a) = _ from
      barDegreeIso_single G n _ _, barLabel_face_zero]
  · apply Finset.sum_congr rfl
    intro i _
    erw [map_smul]
    rw [show (barDegreeIso G n).hom.hom (single ((groupNerve G).δ i.succ s) a) = _ from
      barDegreeIso_single G n _ _, barLabel_face_succ]
    rfl

/-- The actual face differential of the nerve gives the integral bar
differential, including the sign of each interior multiplication. -/
def barChainIso (G : GrpCat.{u}) :
    unnormalizedIntegralChains.obj (groupNerve G) ≅ restrictedBarChains G :=
  HomologicalComplex.Hom.isoOfComponents (barDegreeIso G) fun i j hij => by
    have h : j + 1 = i := hij
    subst i
    exact barDegreeIso_comm G j

private theorem unnormalizedMap_single {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (s : X _⦋n⦌) (a : ℤ) :
    (unnormalizedIntegralChains.map f).f n (single s a) = single (f.app _ s) a :=
  Finsupp.mapDomain_single

private theorem barLabel_map {G H : GrpCat.{u}} (f : G ⟶ H) (n : ℕ) (s : (groupNerve G) _⦋n⦌) :
    barLabel H n ((groupNerveMap f).app _ s) = f.hom ∘ barLabel G n s := by
  funext i
  exact (map_inv f.hom _).symm

private theorem barChainIso_naturality {G H : GrpCat.{u}} (f : G ⟶ H) :
    unnormalizedIntegralChains.map (groupNerveMap f) ≫ (barChainIso H).hom =
      (barChainIso G).hom ≫ (integralRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (chainsMap f.hom) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro s a
  change (barDegreeIso H n).hom ((unnormalizedIntegralChains.map (groupNerveMap f)).f n (single s a)) =
    (chainsMap f.hom).f n ((barDegreeIso G n).hom (single s a))
  rw [unnormalizedMap_single, barDegreeIso_single, barDegreeIso_single, barLabel_map]
  exact (groupHomology.chainsMap_f_single f.hom (coefficientMap f.hom) n _ _).symm

theorem barChainComparison : SimplicialHomologySpec.barChainComparison.{u} :=
  ⟨barChainIso, fun G n s => barDegreeIso_single G n s 1, barChainIso_naturality⟩

open TopologyModelSpec (realization integralHomology bisimplicialDiagonal
  normalizedIntegralChains normalizedIntegralHomology)
open TopologyBisimplicialSpec (iteratedRealization)
open HomologicalComplex

section Realization

variable (R : Type r) [CommRing R]

/-- The chain map induced by the realization--singular adjunction unit,
natural both in the simplicial set and in the coefficient module. -/
def characteristicChains :
    normalizedChains R ⟶ normalizedChains R ⋙
      (Functor.whiskeringLeft _ _ _).obj (realization ⋙ TopCat.toSSet) where
  app A := Functor.whiskerRight sSetTopAdj.unit ((normalizedChains R).obj A)
  naturality {A B} f := by
    apply NatTrans.ext
    funext X
    exact (((normalizedChains R).map f).naturality (sSetTopAdj.unit.app X)).symm

/-- The natural homology comparison induced by a quasi-isomorphism on the
normalized chains of each realization. -/
def realizationHomologyIso (h : SimplicialHomologySpec.realizationComparison.{u,r} R) (n : ℕ) :
    simplicialHomology R n ≅ singularHomology R n ⋙
      (Functor.whiskeringLeft _ _ _).obj realization.{u} := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n
  let t : simplicialHomology R n ⟶ singularHomology R n ⋙
      (Functor.whiskeringLeft _ _ _).obj realization.{u} :=
    (Functor.postcompose₂.obj H).map (characteristicChains R)
  have (A : ModuleCat.{u} R) : IsIso (t.app A) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro X
    let := h A X
    exact inferInstanceAs (IsIso (homologyMap (((normalizedChains R).obj A).map
      (sSetTopAdj.unit.app X)) n))
  haveI : IsIso t := (NatTrans.isIso_iff_isIso_app t).mpr (by assumption)
  exact asIso t

/-- Assemble the bisimplicial realization comparison from the two chain
comparisons and the natural diagonal-to-iterated realization isomorphism. -/
theorem totalRealizationComparison_of_comparisons
    (h : SimplicialHomologySpec.realizationComparison.{u,r} R)
    (d : SimplicialHomologySpec.diagonalComparison.{u,r} R) :
    SimplicialHomologySpec.totalRealizationComparison.{u,r} R := by
  intro n
  obtain ⟨d⟩ := d n
  obtain ⟨e, _⟩ := Topology.diagonalIteratedComparison.{u}
  let s := realizationHomologyIso R h n
  refine ⟨d ≪≫ Functor.isoWhiskerRight s ((Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal) ≪≫ ?_⟩
  refine NatIso.ofComponents (fun A =>
    Functor.isoWhiskerRight e ((singularHomology R n).obj A)) ?_
  intro A B f
  apply NatTrans.ext
  funext X
  exact (((singularHomology R n).map f).naturality (e.hom.app X)).symm

end Realization

private def restrictedBarHomologyIso (G : GrpCat.{u}) (n : ℕ) :
    (restrictedBarChains G).homology n ≅ integralRestriction.obj (ALG02GroupTheory.IntegralBar.homology G n) :=
  ((chains G).sc n).mapHomologyIso integralRestriction

private theorem restrictedBarHomologyIso_naturality {G H : GrpCat.{u}} (f : G ⟶ H) (n : ℕ) :
    homologyMap ((integralRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (chainsMap f.hom)) n ≫ (restrictedBarHomologyIso H n).hom =
      (restrictedBarHomologyIso G n).hom ≫ integralRestriction.map (ALG02GroupTheory.IntegralBar.homologyMap f.hom n) := by
  exact CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ n).map (chainsMap f.hom)) integralRestriction

private def simplicialNormalizationIso (n : ℕ) :
    normalizedIntegralHomology.{u} n ≅
      unnormalizedIntegralChains.{u} ⋙ HomologicalComplex.homologyFunctor _ _ n := by
  let N := Functor.whiskerLeft
    ((SimplicialObject.whiskering _ _).obj (P202Specs.SingularChains.finsuppFunctor.{0,0,u} ℤ ℤ))
    (AlgebraicTopology.inclusionOfMooreComplex _)
  refine NatIso.ofComponents (fun X => ?_) ?_
  · haveI : QuasiIso (N.app X) :=
      AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom
    exact isoOfQuasiIsoAt (N.app X) n
  · intro X Y f
    exact (Functor.whiskerRight N (HomologicalComplex.homologyFunctor _ _ n)).naturality f

/-- The normalized simplicial homology of a group nerve identifies with the
integral bar homology, using restriction along the canonical coefficient lift. -/
def groupNerveHomologyIso (G : GrpCat.{u}) (n : ℕ) :
    (normalizedIntegralHomology n).obj (groupNerve G) ≅
      integralRestriction.obj (ALG02GroupTheory.IntegralBar.homology G n) :=
  (simplicialNormalizationIso n).app (groupNerve G) ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (barChainIso G) ≪≫
    restrictedBarHomologyIso G n

theorem groupNerveHomologyIso_naturality {G H : GrpCat.{u}} (f : G ⟶ H) (n : ℕ) :
    (normalizedIntegralHomology n).map (groupNerveMap f) ≫ (groupNerveHomologyIso H n).hom =
      (groupNerveHomologyIso G n).hom ≫ integralRestriction.map (ALG02GroupTheory.IntegralBar.homologyMap f.hom n) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let a := (simplicialNormalizationIso.{u} n).hom
  let g := groupNerveMap f
  let b (Q : GrpCat.{u}) := F.map (barChainIso Q).hom
  let c (Q : GrpCat.{u}) := (restrictedBarHomologyIso Q n).hom
  change (normalizedIntegralHomology n).map g ≫ a.app (groupNerve H) ≫ b H ≫ c H =
    (a.app (groupNerve G) ≫ b G ≫ c G) ≫
      integralRestriction.map (ALG02GroupTheory.IntegralBar.homologyMap f.hom n)
  have h₁ := a.naturality g
  have h₂ : F.map (unnormalizedIntegralChains.map g) ≫ b H =
      b G ≫ F.map ((integralRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (chainsMap f.hom)) := by
    change homologyMap (unnormalizedIntegralChains.map (groupNerveMap f)) n ≫
        homologyMap (barChainIso H).hom n =
      homologyMap (barChainIso G).hom n ≫ homologyMap _ n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      barChainIso_naturality]
  have h₃ := restrictedBarHomologyIso_naturality f n
  change F.map ((integralRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (chainsMap f.hom)) ≫ c H = _ at h₃
  change (normalizedIntegralHomology n).map g ≫ a.app (groupNerve H) =
    a.app (groupNerve G) ≫ F.map (unnormalizedIntegralChains.map g) at h₁
  simp only [Category.assoc]
  erw [← Category.assoc ((normalizedIntegralHomology n).map g), h₁, Category.assoc,
    ← Category.assoc (F.map (unnormalizedIntegralChains.map g)), h₂, Category.assoc, h₃]
  exact congrArg (fun k => a.app (groupNerve G) ≫ k) (Category.assoc ..).symm

/-- The geometric group comparison follows from the integral instance of
the unit comparison, with the same group-homology map in every degree. -/
theorem groupRealizationComparison_of_integral
    (h : ∀ X : SSet.{u}, QuasiIso (normalizedIntegralChains.map (sSetTopAdj.unit.app X))) :
    SimplicialHomologySpec.groupRealizationComparison.{u} := by
  intro n
  let N := normalizedIntegralHomology.{u} n
  let t := Functor.whiskerRight sSetTopAdj.unit N
  let i : N ≅ realization ⋙ TopCat.toSSet ⋙ N := by
    refine NatIso.ofComponents (fun X => ?_) ?_
    · letI := h X
      exact isoOfQuasiIsoAt (normalizedIntegralChains.map (sSetTopAdj.unit.app X)) n
    · intro X Y f
      exact t.naturality f
  let j : realization ⋙ integralHomology (n : ℤ) ≅ N :=
    Functor.isoWhiskerLeft realization (Topology.normalizedSingularHomologyIso n) ≪≫ i.symm
  refine ⟨fun G => j.app (groupNerve G) ≪≫ groupNerveHomologyIso G n, ?_⟩
  intro G H f
  change (realization ⋙ integralHomology (n : ℤ)).map (groupNerveMap f) ≫
      j.hom.app (groupNerve H) ≫ (groupNerveHomologyIso H n).hom =
    (j.hom.app (groupNerve G) ≫ (groupNerveHomologyIso G n).hom) ≫ _
  rw [← Category.assoc, j.hom.naturality, Category.assoc, groupNerveHomologyIso_naturality]
  exact (Category.assoc ..).symm

section SimplexComparison

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

set_option quotPrecheck false
local notation "N" => ((normalizedChains R).obj A)
local notation "L" => ((SimplicialObject.whiskering _ _).obj (finsuppFunctor R A))
local notation "C" => L ⋙ AlgebraicTopology.alternatingFaceMapComplex _

private abbrev mooreInclusion : N ⟶ C :=
  Functor.whiskerLeft L (AlgebraicTopology.inclusionOfMooreComplex _)

private instance mooreInclusion_quasiIso (X : SSet.{u}) :
    QuasiIso ((mooreInclusion A).app X) :=
  AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom

private theorem homology_eq_of_simplicialHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : SSet.Homotopy f g) (n : ℕ) :
    homologyMap ((N).map f) n = homologyMap ((N).map g) n := by
  let i := mooreInclusion A
  have h₁ : homologyMap ((C).map f) n = homologyMap ((C).map g) n :=
    (h.toSimplicialObjectHomotopy.whiskerRight (finsuppFunctor R A)).toChainHomotopy.homologyMap_eq n
  have hf := (HomologicalComplex.homologyFunctor _ _ n).congr_map (i.naturality f)
  have hg := (HomologicalComplex.homologyFunctor _ _ n).congr_map (i.naturality g)
  change homologyMap ((N).map f ≫ i.app Y) n = homologyMap (i.app X ≫ (C).map f) n at hf
  change homologyMap ((N).map g ≫ i.app Y) n = homologyMap (i.app X ≫ (C).map g) n at hg
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hf hg
  exact (cancel_mono (homologyMap (i.app Y) n)).mp (hf.trans (h₁ ▸ hg.symm))

private theorem quasiIso_of_simplicialHomotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (g : Y ⟶ X) (hf : SSet.Homotopy (f ≫ g) (𝟙 X)) (hg : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    QuasiIso ((N).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨homologyMap ((N).map g) n, ?_, ?_⟩⟩
  · have h := homology_eq_of_simplicialHomotopy A hf n
    erw [(N).map_comp, (N).map_id, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] at h
    exact h
  · have h := homology_eq_of_simplicialHomotopy A hg n
    erw [(N).map_comp, (N).map_id, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] at h
    exact h

private def realizedHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    TopCat.Homotopy (realization.map f) (realization.map g) :=
  Classical.choice (Topology.simplicialCylinderHomotopy h.h h.h₀ h.h₁)

/-- The unit comparison is invariant under simplicial homotopy equivalences. -/
theorem quasiIso_unit_of_simplicialHomotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (g : Y ⟶ X) (hf : SSet.Homotopy (f ≫ g) (𝟙 X)) (hg : SSet.Homotopy (g ≫ f) (𝟙 Y))
    (hY : QuasiIso ((N).map (sSetTopAdj.unit.app Y))) :
    QuasiIso ((N).map (sSetTopAdj.unit.app X)) := by
  let S := realization ⋙ TopCat.toSSet
  have hf' : SSet.Homotopy (S.map f ≫ S.map g) (𝟙 (S.obj X)) := by
    rw [← S.map_comp, ← S.map_id]
    exact (realizedHomotopy hf).toSSet
  have hg' : SSet.Homotopy (S.map g ≫ S.map f) (𝟙 (S.obj Y)) := by
    rw [← S.map_comp, ← S.map_id]
    exact (realizedHomotopy hg).toSSet
  let := quasiIso_of_simplicialHomotopyInverse A g hf hg
  let : QuasiIso ((N).map (TopCat.toSSet.map (realization.map f))) :=
    quasiIso_of_simplicialHomotopyInverse A _ hf' hg'
  have w := (N).congr_map (sSetTopAdj.unit.naturality f)
  change (N).map (f ≫ sSetTopAdj.unit.app Y) =
    (N).map (sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (realization.map f)) at w
  rw [Functor.map_comp, Functor.map_comp] at w
  have h : QuasiIso ((N).map f ≫ (N).map (sSetTopAdj.unit.app Y)) := inferInstance
  rw [w] at h
  exact (quasiIso_iff_comp_right _ _).mp h

private instance realizedPointUnique : Unique (realization.obj (Δ[0] : SSet.{u})) :=
  (SimplexCategory.toTopHomeo.{u} ⦋0⦌).toEquiv.unique

private def realizedPointIsTerminal : IsTerminal (realization.obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun _ => TopCat.ofHom (ContinuousMap.const _ default)) fun _ _ => by
    ext x
    exact Subsingleton.elim _ _

private theorem unitPoint_isIso : IsIso (sSetTopAdj.unit.app (Δ[0] : SSet.{u})) := by
  let t := realizedPointIsTerminal.isTerminalObj TopCat.toSSet
  let i := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso t
  have h : sSetTopAdj.unit.app (Δ[0] : SSet.{u}) = i.hom := t.hom_ext _ _
  rw [h]
  infer_instance

/-- The realization comparison for the standard zero-simplex. -/
theorem quasiIso_unit_zeroSimplex : QuasiIso ((N).map (sSetTopAdj.unit.app (Δ[0] : SSet.{u}))) := by
  let := unitPoint_isIso.{u}
  infer_instance

private def simplexContractionCylinder (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app m := by
    obtain ⟨⟨m⟩⟩ := m
    refine ↾fun s => SSet.stdSimplex.objMk ⟨fun j => if s.2 j = 0 then 0 else s.1 j, ?_⟩
    intro i j h
    by_cases hi : s.2 i = 0
    · simp [hi]
    · have hj : s.2 j ≠ 0 := by
        have := (SSet.stdSimplex.objEquiv s.2).toOrderHom.monotone h
        change s.2 i ≤ s.2 j at this
        exact fun hj => hi (le_antisymm (hj ▸ this) (Fin.zero_le _))
      simpa [hi, hj] using (SSet.stdSimplex.objEquiv s.1).toOrderHom.monotone h
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨k⟩⟩ f
    rfl

private theorem simplexContractionCylinder_zero (n : ℕ) :
    SSet.ι₀ ≫ simplexContractionCylinder.{u} n =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (n+1))) := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  change ((if (SSet.ι₀.app _ s).2 j = 0 then 0 else (SSet.ι₀.app _ s).1 j : Fin (n+1)) : ℕ) = _
  erw [SSet.ι₀_app_snd_apply]
  rfl

private theorem simplexContractionCylinder_one (n : ℕ) :
    SSet.ι₁ ≫ simplexContractionCylinder.{u} n = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  change ((if (SSet.ι₁.app _ s).2 j = 0 then 0 else (SSet.ι₁.app _ s).1 j : Fin (n+1)) : ℕ) = _
  erw [SSet.ι₁_app_snd_apply]
  rfl

/-- The canonical realization comparison is a quasi-isomorphism on each
representable simplicial set. -/
theorem quasiIso_unit_standardSimplex (n : ℕ) :
    QuasiIso ((N).map (sSetTopAdj.unit.app (Δ[n] : SSet.{u}))) := by
  let p : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let q : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (n+1)))
  have h₀ : SSet.ι₀ ≫ simplexContractionCylinder n = p ≫ q := by
    rw [simplexContractionCylinder_zero]
    exact (SSet.comp_const p _).symm
  have hf : SSet.Homotopy (p ≫ q) (𝟙 _) :=
    { h := simplexContractionCylinder n
      h₀ := h₀
      h₁ := simplexContractionCylinder_one n
      rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩ }
  have hg : SSet.Homotopy (q ≫ p) (𝟙 _) := by
    have he := SSet.stdSimplex.isTerminalObj₀.hom_ext (q ≫ p) (𝟙 _)
    rw [he]
    exact SSet.RelativeMorphism.Homotopy.refl _
  exact quasiIso_unit_of_simplicialHomotopyInverse A q hf hg (quasiIso_unit_zeroSimplex A)

end SimplexComparison

section SkeletalComparison

open P202Specs.SingularChains (degreeEmbedding ordinaryFunctor)
open P202Specs.CellularChains (skeletalSpace)
open P202Specs.CellularComparison (skeletonToSpace)

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

set_option quotPrecheck false
local notation "N" => ((normalizedChains R).obj A)
local notation "C" => (((SimplicialObject.whiskering _ _).obj (finsuppFunctor R A)) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _)

private theorem quasiIsoAt_iff_unnormalized {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    QuasiIsoAt ((N).map f) n ↔ QuasiIsoAt ((C).map f) n := by
  let i := mooreInclusion A
  have w : (N).map f ≫ i.app Y = i.app X ≫ (C).map f := i.naturality f
  rw [← quasiIsoAt_iff_comp_right ((N).map f) (i.app Y), w,
    quasiIsoAt_iff_comp_left (i.app X) ((C).map f)]

private theorem unnormalizedSkeleton_degree_isIso (X : SSet.{u}) (k m : ℕ) (h : k < m) :
    IsIso (((C).map (X.skeleton m).ι).f k) := by
  let f := (X.skeleton m).ι.app (op ⦋k⦌)
  have : IsIso f := (CategoryTheory.isIso_iff_bijective f).mpr
    ⟨Subtype.val_injective, fun x => ⟨⟨x, X.mem_skeleton x h⟩, rfl⟩⟩
  exact inferInstanceAs (IsIso ((finsuppFunctor R A).map f))

/-- The (n+1)-skeleton already computes simplicial homology in degree n. -/
theorem quasiIsoAt_simplicialSkeleton (X : SSet.{u}) (n : ℕ) :
    QuasiIsoAt ((N).map (X.skeleton (n+2)).ι) n := by
  rw [quasiIsoAt_iff_unnormalized]
  let f := (C).map (X.skeleton (n+2)).ι
  let s := (HomologicalComplex.shortComplexFunctor _ _ n).map f
  have : IsIso s.τ₁ := by
    change IsIso (f.f ((ComplexShape.down ℕ).prev n))
    rw [ChainComplex.prev]
    exact unnormalizedSkeleton_degree_isIso A X _ _ (by omega)
  have : IsIso s.τ₂ := unnormalizedSkeleton_degree_isIso A X n _ (by omega)
  have : IsIso s.τ₃ := by
    change IsIso (f.f ((ComplexShape.down ℕ).next n))
    exact unnormalizedSkeleton_degree_isIso A X _ _ (by
      cases n with
      | zero => simp
      | succ n => rw [ChainComplex.next_nat_succ]; omega)
  have : IsIso s := ShortComplex.isIso_of_isIso s
  exact (quasiIsoAt_iff f n).mpr (inferInstanceAs (ShortComplex.QuasiIso s))

private def realizationSkeletonIso (X : SSet.{u}) (m : ℕ) :
    letI := Topology.realizationCWStructure X
    realization.obj (X.skeleton m) ≅ skeletalSpace (realization.obj X) m := by
  letI := Topology.realizationCWStructure X
  let e := (Topology.realizationSubcomplexClosedEmbedding (X.skeleton m)).isEmbedding.toHomeomorph
  exact TopCat.isoOfHomeo
    (e.trans (Homeomorph.setCongr (Topology.realizationSkeletonRange X m)))

private theorem realizationSkeletonIso_comp (X : SSet.{u}) (m : ℕ) :
    letI := Topology.realizationCWStructure X
    (realizationSkeletonIso X m).hom ≫ skeletonToSpace (realization.obj X) m =
      realization.map (X.skeleton m).ι := by
  ext p
  rfl

/-- Relate the normalized singular homology in nonnegative degrees to the
ordinary singular homology modeled on the integer-graded chains. -/
def ordinarySingularHomologyIso (n : ℕ) :
    TopCat.toSSet.{u} ⋙ N ⋙ HomologicalComplex.homologyFunctor _ _ n ≅
      P202Specs.SingularChains.homologyFunctor R A (n : ℤ) := by
  let i := Functor.whiskerLeft TopCat.toSSet (mooreInclusion A)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n
  let j : TopCat.toSSet ⋙ N ⋙ H ≅ TopCat.toSSet ⋙ C ⋙ H :=
    NatIso.ofComponents (fun X => by
      haveI : QuasiIso (i.app X) := mooreInclusion_quasiIso A _
      exact isoOfQuasiIsoAt (i.app X) n) (fun f => (Functor.whiskerRight i H).naturality f)
  refine j ≪≫ (NatIso.ofComponents (fun X => ?_) ?_).symm
  · exact ((P202Specs.SingularChains.chainFunctor R A).obj X).extendHomologyIso
      (degreeEmbedding 0) (j := n) (j' := (n : ℤ)) (by simp [degreeEmbedding])
  · intro X Y f
    exact HomologicalComplex.extendHomologyIso_hom_naturality
      (P202Specs.SingularChains.chainMap R A f) (degreeEmbedding 0) (j := n) (j' := (n : ℤ))
      (by simp [degreeEmbedding])

/-- The (n+1)-skeleton of the actual realization already computes its
singular homology in degree n. -/
theorem quasiIsoAt_realizedSkeleton (X : SSet.{u}) (n : ℕ) :
    QuasiIsoAt ((N).map (TopCat.toSSet.map (realization.map (X.skeleton (n+2)).ι))) n := by
  let := Topology.realizationCWStructure X
  let H := P202Specs.SingularChains.homologyFunctor R A (n : ℤ)
  let f := realization.map (X.skeleton (n+2)).ι
  have : IsIso (H.map (skeletonToSpace (realization.obj X) (n+2))) :=
    P202.Homology.CellularComparison.skeletalStabilization (realization.obj X) R A n (n+2) (le_refl _)
  have : IsIso (H.map f) := by
    change IsIso (H.map (realization.map (X.skeleton (n+2)).ι))
    rw [← realizationSkeletonIso_comp, Functor.map_comp]
    infer_instance
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let e := ordinarySingularHomologyIso A n
  have w := e.hom.naturality f
  have : IsIso (e.hom.app (realization.obj (X.skeleton (n+2))) ≫ H.map f) := inferInstance
  have hcomp : IsIso (homologyMap ((N).map (TopCat.toSSet.map f)) n ≫
      e.hom.app (realization.obj X)) := by
    change IsIso (((TopCat.toSSet ⋙ N ⋙ HomologicalComplex.homologyFunctor _ _ n).map f) ≫
      e.hom.app (realization.obj X))
    rw [w]
    infer_instance
  change IsIso (homologyMap ((N).map (TopCat.toSSet.map f)) n)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (homologyMap ((N).map (TopCat.toSSet.map f)) n) (e.hom.app (realization.obj X))
    (e.app (realization.obj X)).isIso_hom hcomp

/-- For the canonical comparison it suffices to establish the comparison on
each finite stage of the simplicial skeletal filtration. -/
theorem realizationComparison_of_skeleta
    (h : ∀ (X : SSet.{u}) (m : ℕ), QuasiIso ((N).map
      (sSetTopAdj.unit.app (X.skeleton m : SSet.{u})))) :
    ∀ X : SSet.{u}, QuasiIso ((N).map (sSetTopAdj.unit.app X)) := by
  intro X
  rw [quasiIso_iff]
  intro n
  let S : SSet.{u} := X.skeleton (n+2)
  let f : S ⟶ X := (X.skeleton (n+2)).ι
  let : QuasiIsoAt ((N).map f) n := quasiIsoAt_simplicialSkeleton A X n
  let : QuasiIsoAt ((N).map (TopCat.toSSet.map (realization.map f))) n :=
    quasiIsoAt_realizedSkeleton A X n
  let : QuasiIso ((N).map (sSetTopAdj.unit.app S)) := h X (n+2)
  have w := (N).congr_map (sSetTopAdj.unit.naturality f)
  change (N).map (f ≫ sSetTopAdj.unit.app X) =
    (N).map (sSetTopAdj.unit.app S ≫ TopCat.toSSet.map (realization.map f)) at w
  rw [Functor.map_comp, Functor.map_comp] at w
  apply (quasiIsoAt_iff_comp_left ((N).map f) _ n).mp
  rw [w]
  infer_instance

end SkeletalComparison

section RelativeComparison

open HomologicalComplex.HomologySequence CategoryTheory.Abelian ComposableArrows

private theorem quasiIso_middle_of_shortExact {M : Type*} [Category M] [Abelian M]
    {S T : ShortComplex (ChainComplex M ℕ)} (s : S.ShortExact) (t : T.ShortExact)
    (f : S ⟶ T) [QuasiIso f.τ₁] [QuasiIso f.τ₃] : QuasiIso f.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap f.τ₂ n) := by
    refine mono_of_epi_of_mono_of_mono''
      (k := 2) (by decide) (composableArrows₅_exact s (n+1) n rfl)
      (composableArrows₅_exact t (n+1) n rfl)
      (mapComposableArrows₅ f s t (n+1) n rfl) 2 3 4 5 rfl rfl rfl rfl ?_ ?_ ?_
    · exact (inferInstance : Epi (homologyMap f.τ₃ (n+1)))
    · exact (inferInstance : Mono (homologyMap f.τ₁ n))
    · exact (inferInstance : Mono (homologyMap f.τ₃ n))
  have : Epi (homologyMap f.τ₂ n) := by
    cases n with
    | zero =>
      let G := HomologicalComplex.homologyFunctor M (ComplexShape.down ℕ) 0
      let a := G.mapShortComplex.map f
      have := s.epi_g
      have := t.epi_g
      have : Epi (G.mapShortComplex.obj S).g :=
        epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp [ComplexShape.down_Rel])
      have : Epi (G.mapShortComplex.obj T).g :=
        epi_homologyMap_of_epi_of_not_rel T.g 0 (by simp [ComplexShape.down_Rel])
      have : Epi a.τ₁ := inferInstanceAs (Epi (homologyMap f.τ₁ 0))
      have : Epi a.τ₃ := inferInstanceAs (Epi (homologyMap f.τ₃ 0))
      exact ShortComplex.epi_τ₂_of_exact_of_epi a (t.homology_exact₂ 0)
    | succ n =>
      refine epi_of_epi_of_epi_of_mono''
        (k := 0) (by decide) (composableArrows₅_exact s (n+1) n rfl)
        (composableArrows₅_exact t (n+1) n rfl)
        (mapComposableArrows₅ f s t (n+1) n rfl) 0 1 2 3 rfl rfl rfl rfl ?_ ?_ ?_
      · exact (inferInstance : Epi (homologyMap f.τ₁ (n+1)))
      · exact (inferInstance : Epi (homologyMap f.τ₃ (n+1)))
      · exact (inferInstance : Mono (homologyMap f.τ₁ n))
  exact isIso_of_mono_of_epi _

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

set_option quotPrecheck false
local notation "N" => ((normalizedChains R).obj A)
local notation "C" => (((SimplicialObject.whiskering _ _).obj (finsuppFunctor R A)) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _)
local notation "Sg" => (realization ⋙ TopCat.toSSet)

private theorem mono_normalizedMap {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono ((N).map f) := by
  have h : Mono ((C).map f) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    change Mono ((finsuppFunctor R A).map (f.app (op ⦋n⦌)))
    apply (ModuleCat.mono_iff_injective _).mpr
    exact Finsupp.mapDomain_injective ((CategoryTheory.mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app f).mp ‹Mono f› (op ⦋n⦌)))
  let i := mooreInclusion A
  have : Mono (i.app X) :=
    inferInstanceAs (Mono (AlgebraicTopology.inclusionOfMooreComplexMap (X ⋙ finsuppFunctor R A)))
  have w : (N).map f ≫ i.app Y = i.app X ≫ (C).map f := i.naturality f
  exact mono_of_mono_fac w

/-- A map of short exact sequences whose third map compares normalized
relative chains for a simplicial inclusion with the realized pair. -/
def relativeCharacteristicChains {X Y : SSet.{u}} (f : X ⟶ Y) :
    ShortComplex.cokernelSequence ((N).map f) ⟶
      ShortComplex.cokernelSequence ((N).map ((Sg).map f)) where
  τ₁ := (N).map (sSetTopAdj.unit.app X)
  τ₂ := (N).map (sSetTopAdj.unit.app Y)
  τ₃ := cokernel.map ((N).map f) ((N).map ((Sg).map f))
    ((N).map (sSetTopAdj.unit.app X)) ((N).map (sSetTopAdj.unit.app Y))
    ((((characteristicChains R).app A).naturality f))
  comm₁₂ := (((characteristicChains R).app A).naturality f).symm
  comm₂₃ := (cokernel.π_desc ..).symm

private theorem normalizedCokernelSequence_shortExact {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.cokernelSequence ((N).map f)).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _
    mono_f := mono_normalizedMap A f }

/-- Compare relative chains when both absolute comparisons are known. -/
theorem relativeCharacteristicChains_quasiIso {X Y : SSet.{u}} (f : X ⟶ Y)
    [Mono f] [Mono ((Sg).map f)] (hX : QuasiIso ((N).map (sSetTopAdj.unit.app X)))
    (hY : QuasiIso ((N).map (sSetTopAdj.unit.app Y))) :
    QuasiIso (relativeCharacteristicChains A f).τ₃ :=
  quasiIso_τ₃ _ (normalizedCokernelSequence_shortExact A f)
    (normalizedCokernelSequence_shortExact A ((Sg).map f)) hX hY

/-- Induction step for the absolute comparison via the actual relative chain map. -/
theorem quasiIso_unit_of_relative {X Y : SSet.{u}} (f : X ⟶ Y)
    [Mono f] [Mono ((Sg).map f)] (hX : QuasiIso ((N).map (sSetTopAdj.unit.app X)))
    (hrel : QuasiIso (relativeCharacteristicChains A f).τ₃) :
    QuasiIso ((N).map (sSetTopAdj.unit.app Y)) := by
  let : QuasiIso (relativeCharacteristicChains A f).τ₁ := hX
  exact quasiIso_middle_of_shortExact (normalizedCokernelSequence_shortExact A f)
    (normalizedCokernelSequence_shortExact A ((Sg).map f)) (relativeCharacteristicChains A f)

end RelativeComparison

section AlgebraicAttachments

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

private def linearMapsFrom : ModuleCat.{u} R ⥤ Type u where
  obj B := A ⟶ B
  map f := ↾fun g => g ≫ f

private def coefficientAdjunction : finsuppFunctor R A ⊣ linearMapsFrom A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun I B =>
        { toFun := fun f => ↾fun i => ModuleCat.ofHom (Finsupp.lsingle i) ≫ f
          invFun := fun g => ModuleCat.ofHom (Finsupp.lsum R fun i => (g i).hom)
          left_inv := by
            intro f
            apply ModuleCat.hom_ext
            apply Finsupp.lhom_ext
            intro i a
            change Finsupp.lsum R (fun j => f.hom.comp (Finsupp.lsingle j)) (single i a) = _
            rw [Finsupp.lsum_single]
            rfl
          right_inv := by
            intro g
            apply ConcreteCategory.hom_ext
            intro i
            apply ModuleCat.hom_ext
            ext a
            change Finsupp.lsum R (fun j => (g j).hom) (single i a) = _
            exact Finsupp.lsum_single _ _ _ _ }
      homEquiv_naturality_left_symm := by
        intro I J B f g
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro i a
        change Finsupp.lsum R (fun j => (g (f j)).hom) (single i a) =
          Finsupp.lsum R (fun j => (g j).hom) (Finsupp.mapDomain f (single i a))
        rw [Finsupp.mapDomain_single, Finsupp.lsum_single, Finsupp.lsum_single]
      homEquiv_naturality_right := by
        intro I B D f g
        apply ConcreteCategory.hom_ext
        intro i
        exact (Category.assoc (ModuleCat.ofHom (Finsupp.lsingle i) :
          A ⟶ (finsuppFunctor.{r,u,u} R A).obj I) f g).symm }

private instance finsupp_isLeftAdjoint : (finsuppFunctor.{r,u,u} R A).IsLeftAdjoint :=
  (coefficientAdjunction A).isLeftAdjoint

private instance normalized_preservesColimits :
    PreservesColimits (((normalizedChains R).obj A)) := by
  let W := (SimplicialObject.whiskering _ _).obj (finsuppFunctor.{r,u,u} R A)
  let E : SimplicialObject (ModuleCat.{u} R) ≌ ChainComplex (ModuleCat.{u} R) ℕ :=
    CategoryTheory.Abelian.DoldKan.equivalence
  change PreservesColimits (W ⋙ E.functor)
  have : PreservesColimits W := by
    change PreservesColimits ((Functor.whiskeringRight _ _ _).obj (finsuppFunctor.{r,u,u} R A))
    infer_instance
  infer_instance

/-- A simplicial pushout induces the isomorphism on normalized relative
chains defined by the actual map of pairs. -/
theorem isIso_normalizedCokernelMap_of_pushout {X Y W Z : SSet.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (h : IsPushout t l r b) :
    IsIso (cokernel.map (((normalizedChains R).obj A).map t) (((normalizedChains R).obj A).map b)
      (((normalizedChains R).obj A).map l) (((normalizedChains R).obj A).map r)
      (h.map ((normalizedChains R).obj A)).w) :=
  isIso_cokernel_map_of_isPushout (h.map ((normalizedChains R).obj A))

end AlgebraicAttachments

section Coproducts

private def singularCofanIsColimit {J : Type u} (X : J → TopCat.{u}) :
    IsColimit (TopCat.toSSet.mapCocone (TopCat.sigmaCofan X)) := by
  apply evaluationJointlyReflectsColimits
  rintro ⟨⟨n⟩⟩
  let F := TopCat.toSSet.{u} ⋙ (evaluation _ _).obj (op ⦋n⦌)
  let c := Cofan.mk (F.obj (TopCat.of (Σ i, X i))) (fun i => F.map (TopCat.sigmaι X i))
  change IsColimit (F.mapCocone (TopCat.sigmaCofan X))
  refine (isColimitMapCoconeCofanMkEquiv F X (TopCat.sigmaι X)).symm ?_
  change IsColimit c
  apply Classical.choice
  apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma c).mpr
  have he : c.cofanTypes.fromSigma = (P202.OrdinaryHomologyAxioms.simplexSigmaEquiv X n).symm :=
    funext fun ⟨i, s⟩ => (P202.OrdinaryHomologyAxioms.simplexSigmaEquiv_symm X n i s).symm
  rw [he]
  exact (P202.OrdinaryHomologyAxioms.simplexSigmaEquiv X n).symm.bijective

private instance singularSet_preservesCoproducts (J : Type u) :
    PreservesColimitsOfShape (Discrete J) TopCat.toSSet.{u} where
  preservesColimit {K} := by
    let e := Discrete.natIsoFunctor (F := K)
    have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) TopCat.toSSet.{u} :=
      preservesColimit_of_preserves_colimit_cocone (TopCat.sigmaCofanIsColimit _)
        (singularCofanIsColimit _)
    exact preservesColimit_of_iso_diagram _ e.symm

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

set_option quotPrecheck false
local notation "N" => ((normalizedChains R).obj A)
local notation "Sg" => (realization ⋙ TopCat.toSSet)

open P202.OrdinaryHomologyAxioms in
/-- The canonical unit comparison is closed under arbitrary simplicial
coproducts. The empty coproduct is included. -/
theorem quasiIso_unit_of_coproduct {J : Type u} {X : J → SSet.{u}} (c : Cofan X) (hc : IsColimit c)
    (h : ∀ i, QuasiIso ((N).map (sSetTopAdj.unit.app (X i)))) :
    QuasiIso ((N).map (sSetTopAdj.unit.app c.pt)) := by
  let D := ModuleCat.{u} R
  let : HasExactColimitsOfShape (Discrete J) D := moduleExactCoproducts (I := J) (R := R)
  let s := (characteristicChains R).app A
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n
  let t := Functor.whiskerRight s H
  have hc₁ : IsColimit (((N) ⋙ H).mapCocone c) :=
    complexHomologyIsColimit _ _ (isColimitOfPreserves (N) hc) n
  have hc₂ : IsColimit ((((Sg) ⋙ N) ⋙ H).mapCocone c) :=
    complexHomologyIsColimit _ _ (isColimitOfPreserves ((Sg) ⋙ N) hc) n
  let e : (Discrete.functor X ⋙ N) ⋙ H ≅ (Discrete.functor X ⋙ (Sg) ⋙ N) ⋙ H :=
    Discrete.natIso fun j => by
      have := h j.as
      exact isoOfQuasiIsoAt ((N).map (sSetTopAdj.unit.app (X j.as))) n
  let c₂ := (((Sg) ⋙ N) ⋙ H).mapCocone c
  let i : ((N) ⋙ H).mapCocone c ≅ (Cocone.precompose e.hom).obj c₂ :=
    Cocone.ext (hc₁.coconePointUniqueUpToIso (IsColimit.precomposeHomEquiv e c₂ |>.symm hc₂))
      (fun j => by
        exact hc₁.comp_coconePointUniqueUpToIso_hom
          (IsColimit.precomposeHomEquiv e c₂ |>.symm hc₂) j)
  have w : i.hom.hom = t.app c.pt := by
    apply hc₁.hom_ext
    intro j
    exact (i.hom.w j).trans (t.naturality (c.ι.app j)).symm
  change IsIso (t.app c.pt)
  rw [← w]
  infer_instance

end Coproducts

section QuotientPushout

open P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient

private abbrev inclusionPair {U V : TopCat.{u}} (i : U ⟶ V) : Pair.{u} :=
  ⟨V, Set.range i⟩

private def inclusionPairMap {U V X Y : TopCat.{u}} {i : U ⟶ V} {j : X ⟶ Y}
    (a : U ⟶ X) (b : V ⟶ Y) (w : i ≫ b = a ≫ j) :
    inclusionPair i ⟶ inclusionPair j :=
  ⟨b, fun _ ⟨x, hx⟩ => ⟨a x, by
    rw [← TopCat.comp_app, ← w, TopCat.comp_app, hx]⟩⟩

private def quotientDesc {U V Z : TopCat.{u}} {i : U ⟶ V} (g : V ⟶ Z)
    (hg : ∀ x y : U, g (i x) = g (i y)) : quotientSpace (inclusionPair i) ⟶ Z :=
  let h (a b : V) (hab : (collapseSetoid (inclusionPair i)).r a b) : g a = g b := by
    rcases hab with rfl | ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    · rfl
    · exact hg x y
  TopCat.ofHom ⟨Quotient.lift g h, g.hom.continuous.quotient_lift h⟩

private theorem quotientProjection_epi (P : Pair.{u}) : Epi (quotientProjection P) :=
  (TopCat.epi_iff_surjective _).mpr Quotient.exists_rep

private def pushoutCollapseHom {B C D E : TopCat.{u}} {t : B ⟶ C} {l : B ⟶ D}
    {r : C ⟶ E} {b : D ⟶ E}
    (h : IsPushout t l r b) (a : B) :
    quotientSpace (inclusionPair l) ≅ quotientSpace (inclusionPair r) := by
  let pl := quotientProjection (inclusionPair l)
  let pr := quotientProjection (inclusionPair r)
  have hl (x y : B) : pl (l x) = pl (l y) :=
    Quotient.sound (Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)
  have hr (x y : C) : pr (r x) = pr (r y) :=
    Quotient.sound (Or.inr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)
  let α := quotientDesc (b ≫ pr) (i := l) (by
    intro x y
    change (l ≫ b ≫ pr) x = (l ≫ b ≫ pr) y
    rw [← Category.assoc, ← h.w]
    exact hr _ _)
  let c : C ⟶ quotientSpace (inclusionPair l) :=
    TopCat.ofHom (ContinuousMap.const _ (pl (l a)))
  let β₀ : E ⟶ quotientSpace (inclusionPair l) :=
    h.desc c pl (by ext x; exact hl a x)
  have hb : b ≫ β₀ = pl := IsPushout.inr_desc _ _ _ _
  have hc : r ≫ β₀ = c := IsPushout.inl_desc _ _ _ _
  let β := quotientDesc β₀ (i := r) (by
    intro x y
    change (r ≫ β₀) x = (r ≫ β₀) y
    rw [hc]
    rfl)
  have hα : pl ≫ α = b ≫ pr := rfl
  have hβ : pr ≫ β = β₀ := rfl
  letI := quotientProjection_epi (inclusionPair l)
  letI := quotientProjection_epi (inclusionPair r)
  refine ⟨α, β, ?_, ?_⟩
  · apply (cancel_epi pl).mp
    rw [← Category.assoc, hα, Category.assoc, hβ, hb, Category.comp_id]
  · apply (cancel_epi pr).mp
    rw [← Category.assoc, hβ, Category.comp_id]
    apply h.hom_ext
    · rw [← Category.assoc, hc]
      ext x
      change (pl ≫ α) (l a) = pr (r x)
      rw [hα]
      change pr ((l ≫ b) a) = _
      rw [← h.w]
      exact hr _ _
    · rw [← Category.assoc, hb, hα]

private def pushoutCollapsePairIso {B C D E : TopCat.{u}} {t : B ⟶ C} {l : B ⟶ D}
    {r : C ⟶ E} {b : D ⟶ E}
    (h : IsPushout t l r b) (a : B) :
    quotientPair (inclusionPair l) ≅ quotientPair (inclusionPair r) := by
  let e := pushoutCollapseHom h a
  have he : quotientProjection (inclusionPair l) ≫ e.hom =
      b ≫ quotientProjection (inclusionPair r) := rfl
  refine ⟨⟨e.hom, ?_⟩, ⟨e.inv, ?_⟩, PairMap.ext _ _ e.hom_inv_id,
    PairMap.ext _ _ e.inv_hom_id⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨r (t x), Set.mem_range_self _, ?_⟩
    change quotientProjection (inclusionPair r) ((t ≫ r) x) =
      (quotientProjection (inclusionPair l) ≫ e.hom) (l x)
    rw [h.w, he]
    rfl
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨l a, Set.mem_range_self _, ?_⟩
    apply (TopCat.mono_iff_injective e.hom).mp inferInstance
    change (quotientProjection (inclusionPair l) ≫ e.hom) (l a) =
      (e.inv ≫ e.hom) (quotientProjection (inclusionPair r) (r x))
    rw [he, e.inv_hom_id]
    change quotientProjection (inclusionPair r) ((l ≫ b) a) = _
    rw [← h.w]
    exact Quotient.sound (Or.inr ⟨⟨t a, rfl⟩, ⟨x, rfl⟩⟩)

private theorem quotientPairMap_transport {P Q P' Q' : Pair.{u}}
    (hp : P = P') (hq : Q = Q') (f : P' ⟶ Q')
    (e : quotientPair P' ≅ quotientPair Q')
    (w : f ≫ quotientPairMap Q' = quotientPairMap P' ≫ e.hom) :
    (eqToHom hp ≫ f ≫ eqToHom hq.symm) ≫ quotientPairMap Q =
      quotientPairMap P ≫ ((eqToIso (congrArg quotientPair hp)) ≪≫ e ≪≫
        eqToIso (congrArg quotientPair hq.symm)).hom := by
  subst P Q
  simpa using w

private theorem relativeSingularMap_quasiIso_of_pushout {B C D E : TopCat.{u}} {t : B ⟶ C}
    {l : B ⟶ D} {r : C ⟶ E} {b : D ⟶ E}
    (h : IsPushout t l r b) (a : B)
    (P Q : Data.{u}) (hP : P.pair = inclusionPair l) (hQ : Q.pair = inclusionPair r)
    {R : Type r} [CommRing R] (A : ModuleCat.{u} R) :
    QuasiIso (relativeMap (P202Specs.SingularChains.chainFunctor R A) (inclusionPairMap t b h.w.symm)) := by
  let e := pushoutCollapsePairIso h a
  let e' := (eqToIso (congrArg quotientPair hP)) ≪≫ e ≪≫
    eqToIso (congrArg quotientPair hQ.symm)
  let f := eqToHom hP ≫ inclusionPairMap t b h.w.symm ≫ eqToHom hQ.symm
  have w : f ≫ quotientPairMap Q.pair = quotientPairMap P.pair ≫ e'.hom := by
    apply quotientPairMap_transport hP hQ
    apply PairMap.ext
    rfl
  have q : QuasiIso (relativeMap (P202Specs.SingularChains.chainFunctor R A) f) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact P202.SimplicialComparison.ModuleCoefficients.moduleRelativeMap_of_quotientPairIso
      R A P Q f e'.hom w n
  let F := relativeFunctor (P202Specs.SingularChains.chainFunctor R A)
  change QuasiIso (F.map f) at q
  dsimp only [f] at q
  rw [F.map_comp, F.map_comp, quasiIso_iff_comp_left, quasiIso_iff_comp_right] at q
  exact q

end QuotientPushout

section RealizedAttachments

open P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient
open P202.Cellular (CWStructure)

open private realizationMonoHomeomorph realizationMonoHomeomorph_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private theorem range_realizationMono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    letI := Topology.realizationCWStructure Y
    Set.range (realization.map f) = (Topology.realizationCWSubcomplex (SSet.Subcomplex.range f)).carrier := by
  let := Topology.realizationCWStructure Y
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [← realizationMonoHomeomorph_apply f x]
    exact (realizationMonoHomeomorph f x).property
  · intro h
    obtain ⟨x, hx⟩ := (realizationMonoHomeomorph f).surjective ⟨y,h⟩
    exact ⟨x, (realizationMonoHomeomorph_apply f x).symm.trans (congrArg Subtype.val hx)⟩

private theorem isClosedEmbedding_realizationMap {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Topology.IsClosedEmbedding (realization.map f) := by
  let := Topology.realizationCWStructure Y
  have he : (realization.map f : realization.obj X → realization.obj Y) =
      Subtype.val ∘ realizationMonoHomeomorph f := by
    funext x
    exact (realizationMonoHomeomorph_apply f x).symm
  rw [he]
  have hc : IsClosed (Topology.realizationCWSubcomplex (SSet.Subcomplex.range f)).carrier := by
    rw [Topology.realizationCWSubcomplex_carrier]
    exact (Topology.realizationSubcomplexClosedEmbedding _).isClosed_range
  exact hc.isClosedEmbedding_subtypeVal.comp (realizationMonoHomeomorph f).isClosedEmbedding

private def realizedPairGoodData {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (a : realization.obj X) :
    Data.{u} := by
  letI := Topology.realizationCWStructure Y
  let K := Topology.realizationCWSubcomplex (SSet.Subcomplex.range f)
  let h := P202.Topology.subcomplexNeighborhood K
  let U := Classical.choose h
  have hU := (Classical.choose_spec h).1
  have hret := (Classical.choose_spec h).2
  let H := Classical.choose hret.2
  have hH := Classical.choose_spec hret.2
  exact
    { pair := inclusionPair (realization.map f)
      nonempty := ⟨realization.map f a, Set.mem_range_self _⟩
      closed := (isClosedEmbedding_realizationMap f).isClosed_range
      neighborhood := U
      open_neighborhood := hU
      subset_neighborhood := by
        change Set.range (realization.map f) ⊆ U
        rw [range_realizationMono]
        exact hret.1
      deformation := H.comp ⟨Prod.swap, continuous_swap⟩
      at_zero := hH.1
      at_one := by
        intro x
        change (H (x, 1)).val ∈ Set.range (realization.map f)
        rw [range_realizationMono]
        exact hH.2.1 x
      fixes := by
        intro t x hx
        apply hH.2.2 x t
        change x.val ∈ Set.range (realization.map f) at hx
        rwa [range_realizationMono] at hx }

private theorem realizedPairGoodData_pair {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (a : realization.obj X) :
    (realizedPairGoodData f a).pair = inclusionPair (realization.map f) :=
  rfl

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

set_option quotPrecheck false
local notation "N" => ((normalizedChains R).obj A)
private abbrev normalizedSingularFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  TopCat.toSSet ⋙ N

private abbrev unnormalizedSingularFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  P202Specs.SingularChains.chainFunctor R A

local notation "Sn" => (normalizedSingularFunctor A)
local notation "Sg" => (realization ⋙ TopCat.toSSet)
local notation "Su" => (unnormalizedSingularFunctor A)

private abbrev singularMooreInclusion : Sn ⟶ Su :=
  Functor.whiskerLeft TopCat.toSSet (mooreInclusion A)

private def normalizePair (P : Pair.{u}) : relativeComplex Sn P ⟶ relativeComplex Su P :=
  cokernel.map _ _ ((singularMooreInclusion A).app P.sub)
    ((singularMooreInclusion A).app P.space) ((singularMooreInclusion A).naturality P.inclusion)

@[reassoc]
private theorem normalizePair_π (P : Pair.{u}) :
    projection Sn P ≫ normalizePair A P =
      (singularMooreInclusion A).app P.space ≫ projection Su P :=
  cokernel.π_desc ..

private def normalizeRelative : relativeFunctor Sn ⟶ relativeFunctor Su where
  app := normalizePair A
  naturality P Q f := by
    change relativeMap Sn f ≫ normalizePair A Q = normalizePair A P ≫ relativeMap Su f
    apply (cancel_epi (projection Sn P)).mp
    rw [projection_map_assoc, normalizePair_π, normalizePair_π_assoc, projection_map,
      ← Category.assoc, (singularMooreInclusion A).naturality, Category.assoc]

private theorem normalizeRelative_quasiIso (P : Pair.{u}) : QuasiIso ((normalizeRelative A).app P) := by
  let j := singularMooreInclusion A
  let f : sequence Sn P ⟶ sequence Su P :=
    ShortComplex.Hom.mk (j.app P.sub) (j.app P.space) ((normalizeRelative A).app P)
      (j.naturality P.inclusion).symm (cokernel.π_desc ..).symm
  have : Mono P.inclusion := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  have hs : (sequence Sn P).ShortExact :=
    normalizedCokernelSequence_shortExact A (TopCat.toSSet.map P.inclusion)
  have ht : (sequence Su P).ShortExact := by
    exact { exact := ShortComplex.cokernelSequence_exact _
            mono_f := P202.RelativeSingularChains.inclusion_mono R A P }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ f hs ht
    (mooreInclusion_quasiIso A _) (mooreInclusion_quasiIso A _)

private theorem normalizedRelative_quasiIso_of_unnormalized {P Q : Pair.{u}} (f : P ⟶ Q)
    (h : QuasiIso (relativeMap Su f)) : QuasiIso (relativeMap Sn f) := by
  have : QuasiIso ((normalizeRelative A).app P) := normalizeRelative_quasiIso A P
  have : QuasiIso ((normalizeRelative A).app Q) := normalizeRelative_quasiIso A Q
  have : QuasiIso ((relativeFunctor Su).map f) := h
  apply (quasiIso_iff_comp_right _ ((normalizeRelative A).app Q)).mp
  change QuasiIso ((relativeFunctor Sn).map f ≫ ((normalizeRelative A).app Q))
  rw [(normalizeRelative A).naturality f]
  infer_instance

private def inclusionRangeIso {U V : TopCat.{u}} {f : U ⟶ V} (hf : Topology.IsEmbedding f) :
    U ≅ (inclusionPair f).sub :=
  TopCat.isoOfHomeo hf.toHomeomorph

private def relativeRangeIso {U V : TopCat.{u}} {f : U ⟶ V} (hf : Topology.IsEmbedding f) :
    cokernel ((Sn).map f) ≅ relativeComplex Sn (inclusionPair f) := by
  let i := inclusionRangeIso hf
  refine cokernel.mapIso _ _ ((Sn).mapIso i) (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id]
  change (Sn).map f = (Sn).map i.hom ≫ (Sn).map (inclusionPair f).inclusion
  rw [← Functor.map_comp]
  rfl

private theorem relativeRangeIso_naturality {U V X Y : TopCat.{u}} {f : U ⟶ V} {g : X ⟶ Y}
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (a : U ⟶ X) (b : V ⟶ Y) (w : f ≫ b = a ≫ g) :
    cokernel.map ((Sn).map f) ((Sn).map g) ((Sn).map a) ((Sn).map b)
        (by rw [← Functor.map_comp, ← Functor.map_comp, w]) ≫ (relativeRangeIso A hg).hom =
      (relativeRangeIso A hf).hom ≫ relativeMap Sn (inclusionPairMap a b w) := by
  let F := Sn
  let m := cokernel.map (F.map f) (F.map g) (F.map a) (F.map b)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])
  change m ≫ (relativeRangeIso A hg).hom =
    (relativeRangeIso A hf).hom ≫ relativeMap F (inclusionPairMap a b w)
  apply (cancel_epi (cokernel.π (F.map f))).mp
  have hm : cokernel.π (F.map f) ≫ m = F.map b ≫ cokernel.π (F.map g) := cokernel.π_desc ..
  have h {U V : TopCat.{u}} (f : U ⟶ V) (hf : Topology.IsEmbedding f) :
      cokernel.π (F.map f) ≫ (relativeRangeIso A hf).hom = projection F (inclusionPair f) := by
    unfold relativeRangeIso
    rw [cokernel.mapIso_hom, cokernel.π_desc, Iso.refl_hom, Category.id_comp]
  rw [reassoc_of% hm, h, reassoc_of% (h f hf), projection_map]
  rfl

private instance singularSet_preservesFiniteCoproducts :
    PreservesFiniteCoproducts TopCat.toSSet.{u} where
  preserves n := preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)) _

private def isInitial_of_emptyTop (X : TopCat.{u}) [IsEmpty X] : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun Y => TopCat.ofHom (⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩ : C(X, Y)))
    (fun Y f => by ext x; exact isEmptyElim x)

private theorem quasiIso_realizedCokernelMap_of_pushout
    {X Y W Z : SSet.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    [Mono l] [Mono r] (h : IsPushout t l r b) :
    QuasiIso (cokernel.map ((N).map ((Sg).map l)) ((N).map ((Sg).map r))
      ((N).map ((Sg).map t)) ((N).map ((Sg).map b))
      (by rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp, h.w])) := by
  let q := h.map realization
  let k := inclusionPairMap (realization.map t) (realization.map b) q.w.symm
  let hl := (isClosedEmbedding_realizationMap l).isEmbedding
  let hr := (isClosedEmbedding_realizationMap r).isEmbedding
  let e₁ := relativeRangeIso A hl
  let e₂ := relativeRangeIso A hr
  by_cases hx : Nonempty (realization.obj X)
  · obtain ⟨x⟩ := hx
    have h₁ : QuasiIso (relativeMap Su k) :=
      relativeSingularMap_quasiIso_of_pushout q x
        (realizedPairGoodData l x) (realizedPairGoodData r (realization.map t x))
        (realizedPairGoodData_pair _ _) (realizedPairGoodData_pair _ _) A
    have h₂ := normalizedRelative_quasiIso_of_unnormalized A k h₁
    apply (quasiIso_iff_comp_right _ e₂.hom).mp
    change QuasiIso (cokernel.map ((Sn).map (realization.map l)) ((Sn).map (realization.map r))
      ((Sn).map (realization.map t)) ((Sn).map (realization.map b)) _ ≫
        (relativeRangeIso A hr).hom)
    rw [relativeRangeIso_naturality A hl hr _ _ q.w.symm]
    exact inferInstanceAs (QuasiIso (e₁.hom ≫ relativeMap Sn k))
  · let : IsEmpty (realization.obj X) := not_nonempty_iff.mp hx
    let i := isInitial_of_emptyTop (realization.obj X)
    let g := isCoproductOfIsInitialIsPushout _ _ _ _ i q.isColimit
    have i' := i.isInitialObj Sn
    let g' := mapIsColimitOfPreservesOfIsColimit Sn (realization.map r) (realization.map b) g
    have sq : IsPushout ((Sn).map (realization.map t)) ((Sn).map (realization.map l))
        ((Sn).map (realization.map r)) ((Sn).map (realization.map b)) :=
      IsPushout.of_isColimit (isPushoutOfIsInitialIsCoproduct _ _ _ _ i' g')
    have := isIso_cokernel_map_of_isPushout sq.flip
    exact inferInstanceAs (QuasiIso (cokernel.map _ _ _ _ sq.flip.w))

private theorem quasiIso_unit_of_pushout
    {X Y W Z : SSet.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    [Mono l] [Mono r] (h : IsPushout t l r b)
    (hX : QuasiIso ((N).map (sSetTopAdj.unit.app X)))
    (hY : QuasiIso ((N).map (sSetTopAdj.unit.app Y)))
    (hW : QuasiIso ((N).map (sSetTopAdj.unit.app W))) :
    QuasiIso ((N).map (sSetTopAdj.unit.app Z)) := by
  let l' := (N).map l
  let r' := (N).map r
  let l'' := (N).map ((Sg).map l)
  let r'' := (N).map ((Sg).map r)
  let nl : cokernel l' ⟶ cokernel l'' := (relativeCharacteristicChains A l).τ₃
  let nr : cokernel r' ⟶ cokernel r'' := (relativeCharacteristicChains A r).τ₃
  let d := cokernel.map l' r' ((N).map t) ((N).map b) (h.map (N)).flip.w
  let e := cokernel.map l'' r'' ((N).map ((Sg).map t)) ((N).map ((Sg).map b))
    (by rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h.w])
  have hl : Mono (realization.map l) :=
    (TopCat.mono_iff_injective _).mpr (isClosedEmbedding_realizationMap l).injective
  have hr : Mono (realization.map r) :=
    (TopCat.mono_iff_injective _).mpr (isClosedEmbedding_realizationMap r).injective
  have : Mono ((Sg).map l) := inferInstanceAs (Mono (TopCat.toSSet.map (realization.map l)))
  have : Mono ((Sg).map r) := inferInstanceAs (Mono (TopCat.toSSet.map (realization.map r)))
  have : QuasiIso nl := relativeCharacteristicChains_quasiIso A l hX hW
  have : QuasiIso e := quasiIso_realizedCokernelMap_of_pushout A h
  have : IsIso d := isIso_normalizedCokernelMap_of_pushout A h.flip
  have w : d ≫ nr = nl ≫ e := by
    apply (cancel_epi (cokernel.π l')).mp
    have hd : cokernel.π l' ≫ d = (N).map b ≫ cokernel.π r' := cokernel.π_desc ..
    have he : cokernel.π l'' ≫ e = (N).map ((Sg).map b) ≫ cokernel.π r'' := cokernel.π_desc ..
    have hl : cokernel.π l' ≫ nl = (N).map (sSetTopAdj.unit.app W) ≫ cokernel.π l'' :=
      ((relativeCharacteristicChains A l).comm₂₃).symm
    have hr : cokernel.π r' ≫ nr = (N).map (sSetTopAdj.unit.app Z) ≫ cokernel.π r'' :=
      ((relativeCharacteristicChains A r).comm₂₃).symm
    rw [reassoc_of% hd, hr, reassoc_of% hl, he]
    have wb : (N).map b ≫ (N).map (sSetTopAdj.unit.app Z) =
        (N).map (sSetTopAdj.unit.app W) ≫ (N).map ((Sg).map b) :=
      ((characteristicChains R).app A).naturality b
    simp only [← Category.assoc, wb]
  have : QuasiIso nr := by
    apply (quasiIso_iff_comp_left d nr).mp
    rw [w]
    infer_instance
  exact quasiIso_unit_of_relative A r hY this

end RealizedAttachments



section SkeletalInduction

variable {R : Type r} [CommRing R] (A : ModuleCat.{u} R)

set_option quotPrecheck false
local notation "N" => ((normalizedChains R).obj A)
local notation "Sg" => (realization ⋙ TopCat.toSSet)

private theorem quasiIso_unit_of_initial (X : SSet.{u}) (h : IsInitial X) :
    QuasiIso ((N).map (sSetTopAdj.unit.app X)) := by
  let i := h.isInitialObj (N)
  let j := h.isInitialObj ((Sg) ⋙ N)
  let e := i.uniqueUpToIso j
  have w : (N).map (sSetTopAdj.unit.app X) = e.hom := i.hom_ext _ _
  rw [w]
  infer_instance

private theorem quasiIso_unit_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (hX : QuasiIso ((N).map (sSetTopAdj.unit.app X))) :
    QuasiIso ((N).map (sSetTopAdj.unit.app Y)) := by
  have w : (N).map e.hom ≫ (N).map (sSetTopAdj.unit.app Y) =
      (N).map (sSetTopAdj.unit.app X) ≫ (N).map ((Sg).map e.hom) :=
    ((characteristicChains R).app A).naturality e.hom
  apply (quasiIso_iff_comp_left ((N).map e.hom) _).mp
  rw [w]
  infer_instance

private theorem skeleton_dimensionLT (X : SSet.{u}) (m : ℕ) :
    SSet.HasDimensionLT (X.skeleton m : SSet.{u}) m := by
  constructor
  intro n hn
  apply Set.eq_univ_iff_forall.mpr
  intro y
  by_contra hy
  let a : X.nonDegenerate n :=
    ⟨y.val, (SSet.Subcomplex.mem_nonDegenerate_iff (X.skeleton m) y).mp hy⟩
  exact (not_lt_of_ge hn) ((X.mem_skeleton_obj_iff_of_nonDegenerate a m).mp y.prop)

private theorem skeleton_eq_top (X : SSet.{u}) (m : ℕ) [X.HasDimensionLT m] :
    X.skeleton m = ⊤ := by
  rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ m]
  intro n hn x _
  exact X.mem_skeleton x hn

open SSet.relativeCellComplexOfMono in
private theorem quasiIso_unit_dimensionLT :
    ∀ (m : ℕ) (X : SSet.{u}), X.HasDimensionLT m →
      QuasiIso ((N).map (sSetTopAdj.unit.app X)) := by
  intro m
  induction m with
  | zero =>
    intro X h
    have : (⊥ : X.Subcomplex) = ⊤ := (X.skeleton_zero.symm).trans (skeleton_eq_top X 0)
    have i : IsInitial X := (SSet.Subcomplex.isInitialBot (X := X)).ofIso
      (SSet.Subcomplex.eqToIso this ≪≫ SSet.Subcomplex.topIso X)
    exact quasiIso_unit_of_initial A X i
  | succ m ih =>
    intro X h
    let i := (⊥ : X.Subcomplex).ι
    have sk (k : ℕ) : SSet.skeletonOfMono i k = X.skeleton k := by
      simp [i, SSet.skeletonOfMono]
    have hY : QuasiIso ((N).map (sSetTopAdj.unit.app (SSet.skeletonOfMono i m : SSet.{u}))) := by
      apply ih
      rw [sk]
      exact skeleton_dimensionLT X m
    let boundaryCofan := Cofan.mk (sigmaBoundary i m) (Cell.ιSigmaBoundary (i := i) (d := m))
    let simplexCofan := Cofan.mk (sigmaStdSimplex i m) (Cell.ιSigmaStdSimplex (i := i) (d := m))
    have hX : QuasiIso ((N).map (sSetTopAdj.unit.app (sigmaBoundary i m))) :=
      quasiIso_unit_of_coproduct A boundaryCofan (coproductIsCoproduct _) fun _ =>
        ih _ inferInstance
    have hW : QuasiIso ((N).map (sSetTopAdj.unit.app (sigmaStdSimplex i m))) :=
      quasiIso_unit_of_coproduct A simplexCofan (coproductIsCoproduct _) fun _ =>
        quasiIso_unit_standardSimplex A m
    have hs := quasiIso_unit_of_pushout A (SSet.relativeCellComplexOfMono.isPushout i m) hX hY hW
    have ht := (sk (m+1)).trans (skeleton_eq_top X (m+1))
    exact quasiIso_unit_of_iso A
      (SSet.Subcomplex.eqToIso ht ≪≫ SSet.Subcomplex.topIso X) hs

/-- The canonical characteristic map induces the homology comparison for
arbitrary simplicial sets, with constant module coefficients. -/
theorem realizationComparison : SimplicialHomologySpec.realizationComparison.{u,r} R := by
  intro A X
  apply realizationComparison_of_skeleta A
  intro Y m
  exact quasiIso_unit_dimensionLT A m _ (skeleton_dimensionLT Y m)

end SkeletalInduction

section IntegralComparison

private def integralCoeffLiftIso :
    P202Specs.SingularChains.finsuppFunctor.{0,0,u} ℤ ℤ ≅
      P202Specs.SingularChains.finsuppFunctor.{0,u,u} ℤ (ULift.{u} ℤ) := by
  let lm : ℤ ≃ₗ[ℤ] ULift.{u} ℤ := ULift.moduleEquiv.symm
  let e (I : Type u) := (Finsupp.mapRange.linearEquiv (α := I) lm).toModuleIso
  refine NatIso.ofComponents e ?_
  intro I J f
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i a
  change Finsupp.mapRange lm lm.map_zero (Finsupp.mapDomain f (single i a)) =
      Finsupp.mapDomain f (Finsupp.mapRange lm lm.map_zero (single i a))
  rw [Finsupp.mapDomain_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
    Finsupp.mapDomain_single]

private def normalizedIntegralLiftIso :
    normalizedIntegralChains.{u} ≅ (normalizedChains ℤ).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ)) :=
  Functor.isoWhiskerRight ((SimplicialObject.whiskering _ _).mapIso integralCoeffLiftIso)
    (AlgebraicTopology.normalizedMooreComplex _)

theorem quasiIso_unit_integral (X : SSet.{u}) :
    QuasiIso (normalizedIntegralChains.map (sSetTopAdj.unit.app X)) := by
  let i := normalizedIntegralLiftIso.{u}
  have h := (show SimplicialHomologySpec.realizationComparison.{u,0} ℤ from realizationComparison)
    (ModuleCat.of ℤ (ULift.{u} ℤ)) X
  let f := sSetTopAdj.unit.app X
  apply (quasiIso_iff_comp_right _ (i.hom.app _)).mp
  rw [i.hom.naturality f]
  exact quasiIso_comp _ _

/-- The geometric comparison with the integral bar homology, natural in
group homomorphisms. -/
theorem groupRealizationComparison : SimplicialHomologySpec.groupRealizationComparison.{u} :=
  groupRealizationComparison_of_integral quasiIso_unit_integral

end IntegralComparison

namespace DiagonalAssembly

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal)
open SimplicialHomologySpec (simplicialHomology totalHomology linearizedSets linearizedBisimplicial)
open SimplicialAcyclicModelsSpec (Coefficients Diagrams rectangle)
open BisimplicialNormalizationSpec
open BisimplicialNormalization

variable (R : Type r) [CommRing R]

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

set_option hygiene false in
local notation "V" => (Coefficients.{u} R)
set_option hygiene false in
local notation "D" => (Diagrams.{u} R)
set_option hygiene false in
local notation "L" => (SimplicialAcyclicModelsSpec.coefficientChains.{u} R).flip

/-- The linearization of the universal bisimplicial set, with the input
bisimplicial set and the coefficient module both left as variables. -/
private abbrev universalChains : BisimplicialObject D :=
  Functor.curry.obj ((𝟭 (BisimplicialSet.{u})).flip ⋙
    (Functor.whiskeringRight _ _ _).obj L)

private abbrev diagRaw := (rawDiagonal D).obj (universalChains R)
private abbrev totalRaw := (rawTotal D).obj (universalChains R)
private abbrev diagNorm := (normalizedDiagonal D).obj (universalChains R)
private abbrev totalNorm := (normalizedTotal D).obj (universalChains R)

private abbrev evaluateDiagram (X : BisimplicialSet.{u}) : D ⥤ V :=
  (evaluation _ _).obj X

private def evaluateRawDiagonal (X : BisimplicialSet.{u}) :
    ((evaluateDiagram R X).mapHomologicalComplex down).obj (diagRaw R) ≅
      (BisimplicialRectangleChainsSpec.rawDiagonal L).obj X :=
  (rawDiagonalComparison (evaluateDiagram R X)).app (universalChains R) ≪≫
    (((Functor.whiskeringLeft _ _ V).obj (Functor.diag SimplexCategoryᵒᵖ)) ⋙
      AlgebraicTopology.alternatingFaceMapComplex V).mapIso
        (Functor.currying.counitIso.app (X ⋙ L))

private def evaluateRawTotal (X : BisimplicialSet.{u}) :
    ((evaluateDiagram R X).mapHomologicalComplex down).obj (totalRaw R) ≅
      (BisimplicialRectangleChainsSpec.rawTotal L).obj X :=
  (rawTotalComparison (evaluateDiagram R X)).app (universalChains R)

private def singletonCoefficients :
    (L).obj PUnit.{u+1} ≅ 𝟭 (ModuleCat.{u} R) := by
  refine NatIso.ofComponents (fun A => (Finsupp.uniqueLinearEquiv R A PUnit.unit).toModuleIso) ?_
  intro A B f
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro x a
  cases x
  change Finsupp.mapRange.linearMap f.hom (Finsupp.single PUnit.unit a) PUnit.unit =
    f (Finsupp.single PUnit.unit a PUnit.unit)
  simp [Finsupp.mapRange.linearMap_apply]

private abbrev constantCoefficients : D :=
  (Functor.const _).obj (𝟭 (ModuleCat.{u} R))

private def vertexAugmentation : (diagRaw R).X 0 ⟶ constantCoefficients R where
  app X := (L).map (↾fun _ => PUnit.unit) ≫ (singletonCoefficients R).hom
  naturality X Y f := by
    change (L).map (f.app (op ⦋0⦌, op ⦋0⦌)) ≫
      (L).map (↾fun _ => PUnit.unit) ≫ (singletonCoefficients R).hom =
      ((L).map (↾fun _ => PUnit.unit) ≫ (singletonCoefficients R).hom) ≫ 𝟙 _
    rw [comp_id, ← Functor.map_comp_assoc]
    rfl

private def totalAugmentation : (totalRaw R).X 0 ⟶ constantCoefficients R :=
  (totalZeroIso ((rawDouble D).obj (universalChains R))).inv ≫ vertexAugmentation R

open private totalDegreeZero ι_totalDegreeZero
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRectangleChains

private theorem diagonalAugmentation_evaluation (X : BisimplicialSet.{u}) :
    (evaluateRawDiagonal R X).hom.f 0 ≫
      (BisimplicialRectangleChainsSpec.diagonalAugmentation L X).f 0 ≫
        (singletonCoefficients R).hom =
      (vertexAugmentation R).app X := by
  rw [evaluateRawDiagonal]
  simp only [Iso.trans_hom, HomologicalComplex.comp_f]
  change (𝟙 _ : _ ⟶ _) ≫ _ = _
  rw [id_comp]
  rw [BisimplicialRectangleChainsSpec.diagonalAugmentation,
    AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]
  change ((L).map (↾fun _ => PUnit.unit) ≫ 𝟙 _) ≫ (singletonCoefficients R).hom = _
  rw [comp_id]
  rfl

private theorem totalAugmentation_evaluation (X : BisimplicialSet.{u}) :
    (evaluateRawTotal R X).hom.f 0 ≫
      (BisimplicialRectangleChainsSpec.totalAugmentation L X).f 0 ≫
        (singletonCoefficients R).hom =
      (totalAugmentation R).app X := by
  let z := totalZeroIso ((rawDouble D).obj (universalChains R))
  have hz : IsIso ((evaluateDiagram R X).map z.hom) :=
    (evaluateDiagram R X).map_isIso _
  apply (cancel_epi ((evaluateDiagram R X).map z.hom)).mp
  have hι :
      (evaluateDiagram R X).map z.hom ≫ (evaluateRawTotal R X).hom.f 0 =
        ((BisimplicialRectangleChainsSpec.rawDouble L).obj X).ιTotal down 0 0 0 rfl :=
    rawTotalComparison_ι (evaluateDiagram R X) (universalChains R) 0 0 0 rfl
  have hInv :
      (evaluateDiagram R X).map z.hom ≫ z.inv.app X = 𝟙 _ :=
    congrArg (fun f => f.app X) z.hom_inv_id
  change (evaluateDiagram R X).map z.hom ≫ _ =
    (evaluateDiagram R X).map z.hom ≫ z.inv.app X ≫ (vertexAugmentation R).app X
  rw [reassoc_of% hι, reassoc_of% hInv]
  rw [show (BisimplicialRectangleChainsSpec.totalAugmentation L X).f 0 = _ from
      ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _]
  have h := ι_totalDegreeZero L X
  rw [reassoc_of% h]
  rfl

private theorem augmentedDifferentialOfEvaluation {K : ChainComplex D ℕ}
    (ε : K.X 0 ⟶ constantCoefficients R)
    {C : BisimplicialSet.{u} → ChainComplex V ℕ}
    (a : ∀ X, C X ⟶ (ChainComplex.single₀ V).obj ((L).obj PUnit.{u+1}))
    (i : ∀ X, ((evaluateDiagram R X).mapHomologicalComplex down).obj K ≅ C X)
    (h : ∀ X, (i X).hom.f 0 ≫ (a X).f 0 ≫ (singletonCoefficients R).hom = ε.app X) :
    K.d 1 0 ≫ ε = 0 := by
  apply NatTrans.ext
  funext X
  have hd : (C X).d 1 0 ≫ (a X).f 0 = 0 :=
    ((ChainComplex.toSingle₀Equiv _ _) (a X)).2
  change (((evaluateDiagram R X).mapHomologicalComplex down).obj K).d 1 0 ≫ ε.app X = 0
  rw [← h X, ← (i X).hom.comm_assoc]
  erw [reassoc_of% hd]
  exact comp_zero

private theorem localContractionOfEvaluation {K : ChainComplex D ℕ}
    (ε : K.X 0 ⟶ constantCoefficients R)
    {C : BisimplicialSet.{u} → ChainComplex V ℕ}
    (a : ∀ X, C X ⟶ (ChainComplex.single₀ V).obj ((L).obj PUnit.{u+1}))
    (i : ∀ X, ((evaluateDiagram R X).mapHomologicalComplex down).obj K ≅ C X)
    (h : ∀ X, (i X).hom.f 0 ≫ (a X).f 0 ≫ (singletonCoefficients R).hom = ε.app X)
    (contract : ∀ j : SimplicialAcyclicModelsSpec.Bidegree,
      ∃ e : HomotopyEquiv (C (rectangle j))
        ((ChainComplex.single₀ V).obj ((L).obj PUnit.{u+1})), e.hom = a (rectangle j)) :
    SimplicialAcyclicModelsSpec.LocallyHomotopyEquivalentToSingle ε := by
  intro j
  obtain ⟨e, he⟩ := contract j
  let j₀ := (ChainComplex.single₀ V).mapIso (singletonCoefficients R)
  refine ⟨(HomotopyEquiv.ofIso (i (rectangle j))).trans (e.trans (HomotopyEquiv.ofIso j₀)), ?_⟩
  simp only [HomotopyEquiv.trans_hom, HomologicalComplex.comp_f, he,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom]
  exact h (rectangle j)

private def retractSingleHomotopyEquiv {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] {K N : ChainComplex C ℕ} {A : C}
    (e : HomotopyEquiv K ((ChainComplex.single₀ C).obj A))
    (i : N ⟶ K) (p : K ⟶ N) (hs : i ≫ p = 𝟙 N) (h₀ : p.f 0 ≫ i.f 0 = 𝟙 _) :
    HomotopyEquiv N ((ChainComplex.single₀ C).obj A) where
  hom := i ≫ e.hom
  inv := e.inv ≫ p
  homotopyHomInvId := by
    simpa only [Category.assoc, id_comp, hs] using
      (e.homotopyHomInvId.compLeft i).compRight p
  homotopyInvHomId := by
    have h : p ≫ i ≫ e.hom = e.hom := by
      apply HomologicalComplex.to_single_hom_ext
      simp only [HomologicalComplex.comp_f, ← Category.assoc, h₀, id_comp]
    simpa only [Category.assoc, h] using e.homotopyInvHomId

private theorem localContractionOfRetract {K N : ChainComplex D ℕ}
    {T : D} (ε : K.X 0 ⟶ T)
    (h : SimplicialAcyclicModelsSpec.LocallyHomotopyEquivalentToSingle ε)
    (i : N ⟶ K) (p : K ⟶ N) (hs : i ≫ p = 𝟙 N) (h₀ : p.f 0 ≫ i.f 0 = 𝟙 _) :
    SimplicialAcyclicModelsSpec.LocallyHomotopyEquivalentToSingle (i.f 0 ≫ ε) := by
  intro j
  obtain ⟨e, he⟩ := h j
  let E := SimplicialAcyclicModelsSpec.atRectangle (R := R) j
  have hs' : E.map i ≫ E.map p = 𝟙 (E.obj N) := by rw [← E.map_comp, hs, E.map_id]
  have h₀' : (E.map p).f 0 ≫ (E.map i).f 0 = 𝟙 _ :=
    congrArg (fun f => f.app (rectangle j)) h₀
  refine ⟨retractSingleHomotopyEquiv e (E.map i) (E.map p) hs' h₀', ?_⟩
  change ((i.f 0).app (rectangle j) ≫ e.hom.f 0) ≫ _ =
    (i.f 0).app (rectangle j) ≫ ε.app (rectangle j)
  rw [Category.assoc, he]

private theorem diagNorm_lifts (n : ℕ) :
    SimplicialAcyclicModelsSpec.LiftsOnRectangles ((diagNorm.{u,r} R).X n) := by
  refine Topology.SimplicialAcyclicModels.retract_liftsOnRectangles
    (Q := (diagRaw R).X n)
    ⟨((diagonalInclusion D).app (universalChains R)).f n,
      ((diagonalProjection D).app (universalChains R)).f n, ?_⟩ ?_
  · exact congrArg (fun f => (f.app (universalChains R)).f n) (splittings D).1
  · exact Topology.SimplicialAcyclicModels.generators_liftOnRectangles (op ⦋n⦌, op ⦋n⦌)

private theorem totalRaw_lifts (n : ℕ) :
    SimplicialAcyclicModelsSpec.LiftsOnRectangles ((totalRaw.{u,r} R).X n) := by
  let F : Bidegree n → D := fun j => SimplicialAcyclicModelsSpec.degreeGenerators R
    (op ⦋j.val.1⦌, op ⦋j.val.2⦌)
  let e : (totalRaw R).X n ≅ ∐ F :=
    (rawCoproductIsColimit (universalChains R) n).coconePointUniqueUpToIso (coproductIsCoproduct F)
  have hF (j : Bidegree n) : SimplicialAcyclicModelsSpec.LiftsOnRectangles (F j) :=
    Topology.SimplicialAcyclicModels.generators_liftOnRectangles _
  have h : SimplicialAcyclicModelsSpec.LiftsOnRectangles (∐ F) :=
    @Topology.SimplicialAcyclicModels.coproduct_liftsOnRectangles R _ _ F _ hF
  exact @Topology.SimplicialAcyclicModels.retract_liftsOnRectangles R _
    ((totalRaw R).X n) (∐ F) ⟨e.hom, e.inv, e.hom_inv_id⟩ h

private theorem totalNorm_lifts (n : ℕ) :
    SimplicialAcyclicModelsSpec.LiftsOnRectangles ((totalNorm.{u,r} R).X n) :=
  Topology.SimplicialAcyclicModels.retract_liftsOnRectangles
    ⟨((totalInclusion D).app (universalChains R)).f n,
      ((totalProjection D).app (universalChains R)).f n,
      congrArg (fun f => (f.app (universalChains R)).f n) (splittings D).2.2⟩
    (totalRaw_lifts R n)

private theorem normalizedAugmentedDifferential {K N : ChainComplex D ℕ}
    (ε : K.X 0 ⟶ constantCoefficients R) (i : N ⟶ K) (h : K.d 1 0 ≫ ε = 0) :
    N.d 1 0 ≫ i.f 0 ≫ ε = 0 := by
  rw [← i.comm_assoc, h, comp_zero]

/-- The augmented comparison in the diagram category, before evaluating
the bisimplicial set or the coefficient module. -/
private def doubleDiagonalEquivalence : HomotopyEquiv (totalNorm.{u,r} R) (diagNorm.{u,r} R) := by
  let X := universalChains R
  let iD := (diagonalInclusion D).app X
  let iT := (totalInclusion D).app X
  let pD := (diagonalProjection D).app X
  let pT := (totalProjection D).app X
  have hd := augmentedDifferentialOfEvaluation R (vertexAugmentation R)
    (BisimplicialRectangleChainsSpec.diagonalAugmentation L) (evaluateRawDiagonal R)
    (diagonalAugmentation_evaluation R)
  have ht := augmentedDifferentialOfEvaluation R (totalAugmentation R)
    (BisimplicialRectangleChainsSpec.totalAugmentation L) (evaluateRawTotal R)
    (totalAugmentation_evaluation R)
  have hD := localContractionOfEvaluation R (vertexAugmentation R)
    (BisimplicialRectangleChainsSpec.diagonalAugmentation L) (evaluateRawDiagonal R)
    (diagonalAugmentation_evaluation R) (BisimplicialRectangleChains.diagonalContraction L)
  have hT := localContractionOfEvaluation R (totalAugmentation R)
    (BisimplicialRectangleChainsSpec.totalAugmentation L) (evaluateRawTotal R)
    (totalAugmentation_evaluation R) (BisimplicialRectangleChains.totalContraction L)
  have ziD : pD.f 0 ≫ iD.f 0 = 𝟙 _ := (degreeZero D X).2.2.1
  have ziT : pT.f 0 ≫ iT.f 0 = 𝟙 _ := (degreeZero D X).2.2.2.2
  have sD : iD ≫ pD = 𝟙 _ := congrArg (fun f => f.app X) (splittings D).1
  have sT : iT ≫ pT = 𝟙 _ := congrArg (fun f => f.app X) (splittings D).2.2
  have lD := localContractionOfRetract R _ hD iD pD sD ziD
  have lT := localContractionOfRetract R _ hT iT pT sT ziT
  exact (Topology.SimplicialAcyclicModels.rectangleComparison _ _
    (normalizedAugmentedDifferential R _ iT ht) (normalizedAugmentedDifferential R _ iD hd)
    (totalNorm_lifts R) (diagNorm_lifts R)
    (Topology.SimplicialAcyclicModels.rectangleResolution_of_localHomotopyEquiv _ lT)
    (Topology.SimplicialAcyclicModels.rectangleResolution_of_localHomotopyEquiv _ lD)).choose

private abbrev coefficientComplexes :
    ChainComplex D ℕ ⥤ ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤
      ChainComplex (ModuleCat.{u} R) ℕ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    (Functor.whiskeringRight _ _ _).obj HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙
    flipFunctor _ _ _

private abbrev evaluateCoefficients (A : ModuleCat.{u} R) : V ⥤ ModuleCat.{u} R :=
  (evaluation _ _).obj A

private abbrev evaluateBoth (A : ModuleCat.{u} R) (X : BisimplicialSet.{u}) :
    D ⥤ ModuleCat.{u} R :=
  evaluateDiagram R X ⋙ evaluateCoefficients R A

/-- Evaluating the universal chains gives the normalized diagonal of the
module-valued bisimplicial object. -/
private def normalizedDiagonalEvaluationIso :
    (coefficientComplexes R).obj (diagNorm R) ≅
      linearizedBisimplicial R ⋙
        (Functor.whiskeringRight _ _ _).obj (normalizedDiagonal (ModuleCat.{u} R)) := by
  refine NatIso.ofComponents (fun A => NatIso.ofComponents
    (fun X => (normalizedDiagonalComparison (evaluateBoth R A X)).app (universalChains R)) ?_) ?_
  · intro X Y f
    exact normalizedDiagonalComparison_naturality (evaluateBoth R A X)
      (Functor.whiskerRight ((evaluation _ _).map f) (evaluateCoefficients R A)) (universalChains R)
  · intro A B f
    apply NatTrans.ext
    funext X
    exact normalizedDiagonalComparison_naturality (evaluateBoth R A X)
      (Functor.whiskerLeft (evaluateDiagram R X) ((evaluation _ _).map f)) (universalChains R)

/-- Evaluating the universal total gives the successive normalizations
and the signed total in the category of coefficient modules. -/
private def normalizedTotalEvaluationIso :
    (coefficientComplexes R).obj (totalNorm R) ≅ totalNormalized R := by
  refine NatIso.ofComponents (fun A => NatIso.ofComponents
    (fun X => (normalizedTotalComparison (evaluateBoth R A X)).app (universalChains R)) ?_) ?_
  · intro X Y f
    exact normalizedTotalComparison_naturality (evaluateBoth R A X)
      (Functor.whiskerRight ((evaluation _ _).map f) (evaluateCoefficients R A)) (universalChains R)
  · intro A B f
    apply NatTrans.ext
    funext X
    exact normalizedTotalComparison_naturality (evaluateBoth R A X)
      (Functor.whiskerLeft (evaluateDiagram R X) ((evaluation _ _).map f)) (universalChains R)

/-- Currying followed by uncurrying recovers the actual diagonal maps of
the original bisimplicial set. -/
private def normalizedDiagonalCurryingIso :
    linearizedBisimplicial R ⋙
        (Functor.whiskeringRight _ _ _).obj (normalizedDiagonal (ModuleCat.{u} R)) ≅
      normalizedChains R ⋙ (Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal.{u} := by
  let Q := (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj (Functor.diag SimplexCategoryᵒᵖ) ⋙
    AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} R)
  let η : Functor.curry ⋙ Functor.uncurry ≅
      𝟭 (SimplicialAcyclicModelsSpec.Bidegree ⥤ ModuleCat.{u} R) := Functor.currying.counitIso
  exact (Functor.postcompose₂.obj Q).mapIso
    (Functor.isoWhiskerLeft (linearizedSets R) ((Functor.whiskeringRight _ _ _).mapIso η))

private def doubleDiagonalHomologyIso (n : ℕ) :
    totalHomology R n ≅ simplicialHomology R n ⋙
      (Functor.whiskeringLeft _ _ _).obj bisimplicialDiagonal.{u} := by
  let H : (ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ) ⥤
      (ModuleCat.{u} R ⥤ BisimplicialSet.{u} ⥤ ModuleCat.{u} R) :=
    (Functor.postcompose₂.obj (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) down n))
  let e := doubleDiagonalEquivalence R
  let f := H.map ((coefficientComplexes R).map e.hom)
  have : IsIso f := by
    apply (NatTrans.isIso_iff_isIso_app f).mpr
    intro A
    apply (NatTrans.isIso_iff_isIso_app (f.app A)).mpr
    intro X
    exact ((evaluateBoth R A X).mapHomotopyEquiv e |>.toHomologyIso n).isIso_hom
  exact H.mapIso (normalizedTotalEvaluationIso R).symm ≪≫ asIso f ≪≫
    H.mapIso (normalizedDiagonalEvaluationIso R ≪≫ normalizedDiagonalCurryingIso R)

end DiagonalAssembly

/-- The signed normalized total computes the homology of the diagonal,
naturally in bisimplicial maps and in the coefficient module. -/
theorem diagonalComparison {R : Type r} [CommRing R] :
    SimplicialHomologySpec.diagonalComparison.{u,r} R :=
  fun n => ⟨DiagonalAssembly.doubleDiagonalHomologyIso R n⟩

/-- The normalized double complex computes singular homology of the
iterated realization. -/
theorem totalRealizationComparison {R : Type r} [CommRing R] :
    SimplicialHomologySpec.totalRealizationComparison.{u,r} R :=
  totalRealizationComparison_of_comparisons R realizationComparison diagonalComparison

end KTheoryFoundations.SimplicialHomology
