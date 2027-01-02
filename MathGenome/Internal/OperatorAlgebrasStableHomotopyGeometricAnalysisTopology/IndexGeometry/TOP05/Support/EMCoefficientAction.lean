import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMCoefficientAction

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.ChainLES
open P202Specs.UniversalCoefficientsHomology (tensorFunctor)
open scoped TensorProduct
namespace IndexGeometry.TOP05.EMCoefficientAction
open OrdinarySpec LinearizeSpec Linearize
universe u
variable {A : Type u} [AddCommGroup A]

def action (b : A ≃+ A) : cov.{u,u} A ≅ cov.{u,u} A :=
  NatIso.mapHomologicalComplex
    (NatIso.ofComponents (F := tensorFunctor.{0,u,u} ℤ A) (G := tensorFunctor ℤ A)
      (fun X => ((b.toIntLinearEquiv).lTensor X).toModuleIso)
      (by
        intro X Y f
        apply ModuleCat.hom_ext
        let g := b.toIntLinearEquiv.toLinearMap
        exact (LinearMap.lTensor_comp_rTensor X f.hom g).trans
          (LinearMap.rTensor_comp_lTensor X f.hom g).symm)) _

private theorem atZero (K : Ch.{u}) (h₀ : K.d 0 (-1) = 0) (h₁ : K.d 1 0 = 0)
    (f : K ⟶ K) :
    let e := (K.iCyclesIso 0 (-1) (by simp) h₀).symm ≪≫ K.isoHomologyπ 1 0 (by simp) h₁
    e.hom ≫ homologyMap f 0 = f.f 0 ≫ e.hom := by
  let i := K.iCyclesIso 0 (-1) (by simp) h₀
  change (i.inv ≫ K.homologyπ 0) ≫ homologyMap f 0 = f.f 0 ≫ i.inv ≫ K.homologyπ 0
  have h : cyclesMap f 0 ≫ i.hom = i.hom ≫ f.f 0 := cyclesMap_i f 0
  rw [Category.assoc, homologyπ_naturality, ← cancel_epi i.hom,
    i.hom_inv_id_assoc, ← Category.assoc i.hom, ← h, Category.assoc, i.hom_inv_id_assoc]

private theorem base_action (b : A ≃+ A) (v : A) :
    homologyMap ((action b).hom.app (red (S 0))) 0 (baseCoeff A v) = baseCoeff A (b v) := by
  let K := (cov A).obj (red (S.{u} 0))
  have h₁ : K.d 1 0 = 0 := by
    change (tensorFunctor ℤ A).map ((red (S.{u} 0)).d 1 0) = 0
    rw [bottom_relative, Functor.map_zero]
  have h₀ : K.d 0 (-1) = 0 := by
    change (tensorFunctor ℤ A).map ((red (S.{u} 0)).d 0 (-1)) = 0
    have hz := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ basePair.{u} (-1)
      (by decide)).1
    rw [hz.eq_of_tgt ((red (S.{u} 0)).d 0 (-1)) 0, Functor.map_zero]
  exact ConcreteCategory.congr_hom (atZero K h₀ h₁ ((action b).hom.app (red (S 0))))
    ((zeroChains.{u}.symm 1) ⊗ₜ[ℤ] v)

private theorem natural (c : cov.{u,u} A ≅ cov.{u,u} A)
    {K L : Ch.{u}} (f : K ⟶ L) (i : ℤ) :
    homologyMap ((cov A).map f) i ≫ homologyMap (c.hom.app L) i =
    homologyMap (c.hom.app K) i ≫ homologyMap ((cov A).map f) i := by
  rw [← homologyMap_comp, ← homologyMap_comp, c.hom.naturality]

private theorem step (c : cov.{u,u} A ≅ cov.{u,u} A)
    {n : ℕ} (d : SuspensionData A n) (v : H A n) :
    homologyMap (c.hom.app (red (S (n+1)))) (n.succ : ℤ) (suspendCoeff d v) =
      suspendCoeff d (homologyMap (c.hom.app (red (S n))) (n : ℤ) v) := by
  let z := (deltaIso d).inv v
  have hz : connecting d.k (n.succ : ℤ) n (by simp) z = v :=
    ConcreteCategory.congr_hom (deltaIso d).inv_hom_id v
  have h := shortExact_of_degreewise_shortExact _ d.k
  have eq : connecting d.k (n.succ : ℤ) n (by simp) ≫ homologyMap (c.hom.app (red (S n))) (n : ℤ) =
      homologyMap (c.hom.app (Cn n).X₃) (n.succ : ℤ) ≫ connecting d.k (n.succ : ℤ) n (by simp) :=
    HomologySequence.δ_naturality ((Cn n).mapNatTrans c.hom) h h _ _ (by simp)
  have he := ConcreteCategory.congr_hom eq z
  change homologyMap (c.hom.app (red (S n))) (n : ℤ) (connecting d.k (n.succ : ℤ) n (by simp) z) =
    connecting d.k (n.succ : ℤ) n (by simp) (homologyMap (c.hom.app (Cn n).X₃) (n.succ : ℤ) z) at he
  rw [← hz, he, suspendCoeff_delta, suspendCoeff_delta]
  exact ConcreteCategory.congr_hom (natural c (d.q ≫ OrdinarySpec.push (sphereStep n)) _) z

private theorem identify_action (b : A ≃+ A) (d : ∀ n, SuspensionData A n)
    (n : ℕ) (v : A) :
    homologyMap ((action b).hom.app (red (S n))) (n : ℤ)
      (identifyH d (baseCoeff A) n v) = identifyH d (baseCoeff A) n (b v) := by
  induction n with
  | zero => exact base_action b v
  | succ n ih =>
    exact (step (action b) (d n) _).trans (congrArg (suspendCoeff (d n)) ih)

theorem realize : EMCoefficientActionSpec.realize.{u} := by
  intro A inst n g
  let d := fun i => Classical.choice (suspension_data A i)
  let e := identifyH d (baseCoeff A) n
  let b := (e.trans g).trans e.symm
  refine ⟨b, action b, fun K i x v => rfl, ?_⟩
  intro z
  obtain ⟨v, rfl⟩ := e.surjective z
  exact (identify_action b d n v).trans (e.apply_symm_apply (g (e v)))

end IndexGeometry.TOP05.EMCoefficientAction
