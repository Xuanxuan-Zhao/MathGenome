import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CapCochain
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

/-! The signed regrading preserves exactness and realizes cap by a cycle. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.CohomologyPairs
open P202Specs.CupProduct (delta cocycleValue)
open P202Specs.CapProducts (cap castOrdinary)

namespace Top03.CapCochain

open Top03Specs.CapCochain (IntegralChains IntegralCochains ChainsOf CochainsOf
  capComponent homologyShortComplexIso)

universe u

abbrev regraded : Top03Specs.CapCochain.regraded_type.{u} :=
  Top03Specs.CapCochain.regraded

abbrev regrading : Top03Specs.CapCochain.regrading_type.{u} :=
  Top03Specs.CapCochain.regrading

abbrev regradedHomologyIso : Top03Specs.CapCochain.regradedHomologyIso_type.{u} :=
  Top03Specs.CapCochain.regradedHomologyIso

abbrev capCochainMap : Top03Specs.CapCochain.capCochainMap_type.{u} :=
  Top03Specs.CapCochain.capCochainMap

abbrev capHomologyMap : Top03Specs.CapCochain.capHomologyMap_type.{u} :=
  Top03Specs.CapCochain.capHomologyMap

theorem regrading_shortExact : Top03Specs.CapCochain.regrading_shortExact_type.{u} := by
  intro n S h p
  exact h (n-p)

theorem regradedHomologyIso_represents :
    Top03Specs.CapCochain.regradedHomologyIso_represents_type.{u} := by
  intro n C p a
  let e := homologyShortComplexIso n C p
  let v := ShortComplex.cyclesMap e.hom
  have hmid : e.hom.τ₂ = 𝟙 (C.X (n-p)) := by
    simp only [e, homologyShortComplexIso, Iso.trans_hom, ShortComplex.comp_τ₂]
    change 𝟙 (C.X (n-p)) ≫ 𝟙 (C.X (n-p)) ≫ 𝟙 (C.X (n-p)) = 𝟙 (C.X (n-p))
    simp
  refine ⟨v a, ?_, ?_⟩
  · have h := ShortComplex.cyclesMap_i e.hom
    rw [hmid] at h
    change v ≫ C.iCycles (n-p) =
      (regraded n C).iCycles p ≫ 𝟙 ((regraded n C).X p) at h
    rw [Category.comp_id] at h
    exact congrArg (fun f => f a) h
  · exact congrArg (fun f => f a) (ShortComplex.homologyπ_naturality e.hom)

theorem cochains_negative : Top03Specs.CapCochain.cochains_negative_type.{u} := by
  intro X p hp
  exact ((P202.CohomologyPairs.negative ℤ ℤ).1 X p hp).1

private theorem sign_mul_self (k : ℕ) : (-(-1 : ℤ)^k) * (-(-1 : ℤ)^k) = 1 := by
  rw [neg_mul_neg, ← mul_pow]
  norm_num

theorem capComponent_comm : Top03Specs.CapCochain.capComponent_comm_type.{u} := by
  intro X n z p q hpq
  change p+1=q at hpq
  subst q
  cases p with
  | negSucc k =>
    exact (cochains_negative X _ (Int.negSucc_lt_zero k)).eq_of_src _ _
  | ofNat k =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    let C := ChainsOf X
    let D := CochainsOf X
    let c := C.iCycles n z
    let b := ordinaryCochainsEquiv ℤ ℤ X k a
    change (((k : ℤ)+1).negOnePow : ℤ) •
        C.d (n-(k : ℤ)) (n-((k+1 : ℕ) : ℤ)) (cap ℤ X k n b c) =
      cap ℤ X (k+1) n
        (ordinaryCochainsEquiv ℤ ℤ X (k+1)
          (D.d (k : ℤ) ((k+1 : ℕ) : ℤ) a)) c
    rw [P202.CupProduct.ordinaryCochainsEquiv_d]
    have hb := P202.CapProducts.cap_boundary_degrees ℤ X k n
      (n-(k : ℤ)) (n-((k+1 : ℕ) : ℤ)) rfl (by omega) b c
    rw [P202.CapProducts.chain_cycle_closed C n z, map_zero, map_zero, zero_sub] at hb
    simp only [zsmul_neg, ← neg_zsmul] at hb
    have hcast (x : C.X (n-((k+1 : ℕ) : ℤ))) :
        castOrdinary ℤ (X := X) rfl x = x := rfl
    change C.d (n-(k : ℤ)) (n-((k+1 : ℕ) : ℤ)) (cap ℤ X k n b c) =
      (-(-1 : ℤ)^k) •
        castOrdinary ℤ (X := X)
          (show n-((k+1 : ℕ) : ℤ) = n-((k+1 : ℕ) : ℤ) from rfl)
          (cap ℤ X (k+1) n (delta ℤ X k b) c) at hb
    rw [hcast] at hb
    rw [hb, Int.negOnePow_succ, Units.val_neg, Int.coe_negOnePow_natCast, smul_smul,
      sign_mul_self, one_smul]

theorem capCochainMap_f : Top03Specs.CapCochain.capCochainMap_f_type.{u} := by
  intro X n z p
  unfold Top03Specs.CapCochain.capCochainMap
  rw [dite_eq_left (capComponent_comm X n z)]

theorem capCochainMap_zero_above :
    Top03Specs.CapCochain.capCochainMap_zero_above_type.{u} := by
  intro X n z p hp
  rw [capCochainMap_f]
  cases p with
  | negSucc k => rfl
  | ofNat k =>
    change ModuleCat.ofHom (LinearMap.applyₗ (R := ℤ) ((ChainsOf X).iCycles n z) ∘ₗ
      cap ℤ X k n ∘ₗ (ordinaryCochainsEquiv ℤ ℤ X k).toLinearMap) = 0
    rw [P202.CapProducts.zeroAbove ℤ X k n hp]
    simp

theorem capHomologyMap_represents : Top03Specs.CapCochain.capHomologyMap_represents_type.{u} := by
  intro X n z p a
  let f := capCochainMap X n z
  let v := cyclesMap f (p : ℤ) a
  obtain ⟨b, hb, hclass⟩ := regradedHomologyIso_represents n (ChainsOf X) (p : ℤ) v
  refine ⟨b, hb.trans ?_, ?_⟩
  · have hc := cyclesMap_i f (p : ℤ)
    change (cyclesMap f (p : ℤ) ≫ (regraded n (ChainsOf X)).iCycles (p : ℤ)) a = _
    rw [hc, ModuleCat.comp_apply, capCochainMap_f]
    rfl
  · have hc := homologyπ_naturality f (p : ℤ)
    change (homologyMap f (p : ℤ) ≫ (regradedHomologyIso n (ChainsOf X) (p : ℤ)).hom)
      ((CochainsOf X).homologyπ (p : ℤ) a) = _
    rw [ModuleCat.comp_apply]
    change (regradedHomologyIso n (ChainsOf X) (p : ℤ)).hom
      (((CochainsOf X).homologyπ (p : ℤ) ≫ homologyMap f (p : ℤ)) a) = _
    rw [hc]
    exact hclass

end Top03.CapCochain
