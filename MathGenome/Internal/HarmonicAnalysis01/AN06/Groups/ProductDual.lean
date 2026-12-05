import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ProductDual

/-! The compact-open dual of a finite product and its bidual evaluation map. -/

namespace AN06.Groups

universe u v

variable {ι : Type u} [Fintype ι]
  (G : ι → Type v) [∀ i, CommMonoid (G i)] [∀ i, TopologicalSpace (G i)]

private def coordinateProjection (i : ι) : (∀ j, G j) →ₜ* G i where
  __ := Pi.evalMonoidHom G i
  continuous_toFun := continuous_apply i

private noncomputable def productCharacter (χ : ∀ i, CharacterGroup (G i)) :
    CharacterGroup (∀ i, G i) :=
  ∏ i, PontryaginDual.map (coordinateProjection G i) (χ i)

private theorem productCharacter_apply (χ : ∀ i, CharacterGroup (G i)) (x : ∀ i, G i) :
    productCharacter G χ x = ∏ i, χ i (x i) :=
  map_prod (bidualEval x) _ _

variable [DecidableEq ι]

private def coordinateInclusion (i : ι) : G i →ₜ* (∀ j, G j) where
  toFun := Pi.mulSingle i
  map_one' := Pi.mulSingle_one i
  map_mul' := Pi.mulSingle_mul i
  continuous_toFun := continuous_mulSingle i

/-- Restriction to the coordinate inclusions identifies the compact-open dual of a finite
product with the product of the compact-open duals. Its inverse multiplies the pulled-back
coordinate characters. -/
noncomputable def productDual :
    CharacterGroup (∀ i, G i) ≃ₜ* (∀ i, CharacterGroup (G i)) where
  toFun χ i := PontryaginDual.map (coordinateInclusion G i) χ
  invFun := productCharacter G
  left_inv χ := PontryaginDual.ext fun x => by
    rw [productCharacter_apply]
    change (∏ i, χ (Pi.mulSingle i (x i))) = χ x
    rw [← map_prod, Finset.univ_prod_mulSingle]
  right_inv χ := funext fun i => PontryaginDual.ext fun x => by
    change productCharacter G χ (Pi.mulSingle i x) = χ i x
    rw [productCharacter_apply, Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hji
      rw [Pi.mulSingle_eq_of_ne hji, map_one]
    · exact fun h => (h (Finset.mem_univ i)).elim
  map_mul' χ ψ := funext fun i => map_mul (PontryaginDual.map (coordinateInclusion G i)) χ ψ
  continuous_toFun := continuous_pi fun i => map_continuous
    (PontryaginDual.map (coordinateInclusion G i))
  continuous_invFun := continuous_finsetProd _ fun i _ =>
    (map_continuous (PontryaginDual.map (coordinateProjection G i))).comp (continuous_apply i)

@[simp]
theorem productDual_apply (χ : CharacterGroup (∀ i, G i)) (i : ι) (x : G i) :
    productDual G χ i x = χ (Pi.mulSingle i x) :=
  rfl

@[simp]
theorem productDual_symm_apply (χ : ∀ i, CharacterGroup (G i)) (x : ∀ i, G i) :
    (productDual G).symm χ x = ∏ i, χ i (x i) :=
  productCharacter_apply G χ x

/-- A topological monoid isomorphism induces a dual isomorphism by precomposition. -/
private noncomputable def dualCongr {A B : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] (e : A ≃ₜ* B) :
    CharacterGroup A ≃ₜ* CharacterGroup B where
  toFun := PontryaginDual.map (e.symm : B →ₜ* A)
  invFun := PontryaginDual.map (e : A →ₜ* B)
  left_inv χ := PontryaginDual.ext fun x => by
    change χ (e.symm (e x)) = χ x
    rw [e.symm_apply_apply]
  right_inv χ := PontryaginDual.ext fun x => by
    change χ (e (e.symm x)) = χ x
    rw [e.apply_symm_apply]
  map_mul' := map_mul (PontryaginDual.map (e.symm : B →ₜ* A))
  continuous_toFun := map_continuous (PontryaginDual.map (e.symm : B →ₜ* A))
  continuous_invFun := map_continuous (PontryaginDual.map (e : A →ₜ* B))

/-- Transport to the dual of the product of the coordinate duals, then restrict to each
coordinate to obtain the product of the coordinate biduals. -/
noncomputable def productBidual :
    CharacterGroup (CharacterGroup (∀ i, G i)) ≃ₜ*
      (∀ i, CharacterGroup (CharacterGroup (G i))) :=
  (dualCongr (productDual G)).trans (productDual fun i => CharacterGroup (G i))

@[simp]
theorem productBidual_apply (Ψ : CharacterGroup (CharacterGroup (∀ i, G i)))
    (i : ι) (χ : CharacterGroup (G i)) :
    productBidual G Ψ i χ = Ψ ((productDual G).symm (Pi.mulSingle i χ)) :=
  rfl

@[simp]
theorem productBidual_eval (x : ∀ i, G i) :
    productBidual G (bidualEval x) = fun i => bidualEval (x i) := by
  funext i
  apply PontryaginDual.ext
  intro χ
  rw [productBidual_apply, bidualEval_apply, bidualEval_apply, productDual_symm_apply,
    Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, PontryaginDual.one_apply]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem productDual_identifications : Specs.AN06.Groups.productDualProp := by
  intro ι _ _ G _ _
  exact ⟨productDual G, productDual_apply G, productDual_symm_apply G,
    productBidual G, productBidual_apply G, productBidual_eval G⟩

theorem productBiduality : Specs.AN06.Groups.productBidualityProp := by
  intro ι _ _ G _ _ e he
  let ePi : (∀ i, G i) ≃ₜ* (∀ i, CharacterGroup (CharacterGroup (G i))) :=
    ContinuousMulEquiv.mk' (Homeomorph.piCongrRight fun i => (e i).toHomeomorph)
      (fun x y => funext fun i => map_mul (e i) (x i) (y i))
  refine ⟨ePi.trans (productBidual G).symm, fun x => ?_⟩
  apply (productBidual G).injective
  change productBidual G ((productBidual G).symm (ePi x)) = productBidual G (bidualEval x)
  rw [ContinuousMulEquiv.apply_symm_apply, productBidual_eval]
  exact funext fun i => he i (x i)

end AN06.Groups
