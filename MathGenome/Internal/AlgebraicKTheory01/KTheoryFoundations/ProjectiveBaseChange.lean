import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveSummands
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveBaseChange
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Finiteness.Projective

/-! Extension of scalars of finite projective right modules and on their Grothendieck groups. -/

noncomputable section

universe u v w z x

namespace KTheoryFoundations.BaseChange

open CategoryTheory CategoryTheory.Limits MulOpposite
open P103.BalancedTensor
open Specs.BaseChange (obj tmul scalarAction scalarActionsCommute)
export Specs.BaseChange (obj tmul)

variable {R : Type u} {S : Type w} {T : Type z} [Ring R] [Ring S] [Ring T]

/-- Extension of scalars on right modules, given by the balanced tensor product. -/
abbrev functor (f : R →+* S) : RightModuleCat.{u,v} R ⥤ RightModuleCat.{w,max v w} S :=
  Specs.BaseChange.functor f

@[simp]
theorem map_tmul (f : R →+* S) {P Q : RightModuleCat.{u,v} R}
    (a : P ⟶ Q) (p : P) (s : S) :
    (functor f).map a (tmul f p s) = tmul f (a p) s :=
  Specs.BaseChange.map_tmul f a p s

@[simp]
theorem zero_tmul (f : R →+* S) {P : RightModuleCat.{u,v} R} (s : S) :
    tmul f (0 : P) s = 0 := by
  let := scalarAction f
  exact P103.BalancedTensor.zero_tmul s

@[simp]
theorem tmul_zero (f : R →+* S) {P : RightModuleCat.{u,v} R} (p : P) :
    tmul f p (0 : S) = 0 := by
  let := scalarAction f
  exact P103.BalancedTensor.tmul_zero p

theorem add_tmul (f : R →+* S) {P : RightModuleCat.{u,v} R} (p q : P) (s : S) :
    tmul f (p + q) s = tmul f p s + tmul f q s := by
  let := scalarAction f
  exact P103.BalancedTensor.add_tmul p q s

theorem tmul_add (f : R →+* S) {P : RightModuleCat.{u,v} R} (p : P) (s t : S) :
    tmul f p (s + t) = tmul f p s + tmul f p t := by
  let := scalarAction f
  exact P103.BalancedTensor.tmul_add p s t

theorem tmul_mul (f : R →+* S) {P : RightModuleCat.{u,v} R} (p : P) (s t : S) :
    tmul f p (s * t) = op t • tmul f p s := rfl

theorem balance (f : R →+* S) {P : RightModuleCat.{u,v} R} (r : R) (p : P) (s : S) :
    tmul f (op r • p) s = tmul f p (f r * s) := by
  let := scalarAction f
  exact P103.BalancedTensor.balance r p s

instance functor_additive (f : R →+* S) : (functor.{u,v,w} f).Additive where
  map_add {P Q} a b := by
    apply Specs.BaseChange.hom_ext f
    intro p s
    change ((functor f).map (a + b)) (tmul f p s) =
      ((functor f).map a + (functor f).map b) (tmul f p s)
    rw [map_tmul]
    change tmul f (a p + b p) s = (functor f).map a (tmul f p s) +
      (functor f).map b (tmul f p s)
    rw [map_tmul, map_tmul, add_tmul]
    rfl

/-- A linear map out of an extension of scalars is determined on tensors with second factor one. -/
theorem linear_ext (f : R →+* S) {P : RightModuleCat.{u,v} R}
    {N : RightModuleCat.{w,x} S} {a b : obj f P →ₗ[Sᵐᵒᵖ] N}
    (h : ∀ p, a (tmul f p 1) = b (tmul f p 1)) : a = b := by
  let := scalarAction f
  apply LinearMap.toAddMonoidHom_injective
  apply P103.BalancedTensor.hom_ext
  intro p s
  change a (tmul f p s) = b (tmul f p s)
  rw [← one_mul s, tmul_mul, map_smul, map_smul, h]

/-- The canonical semilinear map into extension of scalars. -/
def unit (f : R →+* S) (P : RightModuleCat.{u,v} R) : P →ₛₗ[f.op] obj f P where
  toFun p := tmul f p 1
  map_add' p q := add_tmul f p q 1
  map_smul' r p := by
    change tmul f (op (unop r) • p) 1 = op (f (unop r)) • tmul f p 1
    rw [balance, mul_one, ← tmul_mul, one_mul]

@[simp]
theorem unit_apply (f : R →+* S) (P : RightModuleCat.{u,v} R) (p : P) :
    unit f P p = tmul f p 1 := rfl

@[simp]
theorem map_unit (f : R →+* S) {P Q : RightModuleCat.{u,v} R}
    (a : P ⟶ Q) (p : P) : (functor f).map a (unit f P p) = unit f Q (a p) :=
  map_tmul f a p 1

/-- Extend a semilinear map along the balanced tensor product. -/
def desc (f : R →+* S) {P : RightModuleCat.{u,v} R} {N : RightModuleCat.{w,x} S}
    (a : P →ₛₗ[f.op] N) : obj f P →ₗ[Sᵐᵒᵖ] N := by
  letI := scalarAction f
  letI := scalarActionsCommute f
  letI := rightModule (R := R) (A := P) (B := S) (S := Sᵐᵒᵖ)
  let pairing : Pairing R (A := P) (B := S) N :=
    Pairing.ofFun (fun p s => op s • a p)
      (fun p q s => by rw [map_add, smul_add])
      (fun p s t => add_smul (op s) (op t) (a p))
      (fun r p s => by
        rw [map_smulₛₗ, smul_smul]
        rfl)
  refine { lift pairing with map_smul' := ?_ }
  intro s x
  change lift pairing (rightScale s x) = s • lift pairing x
  apply lift_rightScale
  intro t p b
  change op (b * unop t) • a p = t • (op b • a p)
  exact (smul_smul t (op b) (a p)).symm

@[simp]
theorem desc_tmul (f : R →+* S) {P : RightModuleCat.{u,v} R} {N : RightModuleCat.{w,x} S}
    (a : P →ₛₗ[f.op] N) (p : P) (s : S) : desc f a (tmul f p s) = op s • a p := rfl

@[simp]
theorem desc_unit (f : R →+* S) {P : RightModuleCat.{u,v} R} {N : RightModuleCat.{w,x} S}
    (a : P →ₛₗ[f.op] N) (p : P) : desc f a (unit f P p) = a p := by
  rw [unit_apply, desc_tmul, op_one, one_smul]


/-- Base change on linear maps, also between modules in different universes. -/
def mapLinear (f : R →+* S) {P : RightModuleCat.{u,v} R} {Q : RightModuleCat.{u,x} R}
    (a : P →ₗ[Rᵐᵒᵖ] Q) : obj f P →ₗ[Sᵐᵒᵖ] obj f Q :=
  letI := scalarAction f
  letI := scalarActionsCommute f
  mapRightLinear a (LinearMap.id (R := R)) (fun _ _ => rfl)

@[simp]
theorem mapLinear_tmul (f : R →+* S) {P : RightModuleCat.{u,v} R}
    {Q : RightModuleCat.{u,x} R} (a : P →ₗ[Rᵐᵒᵖ] Q) (p : P) (s : S) :
    mapLinear f a (tmul f p s) = tmul f (a p) s := rfl

@[simp]
theorem mapLinear_unit (f : R →+* S) {P : RightModuleCat.{u,v} R}
    {Q : RightModuleCat.{u,x} R} (a : P →ₗ[Rᵐᵒᵖ] Q) (p : P) :
    mapLinear f a (unit f P p) = unit f Q (a p) :=
  mapLinear_tmul f a p 1

theorem mapLinear_split (f : R →+* S) {P : RightModuleCat.{u,v} R}
    {Q : RightModuleCat.{u,x} R} (j : P →ₗ[Rᵐᵒᵖ] Q) (q : Q →ₗ[Rᵐᵒᵖ] P)
    (h : q.comp j = .id) : (mapLinear f q).comp (mapLinear f j) = .id := by
  apply linear_ext f
  intro p
  change tmul f (q (j p)) 1 = tmul f p 1
  exact congrArg (fun p => tmul f p 1) (DFunLike.congr_fun h p)

/-- Tensoring carries a linear equivalence to a linear equivalence. -/
def mapLinearEquiv (f : R →+* S) {P : RightModuleCat.{u,v} R}
    {Q : RightModuleCat.{u,x} R} (e : P ≃ₗ[Rᵐᵒᵖ] Q) : obj f P ≃ₗ[Sᵐᵒᵖ] obj f Q :=
  LinearEquiv.ofLinearMap (mapLinear f e.toLinearMap) (mapLinear f e.symm.toLinearMap)
    (mapLinear_split f _ _ (LinearMap.ext e.apply_symm_apply))
    (mapLinear_split f _ _ (LinearMap.ext e.symm_apply_apply))

open P103.Ch03.MoritaEquivalence (rightVectorBasis)

private abbrev columns (R : Type u) [Ring R] (n : ℕ) : RightModuleCat.{u,u} R :=
  (FiniteProjective.freeColumns R n).obj

private theorem rightVectorBasis_apply (R : Type u) [Ring R] (n : ℕ) (i : Fin n) :
    rightVectorBasis R n i = Pi.single i 1 := by
  rw [rightVectorBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  ext j
  change unop ((Pi.single i 1 : Fin n → Rᵐᵒᵖ) j) = (Pi.single i 1 : Fin n → R) j
  by_cases h : j = i <;> simp [h]

private def columnMap (f : R →+* S) (n : ℕ) :
    columns R n →ₛₗ[f.op] columns S n where
  toFun p i := f (p i)
  map_add' p q := funext fun i => map_add f (p i) (q i)
  map_smul' r p := funext fun i => map_mul f (p i) (unop r)

private theorem columnMap_basis (f : R →+* S) (n : ℕ) (i : Fin n) :
    columnMap f n (rightVectorBasis R n i) = rightVectorBasis S n i := by
  rw [rightVectorBasis_apply, rightVectorBasis_apply]
  ext j
  change f ((Pi.single i 1 : Fin n → R) j) = (Pi.single i 1 : Fin n → S) j
  by_cases h : j = i <;> simp [h]

/-- Extending a free column module applies the ring homomorphism to the coefficients
and retains the standard basis. -/
def columnsEquiv (f : R →+* S) (n : ℕ) :
    obj f (FiniteProjective.freeColumns R n).obj ≃ₗ[Sᵐᵒᵖ] (FiniteProjective.freeColumns S n).obj := by
  let forward := desc f (columnMap f n)
  let backward := (rightVectorBasis S n).constr ℕ (fun i => unit f (columns R n) (rightVectorBasis R n i))
  have hback (i : Fin n) :
      backward (rightVectorBasis S n i) = unit f (columns R n) (rightVectorBasis R n i) :=
    (rightVectorBasis S n).constr_basis ℕ _ i
  refine LinearEquiv.ofLinearMap forward backward ?_ ?_
  · apply (rightVectorBasis S n).ext
    intro i
    change forward (backward (rightVectorBasis S n i)) = rightVectorBasis S n i
    rw [hback, desc_unit, columnMap_basis]
  · apply linear_ext f
    intro p
    change backward (forward (unit f (columns R n) p)) = unit f (columns R n) p
    rw [desc_unit]
    have h : backward.comp (columnMap f n) = unit f (columns R n) := by
      apply (rightVectorBasis R n).ext
      intro i
      change backward (columnMap f n (rightVectorBasis R n i)) =
        unit f (columns R n) (rightVectorBasis R n i)
      rw [columnMap_basis, hback]
    exact DFunLike.congr_fun h p

@[simp]
theorem columnsEquiv_tmul (f : R →+* S) (n : ℕ)
    (p : (FiniteProjective.freeColumns R n).obj) (s : S) (i : Fin n) :
    columnsEquiv f n (tmul f p s) i = f (p i) * s :=
  rfl

/-- Tensoring a split inclusion into a finite free module gives a split inclusion
into a finite free module over the target ring. -/
theorem preservesFiniteProjective (f : R →+* S) (P : FiniteProjective.{u,v} R) :
    IsFiniteProjective S (obj f P.obj) := by
  let := P.property.1
  obtain ⟨n, Q, ⟨e⟩⟩ :=
    (projective_iff_exists_finiteProjective_summand R P.obj).1 P.property.2
  let j : P.obj →ₗ[Rᵐᵒᵖ] columns R n :=
    e.toLinearMap.comp (LinearMap.inl Rᵐᵒᵖ P.obj Q.obj)
  let q : columns R n →ₗ[Rᵐᵒᵖ] P.obj :=
    (LinearMap.fst Rᵐᵒᵖ P.obj Q.obj).comp e.symm.toLinearMap
  have hsplit : q.comp j = .id := LinearMap.ext fun p => by simp [q, j]
  let E := columnsEquiv f n
  let j' := E.toLinearMap.comp (mapLinear f j)
  let q' := (mapLinear f q).comp E.symm.toLinearMap
  have hsplit' : q'.comp j' = .id := by
    ext p
    change mapLinear f q (E.symm (E (mapLinear f j p))) = p
    rw [E.symm_apply_apply]
    exact DFunLike.congr_fun (mapLinear_split f j q hsplit) p
  let := (FiniteProjective.freeColumns S n).property.1
  let := (FiniteProjective.freeColumns S n).property.2
  exact ⟨Module.Finite.of_surjective q' (Function.LeftInverse.surjective
    (fun p => DFunLike.congr_fun hsplit' p)), Module.Projective.of_split j' q' hsplit'⟩

/-- The additive tensor functor restricted to finite projective modules. -/
def projectiveFunctor (f : R →+* S) : FiniteProjective.{u,v} R ⥤ FiniteProjective.{w,max v w} S :=
  (IsFiniteProjective S).lift (FiniteProjective.inclusion R ⋙ functor f) (preservesFiniteProjective f)

instance projectiveFunctor_additive (f : R →+* S) : (projectiveFunctor.{u,v,w} f).Additive where
  map_add {P Q} a b := by
    apply (FiniteProjective.inclusion S).map_injective
    exact (functor f).map_add (f := a.hom) (g := b.hom)

theorem projectiveRestriction : Specs.BaseChange.ProjectiveRestriction := by
  intro R S _ _ f
  exact ⟨projectiveFunctor f, inferInstance, rfl⟩

/-- An additive functor preserves the binary biproduct of two finite projectives. -/
def directSumIso (f : R →+* S) (P Q : FiniteProjective.{u,v} R) :
    (projectiveFunctor f).obj (FiniteProjective.directSum P Q) ≅
      FiniteProjective.directSum ((projectiveFunctor f).obj P) ((projectiveFunctor f).obj Q) := by
  let F := projectiveFunctor f
  let b := FiniteProjective.directSumBicone P Q
  have h : (F.mapBinaryBicone b).IsBilimit := isBinaryBilimitOfTotal _ (by
    change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, IsBilimit.binary_total (FiniteProjective.directSumBilimit P Q),
      F.map_id])
  exact h.isLimit.conePointUniqueUpToIso
    (FiniteProjective.directSumBilimit (F.obj P) (F.obj Q)).isLimit

/-- Base change takes the zero module to a zero module. -/
def zeroIso (f : R →+* S) :
    (projectiveFunctor.{u,v,w} f).obj (FiniteProjective.zero R) ≅
      FiniteProjective.zero S :=
  IsZero.iso ((IsZero.iff_id_eq_zero _).2 (by
    let F := projectiveFunctor.{u,v,w} f
    change 𝟙 (F.obj (FiniteProjective.zero R)) = 0
    rw [← F.map_id, (IsZero.iff_id_eq_zero _).1 (FiniteProjective.zero_isZero R), F.map_zero]))
    (FiniteProjective.zero_isZero S)

/-- Along the identity, the tensor unit isomorphism is given by the original right action. -/
def identityEquiv (P : RightModuleCat.{u,v} R) :
    obj (RingHom.id R) P ≃ₗ[Rᵐᵒᵖ] P := by
  let a : P →ₛₗ[(RingHom.id R).op] P := LinearMap.id
  let b : P →ₗ[Rᵐᵒᵖ] obj (RingHom.id R) P := unit (RingHom.id R) P
  refine LinearEquiv.ofLinearMap (desc (RingHom.id R) a) b ?_ ?_
  · ext p
    exact desc_unit (RingHom.id R) a p
  · apply linear_ext (RingHom.id R)
    intro p
    change b (desc (RingHom.id R) a (unit (RingHom.id R) P p)) = b p
    rw [desc_unit]
    rfl

@[simp]
theorem identityEquiv_tmul (P : RightModuleCat.{u,v} R) (p : P) (r : R) :
    identityEquiv P (tmul (RingHom.id R) p r) = op r • p :=
  rfl

@[simp]
theorem identityEquiv_unit (P : RightModuleCat.{u,v} R) (p : P) :
    identityEquiv P (unit (RingHom.id R) P p) = p :=
  desc_unit (RingHom.id R) LinearMap.id p

def identityIso (R : Type u) [Ring R] :
    functor (RingHom.id R) ≅ 𝟭 (RightModuleCat.{u,max u v} R) :=
  NatIso.ofComponents (fun P => (identityEquiv P).toModuleIso) (by
    intro P Q a
    apply ModuleCat.hom_ext
    apply linear_ext (RingHom.id R)
    intro p
    change identityEquiv Q ((functor (RingHom.id R)).map a (unit (RingHom.id R) P p)) =
      a (identityEquiv P (unit (RingHom.id R) P p))
    rw [map_unit, identityEquiv_unit, identityEquiv_unit])

theorem functorIdentity : Specs.BaseChange.FunctorIdentity :=
  fun R _ => ⟨identityIso R⟩

private abbrev restrictObj (g : S →+* T) (N : RightModuleCat.{z,x} T) : RightModuleCat.{w,x} S :=
  (ModuleCat.restrictScalars g.op).obj N

private def overRestriction (g : S →+* T) {M : RightModuleCat.{w,v} S}
    {N : RightModuleCat.{z,x} T} (a : M →ₛₗ[g.op] N) : M →ₗ[Sᵐᵒᵖ] restrictObj g N :=
  { a.toAddMonoidHom with map_smul' := a.map_smul' }

private def throughRestriction (g : S →+* T) {M : RightModuleCat.{w,v} S}
    {N : RightModuleCat.{z,x} T} (a : M →ₗ[Sᵐᵒᵖ] restrictObj g N) : M →ₛₗ[g.op] N :=
  { a.toAddMonoidHom with map_smul' := a.map_smul' }

private theorem double_linear_ext (f : R →+* S) (g : S →+* T) {P : RightModuleCat.{u,v} R}
    {N : RightModuleCat.{z,x} T} {a b : obj g (obj f P) →ₗ[Tᵐᵒᵖ] N}
    (h : ∀ p, a (unit g (obj f P) (unit f P p)) = b (unit g (obj f P) (unit f P p))) :
    a = b := by
  apply linear_ext g
  intro y
  let a' := overRestriction g (a.comp (unit g (obj f P)))
  let b' := overRestriction g (b.comp (unit g (obj f P)))
  have hab : a' = b' := linear_ext f h
  exact DFunLike.congr_fun hab y

private def compositionForward (f : R →+* S) (g : S →+* T) (P : RightModuleCat.{u,v} R) :
    obj g (obj f P) →ₗ[Tᵐᵒᵖ] obj (g.comp f) P := by
  let a : P →ₛₗ[f.op] restrictObj g (obj (g.comp f) P) :=
    { (unit (g.comp f) P).toAddMonoidHom with
      map_smul' := (unit (g.comp f) P).map_smul' }
  exact desc g (throughRestriction g (desc f a))

@[simp]
private theorem compositionForward_units (f : R →+* S) (g : S →+* T)
    (P : RightModuleCat.{u,v} R) (p : P) :
    compositionForward f g P (unit g (obj f P) (unit f P p)) = unit (g.comp f) P p := by
  unfold compositionForward
  rw [desc_unit]
  change desc f _ (unit f P p) = _
  rw [desc_unit]
  rfl

private def compositionBackward (f : R →+* S) (g : S →+* T) (P : RightModuleCat.{u,v} R) :
    obj (g.comp f) P →ₗ[Tᵐᵒᵖ] obj g (obj f P) :=
  desc (g.comp f)
    { toFun := fun p => unit g (obj f P) (unit f P p)
      map_add' := fun p q => by rw [map_add, map_add]
      map_smul' := fun r p => by
        rw [map_smulₛₗ, map_smulₛₗ]
        rfl }

@[simp]
private theorem compositionBackward_unit (f : R →+* S) (g : S →+* T)
    (P : RightModuleCat.{u,v} R) (p : P) :
    compositionBackward f g P (unit (g.comp f) P p) = unit g (obj f P) (unit f P p) := by
  unfold compositionBackward
  rw [desc_unit]
  rfl

/-- Transitivity of scalar extension, sending the nested tensor generators to the generators
of extension along the composite. -/
def compositionEquiv (f : R →+* S) (g : S →+* T) (P : RightModuleCat.{u,v} R) :
    obj g (obj f P) ≃ₗ[Tᵐᵒᵖ] obj (g.comp f) P := by
  refine LinearEquiv.ofLinearMap (compositionForward f g P) (compositionBackward f g P) ?_ ?_
  · apply linear_ext (g.comp f)
    intro p
    change compositionForward f g P (compositionBackward f g P (unit (g.comp f) P p)) =
      unit (g.comp f) P p
    rw [compositionBackward_unit, compositionForward_units]
  · apply double_linear_ext f g
    intro p
    change compositionBackward f g P (compositionForward f g P (unit g (obj f P) (unit f P p))) =
      unit g (obj f P) (unit f P p)
    rw [compositionForward_units, compositionBackward_unit]

@[simp]
theorem compositionEquiv_units (f : R →+* S) (g : S →+* T) (P : RightModuleCat.{u,v} R) (p : P) :
    compositionEquiv f g P (unit g (obj f P) (unit f P p)) = unit (g.comp f) P p :=
  compositionForward_units f g P p

def compositionIso (f : R →+* S) (g : S →+* T) :
    (functor f : RightModuleCat.{u,max u v w z} R ⥤ _) ⋙ functor g ≅ functor (g.comp f) :=
  NatIso.ofComponents (fun P => (compositionEquiv f g P).toModuleIso) (by
    intro P Q a
    apply ModuleCat.hom_ext
    apply double_linear_ext f g
    intro p
    change compositionEquiv f g Q (mapLinear g (mapLinear f a.hom)
      (unit g (obj f P) (unit f P p))) =
      mapLinear (g.comp f) a.hom (compositionEquiv f g P (unit g (obj f P) (unit f P p)))
    rw [mapLinear_unit, mapLinear_unit, compositionEquiv_units, compositionEquiv_units, mapLinear_unit])

theorem functorComposition : Specs.BaseChange.FunctorComposition.{u,v,w,z} :=
  fun f g => ⟨compositionIso.{u,v,w,z} f g⟩

end KTheoryFoundations.BaseChange

namespace KTheoryFoundations.ProjectiveClass

open CategoryTheory MulOpposite

variable {R : Type u} {S : Type w} [Ring R] [Ring S]

private def representative (c : ProjectiveClass R) : FiniteProjective.{u,u} R :=
  Classical.choose (of_surjective c)

private theorem of_representative (c : ProjectiveClass R) : of (representative c) = c :=
  Classical.choose_spec (of_surjective c)

private def mapValue (f : R →+* S) (c : ProjectiveClass R) : ProjectiveClass S :=
  of ((BaseChange.projectiveFunctor f).obj (representative c))

private theorem mapValue_of (f : R →+* S) (P : FiniteProjective.{u,v} R) :
    mapValue f (of P) = of ((BaseChange.projectiveFunctor f).obj P) := by
  obtain ⟨e⟩ := (of_eq_iff _ P).1 (of_representative (of P))
  exact (of_eq_iff _ _).2 ⟨BaseChange.mapLinearEquiv f e⟩

/-- The homomorphism on the direct-sum monoids induced by extension of scalars. -/
def map (f : R →+* S) : ProjectiveClass R →+ ProjectiveClass S where
  toFun := mapValue f
  map_zero' := by
    rw [← of_zero.{u,u} R, mapValue_of]
    exact ((of_eq_iff_iso _ _).2 ⟨BaseChange.zeroIso.{u,u,w} f⟩).trans (of_zero S)
  map_add' a b := by
    obtain ⟨P, rfl⟩ := of_surjective a
    obtain ⟨Q, rfl⟩ := of_surjective b
    rw [← of_directSum, mapValue_of, mapValue_of, mapValue_of, ← of_directSum]
    exact (of_eq_iff_iso _ _).2 ⟨BaseChange.directSumIso f P Q⟩

@[simp]
theorem map_of (f : R →+* S) (P : FiniteProjective.{u,v} R) :
    map f (of P) = of ((BaseChange.projectiveFunctor f).obj P) :=
  mapValue_of f P

end KTheoryFoundations.ProjectiveClass

namespace KTheoryFoundations.KZero

open CategoryTheory MulOpposite
open BaseChange (projectiveFunctor identityEquiv compositionEquiv)

variable {R : Type u} {S : Type w} {T : Type z} [Ring R] [Ring S] [Ring T]

/-- Extension of scalars on the Grothendieck group of finite projective right modules. -/
def map (f : R →+* S) : KZero R →+ KZero S :=
  MonoidCompletion.lift (ofClass.comp (ProjectiveClass.map f))

@[simp]
theorem map_of (f : R →+* S) (P : FiniteProjective.{u,v} R) :
    map f (of P) = of ((projectiveFunctor f).obj P) := by
  change MonoidCompletion.lift (ofClass.comp (ProjectiveClass.map f)) (ofClass (ProjectiveClass.of P)) =
    of ((projectiveFunctor f).obj P)
  rw [show MonoidCompletion.lift (ofClass.comp (ProjectiveClass.map f)) (ofClass (ProjectiveClass.of P)) =
      ofClass (ProjectiveClass.map f (ProjectiveClass.of P)) from
    DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) (ProjectiveClass.of P)]
  rw [ProjectiveClass.map_of]
  rfl

private theorem map_ext {A : Type x} [AddCommGroup A] {F G : KZero R →+ A}
    (h : ∀ P : FiniteProjective.{u,u} R, F (of P) = G (of P)) : F = G := by
  ext a
  obtain ⟨c, d, rfl⟩ := MonoidCompletion.exists_mk a
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective c
  obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective d
  rw [MonoidCompletion.mk_eq_sub, map_sub, map_sub]
  exact congrArg₂ (· - ·) (h P) (h Q)

@[simp]
theorem map_id (R : Type u) [Ring R] : map (RingHom.id R) = AddMonoidHom.id _ := by
  apply map_ext
  intro P
  rw [map_of]
  exact congrArg ofClass ((ProjectiveClass.of_eq_iff _ _).2 ⟨identityEquiv P.obj⟩)

theorem map_comp (f : R →+* S) (g : S →+* T) : (map g).comp (map f) = map (g.comp f) := by
  apply map_ext
  intro P
  simp only [AddMonoidHom.comp_apply, map_of]
  exact congrArg ofClass ((ProjectiveClass.of_eq_iff _ _).2 ⟨compositionEquiv f g P.obj⟩)

theorem extension_formula (f : R →+* S) : Specs.BaseChange.KZeroMapFormula f (map f) :=
  fun P => ⟨BaseChange.preservesFiniteProjective f P, map_of f P⟩

theorem extension : Specs.BaseChange.KZeroExtension :=
  fun f => ⟨map f, extension_formula f⟩

/-- Agreement on the extended classes determines the induced homomorphism on the whole group. -/
theorem extension_unique (f : R →+* S) (F : KZero R →+ KZero S)
    (h : Specs.BaseChange.KZeroMapFormula f F) : F = map f := by
  apply map_ext
  intro P
  obtain ⟨_, e⟩ := h P
  exact e.trans (map_of f P).symm

theorem extension_identity : Specs.BaseChange.KZeroIdentity := by
  intro R _ F hF
  rw [extension_unique _ F hF, map_id]

theorem extension_composition : Specs.BaseChange.KZeroComposition := by
  intro R S T _ _ _ f g F G H hF hG hH
  rw [extension_unique _ F hF, extension_unique _ G hG, extension_unique _ H hH, map_comp]

end KTheoryFoundations.KZero
