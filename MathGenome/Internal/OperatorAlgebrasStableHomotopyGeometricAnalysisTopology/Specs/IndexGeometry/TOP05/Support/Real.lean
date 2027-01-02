import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleK
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open JointGeometry.Spectra.Specs
open scoped ComplexConjugate
namespace IndexGeometry.TOP05.RealSpec
universe u

structure Action (X : Type u) [TopologicalSpace X] where
  act : X → X
  cont : Continuous act
  square : Function.Involutive act

structure Pointed where
  base : BasedSpace.{u}
  action : Action base
  fixed : action.act base.point = base.point

variable {X : Type u} [TopologicalSpace X] (t : Action X)

def collapse (A : Set X) (a : A) (h : ∀ x ∈ A, t.act x ∈ A) : Pointed.{u} :=
  let r := collapseRel (· ∈ A)
  let hr : ∀ x y, r x y → r (t.act x) (t.act y) :=
    fun x y e => ⟨h x e.1,h y e.2⟩
  { base := based (Quot r) (Quot.mk _ a.val)
    action := {
      act := Quot.map t.act hr
      cont := continuous_quot_map hr t.cont
      square := by
        rintro ⟨x⟩
        exact congrArg (Quot.mk r) (t.square x) }
    fixed := Quot.sound (show r _ _ from ⟨h _ a.property,a.property⟩) }

open Classical in
def pairSpace (A : Set X) (_closed : IsClosed A) (h : ∀ x ∈ A, t.act x ∈ A) : Pointed.{u} :=
  if e : A.Nonempty then collapse t A ⟨_,e.choose_spec⟩ h
  else
    { base := Spaces.plus (TopCat.of X)
      action := {
        act := Sum.map t.act id
        cont := t.cont.sumMap continuous_id
        square := by
          rintro (x|x)
          · exact congrArg Sum.inl (t.square x)
          · rfl }
      fixed := rfl }

def sphere (s : Action X) : Pointed.{u} :=
  let e : X ≃ₜ X := ⟨⟨s.act,s.act,s.square,s.square⟩,s.cont,s.cont⟩
  { base := based (OnePoint X) OnePoint.infty
    action := {
      act := OnePoint.map s.act
      cont := e.onePointCongr.continuous
      square := by
        intro x
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x => exact congrArg (fun y : X => (y : OnePoint X)) (s.square x) }
    fixed := rfl }

def fixedLine : Action ℝ := ⟨id,continuous_id,fun _ => rfl⟩
def reversedLine : Action ℝ := ⟨Neg.neg,continuous_neg,neg_neg⟩
abbrev balancedSphere := sphere (X := ℂ) ⟨conj, Complex.continuous_conj, star_star⟩

def smashSpace (B : Pointed.{u}) (C : Pointed.{0}) : Pointed.{u} :=
  collapse (X := B.base × C.base)
    ⟨Prod.map B.action.act C.action.act, B.action.cont.prodMap C.action.cont,
      fun p => Prod.ext (B.action.square p.1) (C.action.square p.2)⟩
    {p | p.1 = B.base.point ∨ p.2 = C.base.point}
    ⟨(B.base.point,C.base.point),.inl rfl⟩
    (fun _ h => h.imp (fun e => (congrArg B.action.act e).trans B.fixed)
      (fun e => (congrArg C.action.act e).trans C.fixed))

def suspended (q : ℤ) (B : Pointed.{u}) :=
  (fun Y => smashSpace Y (sphere (if q ≤ 0 then fixedLine else reversedLine)))^[q.natAbs] B

structure Model where
  carrier : Type
  [norm : NormedAddCommGroup carrier]
  [space : NormedSpace ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]

attribute [instance] Model.norm Model.space Model.finite
instance : CoeSort Model Type := ⟨Model.carrier⟩

/-- Linear frames centered at each point. Off their open sets the maps are unused. -/
/- With finite-dimensional source, continuity on each constant input tests
continuity of each matrix column, hence joint continuity in base and vector. -/
structure RealBundle where
  F : X → Model
  U : X → Set X
  isOpen : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  put : ∀ i x, F i →ₗ[ℂ] F x
  get : ∀ i x, F x →ₗ[ℂ] F i
  left : ∀ i x, x ∈ U i → Function.LeftInverse (get i x) (put i x)
  right : ∀ i x, x ∈ U i → Function.RightInverse (get i x) (put i x)
  changeChart : ∀ i j v, ContinuousOn (fun x => get j x (put i x v)) (U i ∩ U j)
  lift : ∀ x, F x →ₛₗ[starRingEnd ℂ] F (t.act x)
  square : ∀ x v, HEq (lift (t.act x) (lift x v)) v
  continuous : ∀ i j v, ContinuousOn (fun x => get j (t.act x) (lift x (put i x v)))
    (U i ∩ t.act ⁻¹' U j)

variable {t}

structure Iso (E D : RealBundle t) where
  e : ∀ x, E.F x ≃ₗ[ℂ] D.F x
  intertwine : ∀ x v, e (t.act x) (E.lift x v) = D.lift x (e x v)
  continuous : ∀ i j v, ContinuousOn (fun x => D.get j x (e x (E.put i x v))) (E.U i ∩ D.U j)
  inverse : ∀ i j v, ContinuousOn (fun x => E.get j x ((e x).symm (D.put i x v))) (D.U i ∩ E.U j)

def productModel (A B : Model) : Model := { carrier := A × B }

private theorem pairHEq (E D : RealBundle t) {x y : X} (h : x = y)
    {a : E.F x} {b : E.F y} {c : D.F x} {d : D.F y}
    (p : HEq a b) (q : HEq c d) : HEq (a,c) (b,d) := by
  subst y
  rw [eq_of_heq p, eq_of_heq q]

def directSum (E D : RealBundle t) : RealBundle t where
  F x := productModel (E.F x) (D.F x)
  U i := E.U i ∩ D.U i
  isOpen i := (E.isOpen i).inter (D.isOpen i)
  mem i := ⟨E.mem i,D.mem i⟩
  put i x := (E.put i x).prodMap (D.put i x)
  get i x := (E.get i x).prodMap (D.get i x)
  left i x h v := Prod.ext (E.left i x h.1 v.1) (D.left i x h.2 v.2)
  right i x h v := Prod.ext (E.right i x h.1 v.1) (D.right i x h.2 v.2)
  changeChart i j v :=
    ((E.changeChart i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
      ((D.changeChart i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩))
  lift x := {
    toFun := fun v => (E.lift x v.1,D.lift x v.2)
    map_add' := fun a b => Prod.ext (map_add _ a.1 b.1) (map_add _ a.2 b.2)
    map_smul' := fun c a => Prod.ext (map_smulₛₗ _ c a.1) (map_smulₛₗ _ c a.2) }
  square x v := pairHEq E D (t.square x) (E.square x v.1) (D.square x v.2)
  continuous i j v :=
    ((E.continuous i j v.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
      ((D.continuous i j v.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩))

open FreeAbelianGroup
variable (t)

inductive Relation : FreeAbelianGroup (RealBundle t) → Prop
  | iso (E D : RealBundle t) : Iso E D → Relation (of E - of D)
  | sum (E D : RealBundle t) : Relation (of (directSum E D) - (of E + of D))

def relations := AddSubgroup.closure {a | Relation t a}

/-- Grothendieck presentation by generators and the isomorphism and Whitney sum relations. -/
abbrev KR0 := FreeAbelianGroup (RealBundle t) ⧸ relations t

def ofBundle (E : RealBundle t) : KR0 t := QuotientAddGroup.mk (of E)

def rankAt (x : X) : KR0 t →+ ℤ :=
  let r := FreeAbelianGroup.lift (fun E : RealBundle t => (Module.finrank ℂ (E.F x) : ℤ))
  QuotientAddGroup.lift (relations t) r (by
    rw [relations, AddSubgroup.closure_le]
    intro a h
    change Relation t a at h
    change r a = 0
    cases h with
    | iso E D e => simp [r, (e.e x).finrank_eq]
    | sum E D =>
      have hr : Module.finrank ℂ ((directSum E D).F x) =
          Module.finrank ℂ (E.F x) + Module.finrank ℂ (D.F x) :=
        Module.finrank_prod
      simp [r,hr])

abbrev reduced (Y : Pointed.{u}) := ↥(rankAt Y.action Y.base.point).ker
abbrev graded (q : ℤ) (Y : Pointed.{u}) := reduced (suspended q Y)
abbrev relative (q : ℤ) (A : Set X) (c : IsClosed A) (h : ∀ x ∈ A, t.act x ∈ A) :=
  graded q (pairSpace t A c h)

abbrev complexModel : Model := { carrier := ℂ }

def conjugation : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' := fun c v => map_mul conj c v

def one : RealBundle t where
  F _ := complexModel
  U _ := Set.univ
  isOpen _ := isOpen_univ
  mem _ := Set.mem_univ _
  put _ _ := LinearMap.id
  get _ _ := LinearMap.id
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl
  lift _ := conjugation
  square _ v := heq_of_eq (star_star (v : ℂ))
  changeChart _ _ _ := continuousOn_const
  continuous _ _ _ := continuousOn_const

open scoped OnePoint
abbrev S := OnePoint ℂ

def domain : S → Set S := OnePoint.rec {((0 : ℂ) : S)}ᶜ (fun _ => {∞}ᶜ)

def coord : S → ℂ := OnePoint.rec 1 id

/-- The infinity frame in zero-chart coordinates is z on the overlap. -/
def weight : S → S → ℂ := OnePoint.rec coord (fun _ _ => 1)

theorem nonzero (i x : S) (h : x ∈ domain i) : weight i x ≠ 0 := by
  induction i using OnePoint.rec with
  | coe => exact one_ne_zero
  | infty =>
    induction x using OnePoint.rec with
    | infty => exact one_ne_zero
    | coe z => exact fun e => h (congrArg (fun w : ℂ => (w : S)) e)

theorem transition (i j : S) :
    ContinuousOn (fun x => (weight j x)⁻¹ * weight i x) (domain i ∩ domain j) := by
  have c : ContinuousOn coord {∞}ᶜ := by
    intro x h
    induction x using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe z =>
      apply ContinuousAt.continuousWithinAt
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
  induction i using OnePoint.rec <;> induction j using OnePoint.rec
  · exact (continuousOn_const (c := (1 : ℂ))).congr
      (fun x h => inv_mul_cancel₀ (nonzero _ x h.1))
  · exact (continuousOn_const (c := (1 : ℂ)⁻¹)).mul (c.mono Set.inter_subset_right)
  · exact ((c.mono Set.inter_subset_left).inv₀
      (fun x h => nonzero ∞ x h.2)).mul continuousOn_const
  · exact (continuousOn_const (c := (1 : ℂ)⁻¹ * 1))

theorem weight_conj (i x : S) :
    conj (weight i x) = weight i (balancedSphere.action.act x) := by
  induction i using OnePoint.rec <;> induction x using OnePoint.rec
  · exact map_one conj
  · rfl
  · exact map_one conj
  · exact map_one conj

theorem invariant (i x : S) (h : balancedSphere.action.act x ∈ domain i) :
    x ∈ domain i := by
  induction i using OnePoint.rec with
  | infty =>
    intro e
    subst x
    exact h (congrArg (fun w : ℂ => (w : S)) (map_zero conj))
  | coe =>
    intro e
    subst x
    exact h rfl

def H : RealBundle balancedSphere.action where
  F _ := complexModel
  U := domain
  isOpen i := by
    change @IsOpen S _ (domain i)
    induction i using OnePoint.rec <;> exact isClosed_singleton.isOpen_compl
  mem i := by
    induction i using OnePoint.rec <;> intro h <;> cases h
  put i x := LinearMap.mul ℂ ℂ (weight i x)
  get i x := LinearMap.mul ℂ ℂ (weight i x)⁻¹
  left i x h v := inv_mul_cancel_left₀ (nonzero i x h) v
  right i x h v := mul_inv_cancel_left₀ (nonzero i x h) v
  changeChart i j v := ((transition i j).mul (continuousOn_const (c := (v : ℂ)))).congr
    (fun _ _ => (mul_assoc _ _ _).symm)
  lift _ := conjugation
  square _ v := heq_of_eq (star_star (v : ℂ))
  continuous i j v := by
    apply (((transition i j).mono (show domain i ∩ balancedSphere.action.act ⁻¹' domain j ⊆
      domain i ∩ domain j from fun x h => ⟨h.1,invariant j x h.2⟩)).star.mul
        (continuousOn_const (c := conj (v : ℂ)))).congr
    intro x _
    change (weight j (balancedSphere.action.act x))⁻¹ * conj (weight i x * (v : ℂ)) =
      conj ((weight j x)⁻¹ * weight i x) * conj (v : ℂ)
    erw [map_mul, map_mul, map_inv₀, weight_conj j x]
    exact (mul_assoc (weight j (balancedSphere.action.act x))⁻¹ (conj (weight i x)) (conj (v : ℂ))).symm

def b : reduced balancedSphere :=
  ⟨ofBundle _ H - ofBundle _ (one _), by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    change FreeAbelianGroup.lift (fun E : RealBundle balancedSphere.action =>
      (Module.finrank ℂ (E.F balancedSphere.base.point) : ℤ)) (of H) =
      FreeAbelianGroup.lift (fun E : RealBundle balancedSphere.action =>
      (Module.finrank ℂ (E.F balancedSphere.base.point) : ℤ)) (of (one _))
    rw [lift_apply_of,lift_apply_of]
    rfl⟩
-- Public signatures
def ActionValue := @Action.{u}
def ActionType := BundleSpec.signature (@Action.{u})
def PointedValue := @Pointed.{u}
def PointedType := BundleSpec.signature (@Pointed.{u})
def collapseType := BundleSpec.signature (@collapse.{u})
def pairSpaceType := BundleSpec.signature (@pairSpace.{u})
def sphereType := BundleSpec.signature (@sphere.{u})
def smashSpaceType := BundleSpec.signature (@smashSpace.{u})
def suspendedType := BundleSpec.signature (@suspended.{u})
def RealBundleValue := @RealBundle.{u}
def RealBundleType := BundleSpec.signature (@RealBundle.{u})
def IsoValue := @Iso.{u}
def IsoType := BundleSpec.signature (@Iso.{u})
def directSumType := BundleSpec.signature (@directSum.{u})
def RelationValue := @Relation.{u}
def RelationType := BundleSpec.signature (@Relation.{u})
def relationsType := BundleSpec.signature (@relations.{u})
def KR0Type := BundleSpec.signature (@KR0.{u})
def ofBundleType := BundleSpec.signature (@ofBundle.{u})
def rankAtType := BundleSpec.signature (@rankAt.{u})
def reducedType := BundleSpec.signature (@reduced.{u})
def gradedType := BundleSpec.signature (@graded.{u})
def relativeType := BundleSpec.signature (@relative.{u})
def oneType := BundleSpec.signature (@one.{u})
def fixedLineType := BundleSpec.signature (@fixedLine)
def reversedLineType := BundleSpec.signature (@reversedLine)
def balancedSphereType := BundleSpec.signature (@balancedSphere)
def ModelValue := @Model
def ModelType := BundleSpec.signature (@Model)
def productModelType := BundleSpec.signature (@productModel)
def conjugationType := BundleSpec.signature (@conjugation)
def domainType := BundleSpec.signature (@domain)
def weightType := BundleSpec.signature (@weight)
def HType := BundleSpec.signature (@H)
def bType := BundleSpec.signature (@b)

end IndexGeometry.TOP05.RealSpec
