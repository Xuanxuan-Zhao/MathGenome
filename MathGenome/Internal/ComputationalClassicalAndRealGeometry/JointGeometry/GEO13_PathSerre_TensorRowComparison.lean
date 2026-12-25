import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Delta
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_TensorRowTransport
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_TensorScalarCycle

/-! Assemble the tensor row comparison on closed scalar representatives. -/

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence (closed closedToPage)
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open scoped TensorProduct

universe u v

namespace JointGeometry.PathSerre

open SkeletalSpecs (baseFiltration)
open TensorRowSpecs
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.FilteredPages.Specs (object)
open JointGeometry.Homology.Specs (HC)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance 2000] CommRing.toRing
set_option Elab.async false

private def ClosedRowRepresentative
    {K₀ K : CochainComplex (ModuleCat.{u} F₂) ℤ}
    {F₀ : Filtration K₀} {F : Filtration K}
    (A : F03Specs.PageData F₀) (D : F03Specs.PageData F)
    (C : PageCohomology.Data F D)
    (V : ModuleCat.{u} F₂) {I : Type u} (p : ℕ) (m : ℤ)
    (a : object A 1 p p ≃ₗ[F₂] (I → F₂)) (e : object D 1 p m ≃ₗ[F₂] (I → V))
    (c : (closed F₀ p p : ModuleCat F₂)) (b : V) (y : object D 2 p m) : Prop :=
  let s := (p : ℤ) - 1
  let n := m - 1
  -- Use the instance projections of the skeletal short complex.
  let R := @DivisionRing.toRing F₂ (@Field.toDivisionRing F₂ (ZMod.instField 2))
  let commRing := @CommRing.toRing F₂ (ZMod.commRing 2)
  let T := @PageCohomology.shortComplex (@ModuleCat.{u} F₂ commRing)
    (@ModuleCat.moduleCategory F₂ R) (@ModuleCat.abelian F₂ R)
    K F D 1 (by omega) s n
  @HasRepresentative F₂ commRing T _ _ (C.nextIso 1 (by omega) s n).inv
    (fun t => e (reindex (object D 1) (by dsimp [s]; omega) (by dsimp [n]; omega) t))
    (reindex (object D 2) (by dsimp [s]; omega) (by dsimp [n]; omega) y)
    (fun i => a (closedToPage F₀ A 1 p p c) i • b)

/-- Apply row transport to the scalar cycle of a closed cochain. Both
readings of the resulting endpoint cycle use the same witness. -/
private theorem representativeFromScalar
    {K₀ K : CochainComplex (ModuleCat.{u} F₂) ℤ}
    {F₀ : Filtration K₀} {F : Filtration K}
    (A : F03Specs.PageData F₀) (D : F03Specs.PageData F)
    (C₀ : PageCohomology.Data F₀ A) (C : PageCohomology.Data F D)
    (V : ModuleCat.{u} F₂) {I : Type u} (p : ℕ) (m : ℤ)
    (a : object A 1 p p ≃ₗ[F₂] (I → F₂)) (e : object D 1 p m ≃ₗ[F₂] (I → V))
    (P : (object A 2 p p ⊗[F₂] V) ≃ₗ[F₂] object D 2 p m)
    (c : (closed F₀ p p : ModuleCat F₂)) (b : V)
    (hc : TensorScalarSpecs.HasScalarCycle A C₀ p c)
    (transport :
      ∀ z₀ : (PageCohomology.shortComplex F₀ A 1 (by omega) ((p : ℤ) - 1) ((p : ℤ) - 1)).cycles,
        PageCycleTransported A D C₀ C V p m ((p : ℤ) - 1) (m - 1)
          (by omega) (by omega) a e P z₀ b)
    (y : object D 2 p m) (hy : P (closedToPage F₀ A 2 p p c ⊗ₜ[F₂] b) = y) :
    ClosedRowRepresentative A D C V p m a e c b y := by
  unfold ClosedRowRepresentative
  unfold TensorScalarSpecs.HasScalarCycle at hc
  dsimp only at hc ⊢
  obtain ⟨z₀, h₂, h₁⟩ := hc
  have hz := transport z₀
  unfold PageCycleTransported at hz
  dsimp only at hz
  rw [h₂, h₁, hy] at hz
  exact hz

private theorem inverseBaseSecondPage_scalarClass (B : BasedCW.{u})
    (A : F03Specs.PageData (baseFiltration B)) (p : ℕ)
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)) :
    (baseSecondPageIso B A p).symm.toLinearEquiv (scalarClass (B := B) p c) =
      closedToPage (baseFiltration B) A 2 p p c := by
  change (baseSecondPageIso B A p).inv (scalarClass (B := B) p c) = _
  calc
    _ = (baseSecondPageIso B A p).inv
        ((baseSecondPageIso B A p).hom (closedToPage (baseFiltration B) A 2 p p c)) :=
      congrArg (fun x => (baseSecondPageIso B A p).inv x) (closedBaseClass A p c).symm
    _ = _ := (baseSecondPageIso B A p).hom_inv_id_apply _

private def precomposeBaseSecondPage {B : BasedCW.{u}}
    (A : F03Specs.PageData (baseFiltration B)) (p q : ℕ) {Y : ModuleCat.{u} F₂}
    (P : (object A 2 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂] Y) :
    (HC F₂ B.space p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂] Y :=
  (TensorProduct.congr (baseSecondPageIso B A p).symm.toLinearEquiv
    (LinearEquiv.refl F₂ (FiberCoefficient B q))).trans P

private theorem precomposeBaseSecondPage_tmul {B : BasedCW.{u}}
    (A : F03Specs.PageData (baseFiltration B)) (p q : ℕ) {Y : ModuleCat.{u} F₂}
    (P : (object A 2 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂] Y)
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)) (b : FiberCoefficient B q) :
    precomposeBaseSecondPage A p q P (scalarClass (B := B) p c ⊗ₜ[F₂] b) =
      P (closedToPage (baseFiltration B) A 2 p p c ⊗ₜ[F₂] b) := by
  simp only [precomposeBaseSecondPage, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, inverseBaseSecondPage_scalarClass B A p c]

/- The frozen page definitions use the same maps with distinct elaborated
   grading proofs. Check the congruence with the complexes, filtrations and
   index proofs as parameters. The specialization preserves the original
   types of the parameters so it can reuse the equality directly. -/
open Lean Meta in
private def rowTypeForm (e : Expr) : MetaM Expr := do
  zetaReduce (← deltaExpand e (fun n => [``ClosedRowRepresentative, ``Representative,
    ``endpointShort].contains n))

open Lean Meta in
private def substituteTerms (mapping : Array (Expr × Expr)) (value : Expr) : Expr :=
  value.replace fun t => (mapping.find? (fun a => a.1 == t.consumeMData)).map Prod.snd

open Lean Meta in
private def collectIndexProofs (source target : Expr) : MetaM (List (Name × Expr)) := do
  let proofs ← IO.mkRef (#[] : Array Expr)
  let roots := [``ClosedRowRepresentative, ``Representative, ``endpointShort]
  for term in [source, target] do
    term.forEach' fun subterm => do
      let t := subterm.consumeMData
      if t.hasLooseBVars then return true
      let some name := t.getAppFn.constName? | return true
      if roots.any (fun root => root != name && root.isPrefixOf name) && (← isProof t) then
        proofs.modify fun previous => if previous.contains t then previous else previous.push t
        return false
      return true
  return (← proofs.get).toList.map (fun p => (`indexProof, p))

open Lean Meta in
private def makeAbstractBridge (source target : Expr) (inputs : List (Name × Expr)) :
    MetaM Expr := do
  let rec prove (inputs : List (Name × Expr)) (mapping : Array (Expr × Expr)) : MetaM Expr := do
    match inputs with
    | [] =>
      let lhs := substituteTerms mapping source
      let rhs := substituteTerms mapping target
      let proof ← mkAuxTheorem (← mkEq lhs rhs) (← mkEqRefl lhs)
      return substituteTerms (mapping.map Prod.swap) proof
    | (name, term) :: rest =>
      let type := substituteTerms mapping (← inferType term)
      withLocalDeclD name type fun localTerm =>
        prove rest (mapping.push (term, localTerm))
  prove inputs #[]

open Lean Meta Elab Tactic in
local elab "abstract_skeletal_representative" h:ident " with " equiv:ident ", " value:term :
    tactic => withMainContext do
  let hypothesis ← elabTerm h none
  let source ← inferType hypothesis
  let goal ← getMainGoal
  let target ← goal.getType
  let args ← source.getAppArgs.mapM (fun e => rowTypeForm e)
  let #[K₀, K, F₀, F, A, D, C, V, I, _, _, a, e, c, b, _] := args |
    throwError "Expected a closed row representative"
  let source' ← rowTypeForm source
  let target' ← rowTypeForm target
  let comparison ← elabTerm equiv none
  let baseValue ← rowTypeForm (← elabTerm value none)
  let baseModule := (← inferType baseValue).getAppArgs.back!
  let proofs ← collectIndexProofs source' target'
  let eq ← makeAbstractBridge source' target' ([
    (`scalarComplex, K₀), (`pathComplex, K), (`scalarFiltration, F₀), (`pathFiltration, F),
    (`scalarPage, A), (`pathPage, D), (`pathPageCohomology, C),
    (`fiberModule, V), (`cellIndex, I), (`baseModule, baseModule),
    (`baseValue, baseValue), (`fiberValue, b), (`scalarCoordinate, a),
    (`fiberCoordinate, e), (`closedCochain, c), (`comparison, comparison)] ++ proofs)
  let some (_, lhs, rhs) := (← inferType eq).eq? | throwError "Expected equality"
  let proof ← mkAppOptM ``Eq.mp #[some lhs, some rhs, some eq, some hypothesis]
  goal.assign proof
  replaceMainGoal []

private theorem representativeOnSkeletalPages {B : BasedCW.{u}}
    (A : F03Specs.PageData (baseFiltration B))
    (D : F03Specs.PageData (EndpointFiltration B)) (C : PageCohomology.Data (EndpointFiltration B) D)
    (q : ℕ) (a : ScalarCoordinates A) (e : FiberCoordinates D q) (p : ℕ)
    (E : (HC F₂ B.space p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂] object D 2 p ((p + q : ℕ) : ℤ))
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)) (b : FiberCoefficient B q)
    (h : ClosedRowRepresentative A D C (FiberCoefficient B q) p ((p + q : ℕ) : ℤ)
      (a p) (e p) c b (E (scalarClass (B := B) p c ⊗ₜ[F₂] b))) :
    Representative A D q C a e p E c b := by
  abstract_skeletal_representative h with E, (scalarClass (B := B) p c)


private theorem representativeOfClosedScalar {B : BasedCW.{u}}
    (A : F03Specs.PageData (baseFiltration B)) (C₀ : PageCohomology.Data (baseFiltration B) A)
    (D : F03Specs.PageData (EndpointFiltration B)) (C : PageCohomology.Data (EndpointFiltration B) D)
    (q : ℕ) (a : ScalarCoordinates A) (e : FiberCoordinates D q) (p : ℕ)
    (P : (object A 2 p p ⊗[F₂] FiberCoefficient B q) ≃ₗ[F₂] object D 2 p ((p + q : ℕ) : ℤ))
    (c : (closed (baseFiltration B) p p : ModuleCat F₂)) (b : FiberCoefficient B q)
    (transport : ∀ z₀ : (scalarShort A p).cycles, TransportedCycle A D q C₀ C a e p P z₀ b) :
    Representative A D q C a e p (precomposeBaseSecondPage A p q P) c b := by
  apply representativeOnSkeletalPages
  exact representativeFromScalar A D C₀ C (FiberCoefficient B q) p ((p + q : ℕ) : ℤ)
    (a p) (e p) P c b (scalarCycle B A C₀ p c) transport
    _ (precomposeBaseSecondPage_tmul A p q P c b).symm

/-- Tensor the scalar skeletal row and identify its second page with ordinary
base cohomology. -/
theorem rowComparison : RowComparison.{u, v} := by
  intro B A C₀ D C q κ _ β a e w ha he
  obtain ⟨firstPage, secondPage⟩ := cycleTransport B A C₀ D C q β a e w ha he
  refine ⟨firstPage, ?_⟩
  intro p
  obtain ⟨P, hP⟩ := secondPage p
  refine ⟨precomposeBaseSecondPage A p q P, ?_⟩
  intro c b
  exact representativeOfClosedScalar A C₀ D C q a e p P c b (fun z₀ => hP z₀ b)

end JointGeometry.PathSerre
