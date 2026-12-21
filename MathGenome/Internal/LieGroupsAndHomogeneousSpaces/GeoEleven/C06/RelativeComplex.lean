import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RelativeComplex
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ExteriorCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Batteries.Tactic.OpenPrivate

open Function Set
set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff Manifold Topology BigOperators
open Specs.GeoEleven.RelativeComplex
open Specs.GeoEleven.InvariantTensors
open Specs.GeoEleven.DeRhamAlgebra
open Specs.GeoEleven.Forms
open Specs.GeoEleven.ExteriorCalculus

namespace GeoEleven.RelativeComplex

noncomputable section

open private formComplex gradedRingOf gradedAlgebraOf from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra
open private derivative_one derivative_mul coset_action_base coset_subgroup_base
  inverse_smul_section derivative_symm_section from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantTensors

section Group

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

/-- The coefficient terms in Cartan’s formula vanish on left-invariant inputs. -/
private theorem leftInvariant_derivative {q : ℕ} (a : FormValue (M := G) I q ℝ)
    (ha : IsSmoothValue I a)
    (hinv : ∀ g : G, pullbackValue I I (g * ·) a = a)
    (v : Fin (q + 1) → E) :
    exteriorDerivativeValue I a (1 : G) v =
      bracketSum (V := GroupLieAlgebra I G) q (a 1) v := by
  let X (i : Fin (q + 1)) (g : G) : TangentSpace I g :=
    mfderiv I I (Specs.GeoEleven.LieGroups.leftTranslationValue g) (1 : G) (v i)
  have hX (i) : Specs.GeoEleven.Fields.SmoothFieldOnValue I (X i) univ :=
    (leftInvariantExtension (E := E) (G := G) (v i)).1.contMDiffOn
  have hX₁ (i) : X i 1 = v i := by
    change mfderiv I I ((1 : G) * ·) 1 (v i) = v i
    rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  have htuple : (fun i => X i 1) = v := funext hX₁
  have hcoeff (i : Fin (q + 1)) :
      (fun g => a g (i.removeNth (fun j => X j g))) = fun _ => a 1 (i.removeNth v) := by
    funext g
    have h := congrArg (fun f : FormValue (M := G) I q ℝ => f 1 (i.removeNth v)) (hinv g)
    change a (g * 1) (fun j => mfderiv I I (g * ·) 1 (v (i.succAbove j))) =
      a 1 (i.removeNth v) at h
    rw [mul_one] at h
    exact h
  rw [← htuple] at ⊢
  rw [GeoEleven.Forms.exteriorDerivative_apply_fields isOpen_univ ha hX 1 (mem_univ _)]
  rw [htuple]
  simp only [invariantEvaluation, hcoeff, mvfderiv_const, zero_apply,
    smul_zero, Finset.sum_const_zero, zero_add]
  cases q with
  | zero => rfl
  | succ q =>
    simp only [bracketTerms, bracketSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [htuple]
    simp only [Specs.GeoEleven.Fields.fieldBracketWithinValue, VectorField.mlieBracketWithin_univ]
    rw [tangentLieBracket (E := E) (G := G) (v i.castSucc) (v j.succ)]
    rfl

end Group

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Subgroup G} [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Q" => (G ⧸ H)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)

variable (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G (G ⧸ H))

private abbrev cosetDerivative (g : G) (x : Q) : F ≃ₗ[ℝ] F :=
  cosetLeftDerivativeValue H hs g x

local notation "D" => (cosetDerivative hs)
local notation "L" => (cosetLeftValue H hs)

private theorem fixed_eval {q : ℕ} (a : FormValue (M := Q) J q ℝ)
    (ha : ∀ g : G, pullbackValue J J (L g) a = a) (g : G) (x : Q) (v : Fin q → F) :
    a (g • x) (fun i => D g x (v i)) = a x v :=
  congrArg (fun b : FormValue (M := Q) J q ℝ => b x v) (ha g)

private theorem alternating_continuous {q : ℕ} (a : F [⋀^Fin q]→ₗ[ℝ] ℝ) :
    Continuous a := by
  classical
  let b := Module.finBasis ℝ F
  have ha (v : Fin q → F) :
      a v = ∑ k : Fin q → Fin (Module.finrank ℝ F),
        (∏ i, b.repr (v i) (k i)) • a (fun i => b (k i)) := by
    conv_lhs => rw [show v = (fun i => ∑ j, b.repr (v i) j • b j) from
      funext (fun i => (b.sum_repr (v i)).symm)]
    change a.toMultilinearMap _ = _
    rw [MultilinearMap.map_sum_finset]
    simp only [MultilinearMap.map_smul_univ, Fintype.piFinset_univ]
    rfl
  rw [show (⇑a) = _ from funext ha]
  exact continuous_finsetSum _ fun k _ => (continuous_finsetProd _ fun i _ =>
    (b.coord (k i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul
      continuous_const

private def extendForm {q : ℕ} (u : F [⋀^Fin q]→L[ℝ] ℝ) :
    FormValue (M := Q) J q ℝ :=
  fun x => u.compContinuousLinearMap
    (D (QuotientGroup.mk_surjective x).choose o).symm.toLinearMap.toContinuousLinearMap

private theorem extendForm_mk {q : ℕ} {u : F [⋀^Fin q]→L[ℝ] ℝ}
    (hu : ∀ (h : H) (v : Fin q → F), u (fun i => D (h : G) o (v i)) = u v)
    (g : G) (v : Fin q → F) :
    extendForm hs u (π g) v = u (fun i => (D g o).symm (v i)) := by
  let k : G := (QuotientGroup.mk_surjective (π g)).choose
  have hk : π k = π g := (QuotientGroup.mk_surjective (π g)).choose_spec
  let h : H := ⟨g⁻¹ * k, (QuotientGroup.eq (s := H)).1 hk.symm⟩
  have hg : g * (h : G) = k := by simp [h]
  change u (fun i => (D k o).symm (v i)) = _
  rw [← hg]
  have hmul : D (g * (h : G)) o = (D (h : G) o).trans (D g ((h : G) • o)) :=
    derivative_mul hs g h o
  rw [hmul, coset_subgroup_base]
  change u (fun i => (D (h : G) o).symm ((D g o).symm (v i))) = _
  simpa only [LinearEquiv.apply_symm_apply] using
    (hu h (fun i => (D (h : G) o).symm ((D g o).symm (v i)))).symm

private theorem extendForm_invariant {q : ℕ} {u : F [⋀^Fin q]→L[ℝ] ℝ}
    (hu : ∀ (h : H) (v : Fin q → F), u (fun i => D (h : G) o (v i)) = u v) (g : G) :
    pullbackValue J J (L g) (extendForm hs u) = extendForm hs u := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  change extendForm hs u (π (g * k)) (fun i => D g (π k) (v i)) =
    extendForm hs u (π k) v
  have hmul : D (g * k) o = (D k o).trans (D g (π k)) := by
    simpa only [coset_action_base] using derivative_mul hs g k o
  erw [extendForm_mk hs hu (g * k), extendForm_mk hs hu k, hmul]
  simp

private theorem pullback_coset_leftInvariant
    (hp : SmoothSubmersion I J π) {q : ℕ} (a : FormValue (M := Q) J q ℝ)
    (ha : ∀ g : G, pullbackValue J J (L g) a = a) (g : G) :
    pullbackValue I I (g * ·) (pullbackValue I J π a) = pullbackValue I J π a := by
  have hd : ContMDiff I I ∞ (g * ·) := contMDiff_mul_left
  have hc : π ∘ (g * ·) = (L g) ∘ π := rfl
  change GeoEleven.Forms.pullback I I (g * ·) (GeoEleven.Forms.pullback I J π a) =
    GeoEleven.Forms.pullback I J π a
  have ha' (g : G) : GeoEleven.Forms.pullback J J (L g) a = a := ha g
  rw [← GeoEleven.Forms.pullback_comp a (hd.mdifferentiable (by simp))
    (hp.1.mdifferentiable (by simp)), hc,
    GeoEleven.Forms.pullback_comp a (hp.1.mdifferentiable (by simp))
      ((L g).contMDiff.mdifferentiable (by simp)), ha']

/-- A local section makes the tangent transport a smooth family in each chart. -/
private theorem extendForm_smooth {q : ℕ} {u : F [⋀^Fin q]→L[ℝ] ℝ}
    (hp : SmoothSubmersion I J π)
    (hu : ∀ (h : H) (v : Fin q → F), u (fun i => D (h : G) o (v i)) = u v) :
    IsSmoothValue J (extendForm hs u) := by
  intro a z hz
  let c := extChartAt J a
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (c.symm z)
  obtain ⟨V, σ, hV, hgV, hσ, _, hsec⟩ := cosetLocalSection H hp g
  let τ := trivializationAt F (TangentSpace J) a
  let U := V ∩ τ.baseSet
  let W := c.target ∩ c.symm ⁻¹' V
  have hU : IsOpen U := hV.inter τ.open_baseSet
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) hV
  have hzW : z ∈ W := ⟨hz, by change c.symm z ∈ V; rwa [← hg]⟩
  have hcW : MapsTo c.symm W U := fun y hy =>
    ⟨hy.2, by simpa [τ, TangentBundle.trivializationAt_baseSet, c] using c.map_target hy.1⟩
  have hσU : ContMDiffOn J I ∞ σ U := hσ.mono inter_subset_left
  have hsecU : ∀ x ∈ U, π (σ x) = x := fun x hx => hsec x hx.1
  let B (x : Q) : F →L[ℝ] F :=
    (D (σ x) o).symm.toLinearMap.toContinuousLinearMap.comp (τ.symmL ℝ x)
  have hB (v : F) : ContMDiffOn J 𝓘(ℝ, F) ∞ (fun x => B x v) U := by
    let τ₀ := trivializationAt F (TangentSpace J) o
    have ho : o ∈ τ₀.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) o
    let w (x : Q) : TangentBundle J Q := ⟨x, τ.symmL ℝ x v⟩
    have hw : ContMDiffOn J (J).tangent ∞ w U := by
      apply (τ.contMDiffOn_section_iff hU inter_subset_right).2
      apply (contMDiffOn_const (c := v)).congr
      intro x hx
      exact (τ.continuousLinearMapAt_apply_of_mem ℝ hx.2 _).symm.trans
        (τ.continuousLinearMapAt_symmL hx.2 v)
    let lift (p : G × TangentBundle J Q) : TangentBundle J Q :=
      ⟨p.1 • p.2.proj, mfderiv J J (fun y : Q => p.1 • y) p.2.proj p.2.2⟩
    have hlift : ContMDiff ((I).prod (J).tangent) (J).tangent ∞ lift :=
      GeoEleven.contMDiff_tangentMapFamily (f := fun p : G × Q => p.1 • p.2) hs.contMDiff_smul
    let f (x : Q) := lift ((σ x)⁻¹, w x)
    have hf : ContMDiffOn J (J).tangent ∞ f U :=
      hlift.comp_contMDiffOn (hσU.inv.prodMk hw)
    have hproj (x : Q) (hx : x ∈ U) : (f x).proj = o := inverse_smul_section hsecU hx
    have hf' := (Bundle.Trivialization.contMDiffOn_iff (e := τ₀) (f := f) (s := U)
      (fun x hx => τ₀.mem_source.mpr ((hproj x hx).symm ▸ ho))).mp hf
    let L₀ : F →L[ℝ] F := τ₀.symmL ℝ o
    apply (L₀.contMDiff.comp_contMDiffOn hf'.2).congr
    intro x hx
    have hEq : f x = (⟨o, D (σ x)⁻¹ x (τ.symmL ℝ x v)⟩ : TangentBundle J Q) :=
      Bundle.TotalSpace.ext (hproj x hx) HEq.rfl
    change (D (σ x) o).symm (τ.symmL ℝ x v) = L₀ (τ₀ (f x)).2
    rw [hEq, derivative_symm_section hs hsecU hx]
    exact (τ₀.symmL_continuousLinearMapAt ho _).symm.trans
      (congrArg L₀ (τ₀.continuousLinearMapAt_apply_of_mem ℝ ho _))
  have hBW : ContDiffOn ℝ ∞ (B ∘ c.symm) W := by
    apply contDiffOn_clm_apply.mpr
    intro v
    exact ((hB v).comp ((contMDiffOn_extChartAt_symm a).mono inter_subset_left) hcW).contDiffOn
  let coeff (y : F) := u.compContinuousLinearMap (B (c.symm y))
  have hcoeff : ContDiffOn ℝ ∞ coeff W := by
    intro y hy
    have hCLM : ContMDiffWithinAt 𝓘(ℝ, F)
        𝓘(ℝ, (F [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin q]→L[ℝ] ℝ)) ∞
        (fun z => ContinuousAlternatingMap.compContinuousLinearMapCLM (B (c.symm z))) W y :=
      (hBW.contMDiffOn y hy).compContinuousLinearMapCLM
    exact (hCLM.clm_apply (contMDiffWithinAt_const (c := u))).contDiffWithinAt
  have heq : EqOn coeff (coefficientsValue J (extendForm hs u) a) W := by
    intro y hy
    apply ContinuousAlternatingMap.ext
    intro v
    let x := c.symm y
    have hx : x ∈ U := hcW hy
    have hx' : x ∈ (chartAt F a).source := by
      simpa [τ, TangentBundle.trivializationAt_baseSet] using hx.2
    have hchart : τ.symmL ℝ x =
        mfderivWithin 𝓘(ℝ, F) J c.symm (range J) y := by
      rw [TangentBundle.symmL_trivializationAt hx', c.right_inv hy.1]
    change u (fun i => (D (σ x) o).symm (τ.symmL ℝ x (v i))) =
      extendForm hs u x (fun i => mfderivWithin 𝓘(ℝ, F) J c.symm (range J) y (v i))
    rw [← hchart]
    let args : Fin q → F := fun i => τ.symmL ℝ x (v i)
    have h := (extendForm_mk hs hu (σ x) args).symm
    change u (fun i => (D (σ x) o).symm (args i)) = extendForm hs u x args
    exact h.trans (congrArg (fun y : Q => extendForm hs u y args) (hsecU x hx))
  exact ⟨W, coeff, hW, hzW, hcoeff, fun y hy => heq hy.2, heq hzW⟩

variable {A : Submodule ℝ E} {ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))}
  (e : (E ⧸ A) ≃ₗ[ℝ] F)

private theorem invariant_of_mem (C : FormComplex J (actionMaps (M := Q) G))
    {q : ℕ} (a : C.forms q) (g : G) : pullbackValue J J (L g) a.val = a.val :=
  ((C.mem_forms a.val).mp a.property).2 _ ⟨g, rfl⟩

private def evaluation (C : FormComplex J (actionMaps (M := Q) G))
    (hρ : ∀ (h : H) (w : E ⧸ A), e (ρ h w) = D (h : G) o (e w))
    (q : ℕ) : C.forms q →ₗ[ℝ] Cochains A ρ q where
  toFun a := ⟨(a.val o).toAlternatingMap.compLinearMap e.toLinearMap, by
    intro h v
    have hfixed := fixed_eval hs a.val (invariant_of_mem hs C a) (h : G) o
      (fun i => e (v i))
    rw [coset_subgroup_base] at hfixed
    change a.val o (fun i => e (ρ h (v i))) = a.val o (fun i => e (v i))
    simp only [hρ]
    exact hfixed⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (AlternatingMap.ext fun _ => rfl)

private theorem evaluation_bijective (hp : SmoothSubmersion I J π)
    (C : FormComplex J (actionMaps (M := Q) G))
    (hρ : ∀ (h : H) (w : E ⧸ A), e (ρ h w) = D (h : G) o (e w)) (q : ℕ) :
    Bijective (evaluation hs e C hρ q) := by
  constructor
  · intro a b hab
    have hb (v : Fin q → F) : a.val o v = b.val o v := by
      have h := congrArg (fun y : Cochains A ρ q => y.val (fun i => e.symm (v i))) hab
      change a.val o (fun i => e (e.symm (v i))) = b.val o (fun i => e (e.symm (v i))) at h
      simpa only [e.apply_symm_apply] using h
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have evalAt (f : C.forms q) :
        f.val (π g) v = f.val o (fun i => (D g o).symm (v i)) := by
      have h := fixed_eval hs f.val (invariant_of_mem hs C f) g o
        (fun i => (D g o).symm (v i))
      change f.val (g • o) (fun i => D g o ((D g o).symm (v i))) = _ at h
      have hgo : g • o = π g := coset_action_base g
      calc
        f.val (π g) v = f.val (g • o) v := congrArg (fun x : Q => f.val x v) hgo.symm
        _ = _ := by simpa only [LinearEquiv.apply_symm_apply] using h
    rw [evalAt, evalAt, hb]
  · intro b
    let a := b.val.compLinearMap e.symm.toLinearMap
    let u : F [⋀^Fin q]→L[ℝ] ℝ :=
      { toAlternatingMap := a
        cont := alternating_continuous a }
    have hu (h : H) (v : Fin q → F) : u (fun i => D (h : G) o (v i)) = u v := by
      have h' (i) : e.symm (D (h : G) o (v i)) = ρ h (e.symm (v i)) := by
        apply e.injective
        rw [hρ, e.apply_symm_apply, e.apply_symm_apply]
      change b.val (fun i => e.symm (D (h : G) o (v i))) = b.val (fun i => e.symm (v i))
      simp only [h']
      exact b.property h _
    let f : C.forms q := ⟨extendForm hs u, (C.mem_forms _).mpr
      ⟨extendForm_smooth hs hp hu, fun _ ⟨g, h⟩ => h ▸ extendForm_invariant hs hu g⟩⟩
    refine ⟨f, Subtype.ext (AlternatingMap.ext fun v => ?_)⟩
    change extendForm hs u (π 1) (fun i => e (v i)) = b.val v
    have hD : D (1 : G) o = LinearEquiv.refl ℝ F := derivative_one hs o
    rw [extendForm_mk hs hu 1, hD]
    change b.val (fun i => e.symm (e (v i))) = b.val v
    simp

private theorem eval_wedge {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : ℕ} (a : F [⋀^Fin p]→L[ℝ] ℝ) (b : F [⋀^Fin q]→L[ℝ] ℝ)
    (f : V →ₗ[ℝ] F) :
    (wedgeFiberValue a b).toAlternatingMap.compLinearMap f =
      cochainWedge (a.toAlternatingMap.compLinearMap f) (b.toAlternatingMap.compLinearMap f) := by
  ext v
  change LinearMap.mul' ℝ ℝ
      ((a.toAlternatingMap.domCoprod b.toAlternatingMap) ((f ∘ v) ∘ finSumFinEquiv)) =
    LinearMap.mul' ℝ ℝ
      (((a.toAlternatingMap.compLinearMap f).domCoprod
        (b.toAlternatingMap.compLinearMap f)) (v ∘ finSumFinEquiv))
  simp only [AlternatingMap.domCoprod_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn'
  simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  rfl

private theorem cast_eval {U V : ℕ → Type*} (f : ∀ q, U q → V q)
    {p q : ℕ} (h : p = q) (x : U p) : (h ▸ f p x) = f q (h ▸ x) := by
  cases h
  rfl

open private fixedUnit fixedWedge val_cast_fixed from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra

set_option maxHeartbeats 1000000 in
private def makeCorrespondence (hp : SmoothSubmersion I J π)
    (he : ∀ v : E, e (A.mkQ v) = mfderiv I J π (1 : G) v)
    (ha : ∀ (h : H) (v : E),
      ρ h (A.mkQ v) = A.mkQ (Specs.GeoEleven.Adjoint.adjointLinearValue (h : G) v))
    (hρ : ∀ (h : H) (w : E ⧸ A), e (ρ h w) = D (h : G) o (e w)) :
    Correspondence H A e ρ := by
  let S := actionMaps (M := Q) G
  let C := formComplex J S (fun f hf => by
    obtain ⟨g, rfl⟩ := hf
    exact (L g).contMDiff)
  let ev (q : ℕ) := LinearEquiv.ofBijective (evaluation hs e C hρ q)
    (evaluation_bijective hs e hp C hρ q)
  have ev_apply (q : ℕ) (a : C.forms q) (v : Fin q → E ⧸ A) :
      (ev q a).val v = a.val o (fun i => e (v i)) := rfl
  have ev_pull (q : ℕ) (a : C.forms q) (v : Fin q → E) :
      (ev q a).val (fun i => A.mkQ (v i)) = pullbackValue I J π a.val 1 v := by
    rw [ev_apply]
    change a.val o (fun i => e (A.mkQ (v i))) = a.val o (fun i => mfderiv I J π 1 (v i))
    simp only [he]
  let d (q : ℕ) : Cochains A ρ q →ₗ[ℝ] Cochains A ρ (q + 1) :=
    (ev (q + 1)).toLinearMap.comp ((C.d q).comp (ev q).symm.toLinearMap)
  have d_eval (q : ℕ) (a : C.forms q) : d q (ev q a) = ev (q + 1) (C.d q a) := by
    change ev (q + 1) (C.d q ((ev q).symm (ev q a))) = _
    rw [LinearEquiv.symm_apply_apply]
  have formula (q : ℕ) (a : C.forms q) (v : Fin (q + 1) → E) :
      (ev (q + 1) (C.d q a)).val (fun i => A.mkQ (v i)) =
        bracketSum (V := GroupLieAlgebra I G) q
          (fun w => (ev q a).val (fun i => A.mkQ (w i))) v := by
    have hsm := ((C.mem_forms a.val).mp a.property).1
    simp only [ev_pull, C.d_apply]
    have hnat : exteriorDerivativeValue I (pullbackValue I J π a.val) =
        pullbackValue I J π (exteriorDerivativeValue J a.val) :=
      GeoEleven.Forms.exteriorDerivative_pullback hp.1 hsm
    erw [← hnat]
    exact leftInvariant_derivative _ (GeoEleven.Forms.isSmooth_pullback_boundaryless hsm hp.1)
      (pullback_coset_leftInvariant hs hp a.val (invariant_of_mem hs C a)) v
  let u : Cochains A ρ 0 := ev 0 (fixedUnit J S)
  let prod {p q : ℕ} : Cochains A ρ p →ₗ[ℝ] Cochains A ρ q →ₗ[ℝ] Cochains A ρ (p + q) :=
    LinearMap.mk₂ ℝ (fun a b => ev (p + q)
      (fixedWedge J S ((ev p).symm a) ((ev q).symm b)))
      (by intros; simp)
      (by intros; simp)
      (by intros; simp)
      (by intros; simp)
  have hprod {p q : ℕ} (a : C.forms p) (b : C.forms q) :
      prod (ev p a) (ev q b) = ev (p + q) (fixedWedge J S a b) := by
    change ev (p + q) (fixedWedge J S ((ev p).symm (ev p a)) ((ev q).symm (ev q b))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  let gr : DirectSum.GRing (Cochains A ρ) :=
    gradedRingOf u (fun {_ _} => prod)
      (by
        intro p x
        obtain ⟨a, rfl⟩ := (ev p).surjective x
        change (Nat.zero_add p ▸ prod (ev 0 (fixedUnit J S)) (ev p a)) = ev p a
        rw [hprod, cast_eval (fun q a => ev q a)]
        apply congrArg (ev p)
        apply Subtype.ext
        exact (val_cast_fixed J (Nat.zero_add p) _).trans (ExteriorAlgebra.one_wedge J a.val))
      (by
        intro p x
        obtain ⟨a, rfl⟩ := (ev p).surjective x
        change prod (ev p a) (ev 0 (fixedUnit J S)) = ev p a
        rw [hprod]
        apply congrArg (ev p)
        exact Subtype.ext (ExteriorAlgebra.wedge_one J a.val))
      (by
        intro p q r x y z
        obtain ⟨a, rfl⟩ := (ev p).surjective x
        obtain ⟨b, rfl⟩ := (ev q).surjective y
        obtain ⟨c, rfl⟩ := (ev r).surjective z
        simp only [hprod, cast_eval (fun q a => ev q a)]
        apply congrArg (ev (p + (q + r)))
        exact Subtype.ext ((val_cast_fixed J (Nat.add_assoc p q r) _).trans
          (ExteriorAlgebra.wedge_assoc J a.val b.val c.val)))
  refine {
    forms := C
    eval := ev
    eval_apply := ev_apply
    eval_pullback := ev_pull
    d := d
    chain := fun q a => (d_eval q a).symm
    d_sq := ?_
    bracket_formula := ?_
    horizontal := ?_
    adjoint_fixed := ?_
    gradedRing := gr
    gradedAlgebra := @gradedAlgebraOf (Cochains A ρ) _ _ gr (fun {_ _} => prod) (fun _ _ => rfl)
    unit_apply := fun v => rfl
    mul_apply := ?_
    leibniz := ?_
    map_one := rfl
    map_mul := fun a b => (hprod a b).symm }
  · intro q a
    obtain ⟨b, rfl⟩ := (ev q).surjective a
    rw [d_eval, d_eval, C.d_sq, map_zero]
  · intro q a v
    obtain ⟨b, rfl⟩ := (ev q).surjective a
    rw [d_eval]
    exact formula q b v
  · intro q a v i hi
    apply (d q a).val.map_coord_zero i
    simpa using hi
  · intro q a v h
    simp only [← ha]
    exact (d q a).property h _
  · intro p q a b
    obtain ⟨a, rfl⟩ := (ev p).surjective a
    obtain ⟨b, rfl⟩ := (ev q).surjective b
    change (prod (ev p a) (ev q b)).val = _
    rw [hprod]
    exact eval_wedge (F := F) (a.val o) (b.val o) e.toLinearMap
  · intro mul p q a b
    obtain ⟨a, rfl⟩ := (ev p).surjective a
    obtain ⟨b, rfl⟩ := (ev q).surjective b
    have hdeg : (p + 1) + q = (p + q) + 1 := by omega
    change d (p + q) (prod (ev p a) (ev q b)) =
      (hdeg ▸ prod (d p (ev p a)) (ev q b)) +
        ((-1 : ℝ) ^ p) • prod (ev p a) (d q (ev q b))
    simp only [hprod, d_eval, cast_eval (fun q a => ev q a), ← map_smul]
    change ev ((p + q) + 1) _ =
      ev ((p + q) + 1) (hdeg ▸ fixedWedge J S (C.d p a) b) +
        ev ((p + q) + 1) (((-1 : ℝ) ^ p) • fixedWedge J S a (C.d q b))
    rw [← map_add]
    apply congrArg (ev ((p + q) + 1))
    apply Subtype.ext
    have h := val_cast_fixed J hdeg (fixedWedge J S (C.d p a) b)
    change exteriorDerivativeValue J (wedgeValue J a.val b.val) =
      (hdeg ▸ fixedWedge J S (C.d p a) b).val +
        ((-1 : ℝ) ^ p) • wedgeValue J a.val (exteriorDerivativeValue J b.val)
    rw [h]
    exact ExteriorAlgebra.exteriorDerivative_wedge J a.val b.val
      ((C.mem_forms _).mp a.property).1 ((C.mem_forms _).mp b.property).1

end Quotient

/-- Evaluation at the identity coset identifies invariant forms with relative cochains. -/
theorem exists_relativeComplex : exists_relativeComplexType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, m, _, hp, hs, _, _, e, ρ, he, ha, hρ⟩ :=
    exists_cosetIsotropy (E := E) H hH
  let := t
  let := s
  let := c
  let := m
  exact ⟨t, s, A, B, hA, hAB, c, m, hp, e, ρ, he, ha,
    ⟨makeCorrespondence hs e hp he ha hρ⟩⟩

end
end GeoEleven.RelativeComplex
