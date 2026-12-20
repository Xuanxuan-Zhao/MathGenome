import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerGlobalAssembly
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerFrameComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import Batteries.Tactic.OpenPrivate

/-! Global assembly of the normalized Euler form from positive orthonormal frames. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.EulerGlobalAssembly

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.ExteriorData SmoothManifolds.FormPullbackData
  SmoothManifolds.MayerVietorisData
open Specs.Geo06.DeRhamComplex (OpenSubset)
open Geo06.DeRhamCoverExactSequence (openFieldEquiv)
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm globalEulerType)
open Specs.Geo0702.Euler.EulerGlobalAssembly
open Geo0702.Euler.EulerFrameComparison
open Geo0702.Euler.PfaffianLocalAlgebra (localClosed)
open Geo0702.FrameData (BundleOrientation)
open Geo0702.BundleData (IsMetricCompatible)
open P202.ConnectionData

open private openFieldEquiv_apply from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem fiberPullback_comp {X Y Z : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] {k : ℕ}
    (L : X →ₗ[ℝ] Y) (J : Y →ₗ[ℝ] Z) (η : Fiber Z k) :
    fiberPullback k L (fiberPullback k J η) = fiberPullback k (J.comp L) η := by
  simp only [fiberPullback, ← LinearMap.dualMap_comp_dualMap, exteriorPower.map_comp,
    LinearMap.comp_apply]

private abbrev openInclusion {U V : TopologicalSpace.Opens M} (h : (U : Set M) ⊆ V)
    (p : U) : V := ⟨p.val, h p.property⟩

private theorem openFieldEquiv_restrict {U V : TopologicalSpace.Opens M}
    (R : OpenSubset S U U.isOpen) (O : OpenSubset S V V.isOpen)
    (h : (U : Set M) ⊆ V)
    (L : ∀ p : U, TangentSpace R.manifold p →ₗ[ℝ] TangentSpace O.manifold (openInclusion h p))
    (hL : ∀ p,
      (SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion
        (openInclusion h p)).comp (L p) =
      SmoothManifolds.differential R.manifold S Subtype.val R.smooth_inclusion p)
    {k : ℕ} (η : RestrictedField S V k) :
    pullbackField R.manifold O.manifold (openInclusion h) L
      (openFieldEquiv O (cotangentValue S) (cotangentValue O.manifold) k η) =
      openFieldEquiv R (cotangentValue S) (cotangentValue R.manifold) k
        (fun p => η (openInclusion h p)) := by
  funext p
  let q : V := openInclusion h p
  let X := TangentSpace R.manifold p
  let Y := TangentSpace O.manifold q
  let Z := TangentSpace S p.val
  let l : X →ₗ[ℝ] Y := L p
  let j : Y →ₗ[ℝ] Z :=
    SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion q
  let d : X →ₗ[ℝ] Z :=
    SmoothManifolds.differential R.manifold S Subtype.val R.smooth_inclusion p
  let ηO : Field O.manifold k :=
    openFieldEquiv O (cotangentValue S) (cotangentValue O.manifold) k η
  let F : RestrictedField S U k := fun x => η (openInclusion h x)
  have hO : ηO q = fiberPullback (V := Y) (W := Z) k j (η q) :=
    openFieldEquiv_apply O (cotangentValue S) (cotangentValue O.manifold) k η q
  have hR : openFieldEquiv R (cotangentValue S) (cotangentValue R.manifold) k F p =
      fiberPullback (V := X) (W := Z) k d (η q) :=
    openFieldEquiv_apply R (cotangentValue S) (cotangentValue R.manifold) k F p
  change fiberPullback (V := X) (W := Y) k l (ηO q) = _
  have h₁ : fiberPullback (V := X) (W := Y) k l (ηO q) =
      fiberPullback (V := X) (W := Y) k l (fiberPullback (V := Y) (W := Z) k j (η q)) :=
    congrArg (fiberPullback (V := X) (W := Y) k l) hO
  have h₂ := @fiberPullback_comp X Y Z inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance k l j (η q)
  have hd : j.comp l = d := hL p
  have h₃ := congrArg (fun D : X →ₗ[ℝ] Z => fiberPullback (V := X) (W := Z) k D (η q)) hd
  exact h₁.trans (h₂.trans (h₃.trans hR.symm))

/-- Expressing forms in ambient tangent fibers is compatible with nested restriction. -/
theorem ambientField_inclus {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V)
    {k : ℕ} (ω : smoothFormValue (frameDomainValue S V hV).manifold k) :
    ambientField (U := ⟨U,hU⟩) (frameDomainValue S U hU)
      (pullbackValue (inclus h) (inclus_smooth (S := S) hU hV h) k ω) =
    fun p : U => ambientField (U := ⟨V,hV⟩) (frameDomainValue S V hV) ω (inclus h p) := by
  let O := frameDomainValue S V hV
  let R := frameDomainValue S U hU
  let φ := openFieldEquiv (U := ⟨U,hU⟩) R (cotangentValue S) (cotangentValue R.manifold) k
  let ψ := openFieldEquiv (U := ⟨V,hV⟩) O (cotangentValue S) (cotangentValue O.manifold) k
  let L := SmoothManifolds.differential R.manifold O.manifold (inclus h) (inclus_smooth (S := S) hU hV h)
  let η := ψ.symm ω.val
  let β := pullbackValue (S := R.manifold) (T := O.manifold) (inclus h) (inclus_smooth (S := S) hU hV h) k ω
  let F : RestrictedField S ⟨U,hU⟩ k := fun p => η (openInclusion h p)
  have hβ : β.val = pullbackField R.manifold O.manifold (inclus h) L ω.val :=
    (Geo06.DeRhamComplex.pullback (canonicalCalculusValue R.manifold)
      (canonicalCalculusValue O.manifold) (inclus h) (inclus_smooth (S := S) hU hV h)).forms_apply k ω
  have hη : pullbackField R.manifold O.manifold (inclus h) L ω.val =
      pullbackField R.manifold O.manifold (inclus h) L (ψ η) :=
    congrArg (pullbackField R.manifold O.manifold (inclus h) L)
      (ψ.apply_symm_apply ω.val).symm
  have hF : pullbackField R.manifold O.manifold (inclus h) L (ψ η) = φ F :=
    openFieldEquiv_restrict (U := ⟨U,hU⟩) (V := ⟨V,hV⟩)
      R O h L (inclus_differential (S := S) hU hV h) η
  change φ.symm β.val = F
  exact φ.injective ((φ.apply_symm_apply β.val).trans (hβ.trans (hη.trans hF)))

private theorem pullback_closed {I : Type v} (U : I → TopologicalSpace.Opens M)
    (O : ∀ i, OpenSubset S (U i) (U i).isOpen) (cover : ∀ p : M, ∃ i, p ∈ U i)
    {k : ℕ} (ω : smoothFormValue S k)
    (h : ∀ i, exteriorDerivativeValue (O i).manifold k
      (pullbackValue Subtype.val (O i).smooth_inclusion k ω) = 0) :
    exteriorDerivativeValue S k ω = 0 := by
  apply Subtype.ext
  funext p
  obtain ⟨i, hi⟩ := cover p
  have he :
      pullbackValue Subtype.val (O i).smooth_inclusion (k+1) (exteriorDerivativeValue S k ω) = 0 :=
    ((Geo06.DeRhamComplex.pullback (canonicalCalculusValue (O i).manifold)
      (canonicalCalculusValue S) Subtype.val (O i).smooth_inclusion).comm k ω).trans (h i)
  have hv := congrArg (ambientField (O i)) he
  have hz : ambientField (O i) (0 : smoothFormValue (O i).manifold (k+1)) = 0 :=
    (openFieldEquiv (O i) (cotangentValue S) (cotangentValue (O i).manifold) (k+1)).symm.toLinearMap.map_zero
  rw [ambientField_pullback, hz] at hv
  exact congrFun hv ⟨p, hi⟩

variable {m : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

/-- Domains equipped with a positive orthonormal frame. -/
abbrev PositiveDomain := @positiveDomainValue

/-- The positive orthonormal frame domains cover the entire base. -/
theorem positiveDomain_cover (g : SmoothFiberMetric B) (o : BundleOrientation B) (p : M) :
    ∃ i : PositiveDomain g o, p ∈ i.1 := by
  obtain ⟨U,hU,hp,e,he⟩ := o.local_positive p
  obtain ⟨e',h'⟩ := _root_.Geo0702.Core.Frames.localOrthonormalFrame g e
  exact ⟨⟨⟨U,hU⟩,⟨e', fun q => ⟨(h' q).1, (h' q).2.trans (he q)⟩⟩⟩,hp⟩

theorem globalEuler : globalEulerType.{u,v} := by
  intro n a M _ S m ι E _ _ _ B hm g o C hC
  let I := PositiveDomain g o
  let U : I → TopologicalSpace.Opens M := Sigma.fst
  let O (i : I) := frameDomainValue S (U i) (U i).isOpen
  let φ (i : I) := localEulerFormValue hm g o C hC i.2.val i.2.property
  have hc : ∀ p, ∃ i, p ∈ U i := positiveDomain_cover g o
  have compat (i j : I) (p : M) (hi : p ∈ U i) (hj : p ∈ U j) :
      ambientField (O i) (φ i) ⟨p,hi⟩ = ambientField (O j) (φ j) ⟨p,hj⟩ := by
    let W := U i ⊓ U j
    let p' : W := ⟨p,hi,hj⟩
    let li : (W : Set M) ⊆ U i := fun _ h => h.1
    let lj : (W : Set M) ⊆ U j := fun _ h => h.2
    let R := frameDomainValue S (W : Set M) W.isOpen
    have hi' := congrFun (ambientField_inclus (S := S) W.isOpen (U i).isOpen li (φ i)) p'
    have hj' := congrFun (ambientField_inclus (S := S) W.isOpen (U j).isOpen lj (φ j)) p'
    refine hi'.symm.trans (Eq.trans ?_ hj')
    apply congrArg (fun β => ambientField R β p')
    rw [localEuler_restrict W.isOpen (U i).isOpen li hm g o C hC i.2.val i.2.property,
      localEuler_restrict W.isOpen (U j).isOpen lj hm g o C hC j.2.val j.2.property]
    exact localEuler_same_domain hm g o C hC _ _ _ _
  obtain ⟨ω,hω,hu⟩ := glue_forms U O hc φ compat
  have hlocal (i : I) : exteriorDerivativeValue (O i).manifold (2*m) (φ i) = 0 :=
    localClosed _ (_root_.Geo0702.Euler.Pfaffian.connectionMatrix_skew g o C hC _ i.2.property)
  refine ⟨ω, ⟨?_, pullback_closed U O hc ω (fun i => ?_)⟩, ?_⟩
  · intro V hV e he
    exact hω ⟨⟨V,hV⟩,⟨e,he⟩⟩
  · exact (congrArg (exteriorDerivativeValue (O i).manifold (2*m)) (hω i)).trans (hlocal i)
  · intro ω' hω'
    exact hu ω' (fun i => hω'.1 (U i) (U i).isOpen i.2.val i.2.property)

end Geo0702.Euler.EulerGlobalAssembly
