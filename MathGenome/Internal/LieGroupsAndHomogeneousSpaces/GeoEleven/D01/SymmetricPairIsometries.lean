import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricEigenspaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalSymmetryDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricPairIsometries
import Batteries.Tactic.OpenPrivate

open Function
open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace GeoEleven

open Specs.GeoEleven.SymmetricPairIsometries

open private directions_le_cosetDifferential_ker from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
open private differential_involutive mem_eigenspace_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricEigenspaces

section Coset

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {H : Subgroup G} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F (G ⧸ H)]

local notation "Q" => G ⧸ H
local notation "GI" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)

private theorem cosetSymmetry_derivative (σ : G ≃* G)
    (hinv : Involutive σ) (hσ : ContMDiff GI GI ∞ σ)
    (hlo : Specs.GeoEleven.SymmetricEigenspaces.ContainsFixedIdentityComponent σ H)
    (hhi : H ≤ SymmetricEigenspaces.fixedSubgroup σ)
    (hp : SmoothSubmersion GI J π) {s : Q → Q} (hs : ContMDiff J J ∞ s)
    (hsπ : s ∘ π = π ∘ σ) (w : TangentSpace J o) :
    (show F from mfderiv J J s o w) = -w := by
  obtain ⟨hclosed, hpositive⟩ := SymmetricEigenspaces.intermediate_closed_lieAlgebra σ hσ H hlo hhi
  let A := Specs.GeoEleven.ReductiveDefs.subgroupLieSubmoduleValue (E := E) H
  let d := groupHomDifferential (E := E) (F := E) σ.toMonoidHom
  let D := mfderiv GI J π (1 : G)
  have hker := directions_le_cosetDifferential_ker H hclosed hp.1 A
    (subgroupLieSubmodule_eq_directions (E := E) H hclosed)
  have hd := differential_involutive σ hinv hσ
  obtain ⟨v, rfl⟩ := hp.2 1 w
  have hplus : v + d v ∈ A := by
    change v + d v ∈ Specs.GeoEleven.ReductiveDefs.subgroupLieSubmoduleValue (E := E) H
    rw [hpositive, mem_eigenspace_iff, one_smul]
    change d (v + d v) = v + d v
    rw [map_add, hd v, add_comm]
  have hzero : D (v + d v) = 0 := LinearMap.mem_ker.mp (hker hplus)
  have hneg : D (d v) = -D v := by
    rw [map_add] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  have hc₁ := mfderiv_comp_apply_of_eq (I := GI) (I' := J) (I'' := J) (1 : G)
    (hs.mdifferentiableAt (by simp)) (hp.1.mdifferentiableAt (by simp)) rfl v
  have hc₂ := mfderiv_comp_apply_of_eq (I := GI) (I' := GI) (I'' := J) (1 : G)
    (hp.1.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp)) σ.map_one v
  rw [hsπ] at hc₁
  change (show F from mfderiv GI J (π ∘ σ) (1 : G) v) = mfderiv J J s o (D v) at hc₁
  have hdv : (show E from d v) = mfderiv GI GI σ (1 : G) v :=
    groupHomDifferential_apply (E := E) (F := E) σ.toMonoidHom v
  exact hc₁.symm.trans (hc₂.trans ((congrArg (fun u : E => D u) hdv.symm).trans hneg))

end Coset

section Metric

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "J" => 𝓘(ℝ, F)
local notation "d" => mfderiv J J

omit [IsManifold 𝓘(ℝ, F) ∞ M] in
private theorem derivative_leftInverse {f k : M → M}
    (hf : ContMDiff J J ∞ f) (hk : ContMDiff J J ∞ k)
    (hinv : LeftInverse k f) {x y : M} (hxy : f x = y) (v : TangentSpace J x) :
    (show F from d k y (d f x v)) = v := by
  have hc := mfderiv_comp_apply_of_eq x (hk.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) hxy v
  have hid : k ∘ f = id := funext hinv
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at hc
  exact hc.symm

private theorem preservesMetric_comp (g : RiemannianMetricData (M := M) J) {f k : M → M}
    (hf : ContMDiff J J ∞ f) (hk : ContMDiff J J ∞ k)
    (hfg : ∀ x v w, g.inner (f x) (d f x v) (d f x w) = g.inner x v w)
    (hkg : ∀ x v w, g.inner (k x) (d k x v) (d k x w) = g.inner x v w)
    (x : M) (v w : TangentSpace J x) :
    g.inner ((k ∘ f) x) (d (k ∘ f) x v) (d (k ∘ f) x w) = g.inner x v w := by
  rw [mfderiv_comp x (hk.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact (hkg (f x) (d f x v) (d f x w)).trans (hfg x v w)

omit [IsManifold 𝓘(ℝ, F) ∞ M] in
private theorem tangentMap_cast {f : M → M} {x : M} (hx : f x = x) :
    (show F →L[ℝ] F from
      cast (congrArg (fun y : M => TangentSpace J x →L[ℝ] TangentSpace J y) hx) (d f x)) =
        (show F →L[ℝ] F from d f x) := by
  have he : (congrArg (fun y : M => TangentSpace J x →L[ℝ] TangentSpace J y) hx :
      (F →L[ℝ] F) = (F →L[ℝ] F)) = rfl := Subsingleton.elim _ _
  exact congrArg (fun h : (F →L[ℝ] F) = (F →L[ℝ] F) => cast h (d f x)) he

end Metric

theorem symmetricPairIsometries : symmetricPairIsometriesType := by
  intro E G _ _ _ _ _ _ _ _ _ _ σ hinv hσ H hlo hhi F _ _ _ _ _ _ _ hp g hg a
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let Q := G ⧸ H
  let π : G → Q := QuotientGroup.mk
  let o : Q := π 1
  let L (b : G) : Q → Q := fun q => b • q
  let d (f : Q → Q) (q : Q) : F →L[ℝ] F := mfderiv J J f q
  let B (q : Q) : F →L[ℝ] F →L[ℝ] ℝ := g.inner q
  have hπ : Surjective π := QuotientGroup.mk_surjective
  have hL (b : G) : ContMDiff J J ∞ (L b) :=
    (cosetAction_smooth H hp).contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  have hLπ (b x : G) : L b (π x) = π (b * x) := rfl
  have hLo (b : G) : L b o = π b := by rw [hLπ, mul_one]
  have hLinverse (b : G) : LeftInverse (L b⁻¹) (L b) := by
    intro q
    simp only [L, smul_smul, inv_mul_cancel, one_smul]
  have hLright (b : G) : LeftInverse (L b) (L b⁻¹) := by
    simpa only [inv_inv] using hLinverse b⁻¹
  obtain ⟨s, ⟨hs, hcomp⟩, _⟩ := cosetDescend H hp (π ∘ σ) (hp.1.comp hσ) (by
    intro x y hxy
    apply (QuotientGroup.eq (s := H)).mpr
    have hm := (QuotientGroup.eq (s := H)).mp hxy
    change (σ x)⁻¹ * σ y ∈ H
    rw [← map_inv, ← map_mul]
    have hfix : σ (x⁻¹ * y) = x⁻¹ * y := hhi hm
    simpa only [hfix] using hm)
  have hsπ (x : G) : s (π x) = π (σ x) := congrFun hcomp x
  have hso : s o = o := by rw [hsπ, map_one]
  have hsinv : Involutive s := by
    intro q
    obtain ⟨x, rfl⟩ := hπ q
    rw [hsπ, hsπ, hinv x]
  have hds (w : F) : d s o w = -w :=
    cosetSymmetry_derivative σ hinv hσ hlo hhi hp hs hcomp w
  have hcomm (b : G) : s ∘ L b = L (σ b) ∘ s := by
    funext q
    obtain ⟨x, rfl⟩ := hπ q
    simp only [comp_apply, hLπ, hsπ, map_mul]
  have hsmetric (q : Q) (v w : F) :
      B (s q) (d s q v) (d s q w) = B q v w := by
    obtain ⟨b, rfl⟩ := hπ q
    let v₀ := d (L b⁻¹) (π b) v
    let w₀ := d (L b⁻¹) (π b) w
    have hback : L b⁻¹ (π b) = o := by rw [hLπ, inv_mul_cancel]
    have hv : d (L b) o v₀ = v :=
      derivative_leftInverse (hL b⁻¹) (hL b) (hLright b) hback v
    have hw : d (L b) o w₀ = w :=
      derivative_leftInverse (hL b⁻¹) (hL b) (hLright b) hback w
    have hchain (u : F) :
        d s (π b) (d (L b) o u) = d (L (σ b)) o (-u) := by
      have h₁ := mfderiv_comp_apply_of_eq o (hs.mdifferentiableAt (by simp))
        ((hL b).mdifferentiableAt (by simp)) (hLo b) u
      have h₂ := mfderiv_comp_apply_of_eq o ((hL (σ b)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) hso u
      rw [hcomm b] at h₁
      exact h₁.symm.trans (h₂.trans (congrArg (fun t : F => d (L (σ b)) o t) (hds u)))
    rw [← hv, ← hw, hchain, hchain, hsπ]
    have hleft := hg (σ b) o (-v₀) (-w₀)
    have hright := hg b o v₀ w₀
    change B (L (σ b) o) (d (L (σ b)) o (-v₀)) (d (L (σ b)) o (-w₀)) =
      B o (-v₀) (-w₀) at hleft
    change B (L b o) (d (L b) o v₀) (d (L b) o w₀) = B o v₀ w₀ at hright
    rw [hLo] at hleft hright
    rw [hleft, hright]
    simp only [map_neg, neg_apply, neg_neg]
  let t : Q → Q := L a ∘ (s ∘ L a⁻¹)
  have ht : ContMDiff J J ∞ t := (hL a).comp (hs.comp (hL a⁻¹))
  have htinv : Involutive t := by
    intro q
    change L a (s (L a⁻¹ (L a (s (L a⁻¹ q))))) = q
    rw [hLinverse a, hsinv, hLright a]
  have htπ (x : G) : t (π x) = π (a * σ (a⁻¹ * x)) := by
    simp only [t, comp_apply, hLπ, hsπ]
  let e : Diffeomorph J J Q Q ∞ :=
    ⟨⟨t, t, htinv, htinv⟩, ht, ht⟩
  have htmetric := preservesMetric_comp g (hs.comp (hL a⁻¹)) (hL a)
    (preservesMetric_comp g (hL a⁻¹) hs (hg a⁻¹) hsmetric) (hg a)
  have he : pullbackTangentForm e g.inner = g.inner := by
    funext q
    ext v w
    exact htmetric q v w
  have htfix : t (π a) = π a := by
    rw [htπ, inv_mul_cancel, map_one, mul_one]
  refine ⟨⟨e, he⟩, ⟨htfix, ?_⟩, htπ⟩
  refine (tangentMap_cast (f := t) htfix).trans ?_
  change d t (π a) = -ContinuousLinearMap.id ℝ F
  ext v
  change d t (π a) v = -v
  have hback : L a⁻¹ (π a) = o := by rw [hLπ, inv_mul_cancel]
  have hmid : (s ∘ L a⁻¹) (π a) = o := by rw [comp_apply, hback, hso]
  have h₁ := mfderiv_comp_apply_of_eq (π a) ((hL a).mdifferentiableAt (by simp))
    ((hs.comp (hL a⁻¹)).mdifferentiableAt (by simp)) hmid v
  have h₂ := mfderiv_comp_apply_of_eq (π a) (hs.mdifferentiableAt (by simp))
    ((hL a⁻¹).mdifferentiableAt (by simp)) hback v
  change d t (π a) v = d (L a) o (d (s ∘ L a⁻¹) (π a) v) at h₁
  change d (s ∘ L a⁻¹) (π a) v = d s o (d (L a⁻¹) (π a) v) at h₂
  have hc : d (L a) o (d (L a⁻¹) (π a) v) = v :=
    derivative_leftInverse (hL a⁻¹) (hL a) (hLright a) hback v
  rw [h₁, h₂, hds, map_neg, hc]

end GeoEleven
