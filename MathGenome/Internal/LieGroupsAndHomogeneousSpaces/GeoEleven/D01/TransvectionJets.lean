import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TransvectionJets
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold

namespace GeoEleven.TransvectionJets

open Specs.GeoEleven.TransvectionJets Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.GlobalSymmetryDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.RiemannianDefs

open private symmetryJet isometry_pairing from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
open private global_isLocal transport_eq_of_parallel from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "Conn" => AffineConnectionValue (M := M) 𝓘(ℝ, E)
local notation "Metric" => RiemannianMetricData (M := M) 𝓘(ℝ, E)
local notation "TM" => TangentBundle 𝓘(ℝ, E) M
private abbrev time (r : ℝ) : (univ : Set ℝ) := ⟨r, mem_univ _⟩

/-- The manifold differential with its underlying model types exposed for first-jet comparisons. -/
private def differential (f : M → M) (x : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x

private theorem geodesic_smooth {C : Conn} {γ : ℝ → M}
    {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)} (hγ : IsGeodesicOnValue C γ V univ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ := by
  obtain ⟨F, hF, _, _, hsm, _⟩ := GeodesicBasic.family_exists C
  let w : TM := ⟨γ 0, V 0⟩
  let J : D13Unified.OpenTimeInterval := ⟨⟨univ, ⟨0, mem_univ _⟩, ordConnected_univ⟩, isOpen_univ⟩
  obtain ⟨hdom, he⟩ := (hF w).2.2.2 J (fun t => ⟨γ t, V t⟩) (mem_univ _) rfl hγ
  have hmap : MapsTo (fun t : ℝ => (t, w)) univ (SmoothManifolds.MaximalFlowData.flowDomain F) :=
    fun t ht => hdom ht
  apply contMDiffOn_univ.mp
  refine (hsm.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn hmap).congr ?_
  intro t ht
  exact (congrArg Bundle.TotalSpace.proj (he ht)).symm

theorem pointSymmetry_parallel : pointSymmetry_parallelType := by
  intro E M _ _ _ _ _ _ _ _ g C hC γ V hγ a s hs W hW r
  have hsm := (geodesic_smooth hγ).contMDiffOn (s := univ)
  have href (b : ℝ) : s.val (γ b) = γ (2 * a - b) :=
    SymmetricComplete.pointSymmetry_reverses hC isOpen_univ ordConnected_univ hγ
      (mem_univ a) hs (mem_univ b) (mem_univ _)
  refine ⟨href r, ?_⟩
  let η : ℝ → M := fun b => s.val (γ b)
  let Z : ℝ → E := fun b => differential (E := E) s.val (γ b) (W b)
  have hZ : ParallelAlongOnValue C η Z univ := by
    intro b hb
    change HasCovariantDerivativeWithinAtValue C (fun q => s.val (γ q))
      (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val (γ q) (W q)) univ b 0
    simpa only [map_zero] using GeodesicNaturality.localCurveDerivative hC hC isOpen_univ
      (global_isLocal s.val s.property) (fun _ _ => mem_univ _) hb (hW b hb)
  let φ : ℝ → ℝ := fun b => 2 * a - b
  have hφφ (b : ℝ) : φ (φ b) = b := by dsimp [φ]; ring
  have he : η ∘ φ = γ := funext fun b => (href (φ b)).trans (congrArg γ (hφφ b))
  have hcomp : ParallelAlongOnValue C (η ∘ φ) (fun b => Z (φ b)) univ := by
    intro b hb
    have hd : HasDerivAt φ (-1) b := (hasDerivAt_id b).const_sub (2 * a)
    simpa only [smul_zero] using GenomeCurveDerivative.reparam C
      (hZ (φ b) (mem_univ _)) hd.hasDerivWithinAt (fun _ _ => mem_univ _)
  rw [he] at hcomp
  have hcenter : Z (φ a) = -W a := by
    have hφa : φ a = a := by dsimp [φ]; ring
    have hd : differential (E := E) s.val (γ a) = -ContinuousLinearMap.id ℝ E := (symmetryJet hs).2
    simp only [hφa, Z, hd, neg_apply, ContinuousLinearMap.id_apply]
  let b := φ r
  have h₁ := transport_eq_of_parallel isOpen_univ ordConnected_univ hsm hcomp (time a) (time b)
  have h₂ := transport_eq_of_parallel isOpen_univ ordConnected_univ hsm hW (time a) (time b)
  obtain ⟨L, hL, _⟩ :=
    (ParallelTransport.transportLaws C γ univ isOpen_univ ordConnected_univ hsm).1 (time a) (time b)
  change _ = Z (φ b) at h₁
  rw [hφφ] at h₁
  change Specs.GeoEleven.ParallelTransport.transportValue C γ univ (time a) (time b)
    (Z (φ a)) = Z r at h₁
  change Specs.GeoEleven.ParallelTransport.transportValue C γ univ (time a) (time b)
    (W a) = W b at h₂
  rw [hcenter, ← hL, map_neg, hL, h₂] at h₁
  exact h₁.symm

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem differential_trans (f h : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (x : M) :
    differential (E := E) (f.trans h) x =
      (differential (E := E) h (f x)).comp (differential (E := E) f x) :=
  mfderiv_comp x (h.mdifferentiable (by simp) (f x)) (f.mdifferentiable (by simp) x)

private def composeIsometries {g : Metric} (f h : RiemannianIsometryValue g g) :
    RiemannianIsometryValue g g := ⟨f.val.trans h.val, by
  funext x
  ext u v
  change g.inner (h.val (f.val x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f.val.trans h.val) x u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f.val.trans h.val) x v) = g.inner x u v
  have happly (w : E) := congrArg (fun A : E →L[ℝ] E => A w)
    (differential_trans f.val h.val x)
  exact (congrArg₂ (fun (y z : E) => g.inner (h.val (f.val x)) y z)
    (happly u) (happly v)).trans
    ((isometry_pairing h (f.val x) _ _).trans (isometry_pairing f x u v))⟩

theorem transvectionJets : transvectionJetsType := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC s hs γ V hγ
  let τ (t : ℝ) := composeIsometries (s (γ 0)) (s (γ (t / 2)))
  have hsm := (geodesic_smooth hγ).contMDiffOn (s := univ)
  have href (a b : ℝ) : (s (γ a)).val (γ b) = γ (2 * a - b) :=
    SymmetricComplete.pointSymmetry_reverses hC isOpen_univ ordConnected_univ hγ
      (mem_univ a) (hs (γ a)) (mem_univ b) (mem_univ _)
  have htime (t r : ℝ) : 2 * (t / 2) - (2 * 0 - r) = r + t := by ring
  have hshift (t r : ℝ) : (τ t).val (γ r) = γ (r + t) := by
    change (s (γ (t / 2))).val ((s (γ 0)).val (γ r)) = _
    rw [href, href, htime]
  have htransport (t r : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ r)) :
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (τ t).val (γ r) v) =
        Specs.GeoEleven.ParallelTransport.transportValue C γ univ (time r) (time (r + t)) v := by
    obtain ⟨W, hW, hv, _⟩ :=
      ParallelTransport.existsUnique C γ univ isOpen_univ ordConnected_univ hsm (time r) v
    have hP := transport_eq_of_parallel isOpen_univ ordConnected_univ hsm hW (time r) (time (r + t))
    change W r = v at hv
    rw [← hv, hP]
    have h₀ := pointSymmetry_parallel hC hγ (hs (γ 0)) hW r
    have h₁ := pointSymmetry_parallel hC hγ (hs (γ (t / 2))) hW (2 * 0 - r)
    let A := (s (γ 0)).val
    let B := (s (γ (t / 2))).val
    have hA : differential (E := E) A (γ r) (W r) = -W (2 * 0 - r) := h₀.2
    have hB : differential (E := E) B (γ (2 * 0 - r)) (W (2 * 0 - r)) =
        -W (2 * (t / 2) - (2 * 0 - r)) := h₁.2
    have hbase : A (γ r) = γ (2 * 0 - r) := h₀.1
    change differential (E := E) (A.trans B) (γ r) (W r) = W (r + t)
    rw [differential_trans, ContinuousLinearMap.comp_apply, hA, hbase, map_neg, hB, neg_neg]
    exact congrArg (fun q : ℝ => (show E from W q)) (htime t r)
  refine ⟨τ, fun _ => rfl, hshift, htransport, ?_, ?_⟩
  · ext x
    change (s (γ (0 / 2))).val ((s (γ 0)).val x) = x
    rw [zero_div]
    exact SymmetricComplete.pointSymmetry_involutive (hs (γ 0)) x
  · intro t u
    let p := γ 0
    let f := composeIsometries (τ u) (τ t)
    have ht : (τ (t + u)).val p = f.val p := by
      change (τ (t + u)).val (γ 0) = (τ t).val ((τ u).val (γ 0))
      rw [hshift, hshift, hshift, add_comm t u, add_assoc]
    have hd : differential (E := E) (τ (t + u)).val p =
        differential (E := E) f.val p := by
      ext v
      let A := (τ u).val
      let B := (τ t).val
      let P (a b : ℝ) (w : E) : E :=
        Specs.GeoEleven.ParallelTransport.transportValue C γ univ (time a) (time b) w
      have hA : differential (E := E) A (γ 0) v = P 0 (0 + u) v := htransport u 0 v
      have hB (w : E) : differential (E := E) B (γ (0 + u)) w = P (0 + u) (0 + u + t) w :=
        htransport t (0 + u) w
      have hbase : A (γ 0) = γ (0 + u) := hshift u 0
      have hcomp : P (0 + u) (0 + u + t) (P 0 (0 + u) v) = P 0 (0 + u + t) v :=
        (ParallelTransport.transportLaws C γ univ isOpen_univ ordConnected_univ hsm).2.2
          (time 0) (time (0 + u)) (time (0 + u + t)) v
      change differential (E := E) (τ (t + u)).val (γ 0) v =
        differential (E := E) (A.trans B) (γ 0) v
      calc
        _ = P 0 (0 + (t + u)) v := htransport (t + u) 0 v
        _ = P 0 (0 + u + t) v := congrArg (fun b => P 0 b v) (by ring)
        _ = P (0 + u) (0 + u + t) (P 0 (0 + u) v) := hcomp.symm
        _ = differential (E := E) (A.trans B) (γ 0) v := by
          rw [differential_trans, ContinuousLinearMap.comp_apply, hA, hbase, hB]
    exact congrArg Subtype.val (IsometryRigidity.eqOfFirstJet g (τ (t + u)) f p ht hd)

end
end GeoEleven.TransvectionJets
