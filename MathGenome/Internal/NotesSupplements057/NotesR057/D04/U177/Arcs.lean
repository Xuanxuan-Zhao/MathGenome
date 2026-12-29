import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U177.Arcs
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Refine
import MathGenome.Internal.MultivariableAnalysis.D04.C12.ClassicalSurfaceStokes
import MathGenome.Internal.MultivariableAnalysis.D04.C06.ConditionalOrder
import MathGenome.Internal.MultivariableAnalysis.D04.C09.LineIntegrals
/-! R057-D04-177. Interval representatives of directed boundary work. -/
noncomputable section
open Set
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C06.DarbouxIntegral.Model (carrier intervalBox scalarPoint)
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C09.PathsLength.Model
open Specs.D04.C09.LineIntegrals.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

open Specs.NotesR057.D04.U177.Arcs
open SingleVariableAnalysis.Riemann
open scoped RealInnerProductSpace
namespace NotesR057.D04.U177.Arcs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {O : Set (E 3)} {a b : ℝ}

private lemma scalar_deriv (t : ℝ) : HasDerivAt scalarPoint (standardBasis 1 0) t := by
  have he : scalarPoint = fun x : ℝ => x • standardBasis 1 0 := by
    funext x
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    change x = x * standardBasis 1 0 i
    rw [show standardBasis 1 0 i = 1 from (D04.standardBasis_apply (0 : Fin 1) i).trans (if_pos hi),
      mul_one]
  rw [he]
  simpa using (hasDerivAt_id t).smul_const (standardBasis 1 0)

private lemma smooth (p : Patch 1 O) (hab : a ≤ b)
    (hr : p.region = carrier (intervalBox a b hab)) :
    C1Piece (p.map ∘ scalarPoint)
      (fun t => fderiv ℝ p.map (scalarPoint t) (standardBasis 1 0)) a b := by
  have hs : MapsTo scalarPoint (Icc a b) p.domain := by
    intro t ht
    apply p.contains
    apply subset_closure
    rw [hr]
    exact fun _ => ht
  constructor
  · exact ((p.regular.continuousOn_fderiv_of_isOpen p.open_domain le_rfl).clm_apply
      continuousOn_const).comp (fun t _ => (scalar_deriv t).continuousAt.continuousWithinAt) hs
  · intro t ht
    have hd := (p.regular.contDiffAt (p.open_domain.mem_nhds (hs ht))).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp_hasDerivAt t (scalar_deriv t)).hasDerivWithinAt

private lemma regular_alpha (F : E 3 → E 3) (ho : IsOpen O) (hf : CrOn 1 O F) :
    Specs.D04.C13.NormalizedFormsAndWedge.Model.IsCrForm (some 0) O (alpha F) :=
  D04.Dictionary.alpha_isCr 0 O F ho ((D04.crOn_iff_contDiffOn 1 O F ho).mp hf).continuousOn

private lemma scalar_value (F : E 3 → E 3) (ho : IsOpen O) (hf : CrOn 1 O F)
    (p : Patch 1 O) (w : E 3 → ℝ) (hw : ContinuousOn w O)
    (hab : a ≤ b) (hr : p.region = carrier (intervalBox a b hab)) :
    ∃ h : RealIntegrable (weightedCoefficient p w (alpha F) ∘ scalarPoint) a b,
      patchIntegral p w (alpha F) = realIntegral _ h := by
  let f := weightedCoefficient p w (alpha F)
  have hc : ContinuousOn f (carrier (intervalBox a b hab)) := by
    rw [← hr]
    exact (D04.GeometricPatches.weighted_continuous p _ (regular_alpha F ho hf) w hw).mono
      subset_closure
  have hi := D04.ExceptionalSets.integrable_continuous (by decide) _ f hc
  obtain ⟨hs, he⟩ := (D04.Darboux.scalar_integral f a b hab).2 hi
  refine ⟨hs, ?_⟩
  unfold patchIntegral
  rw [hr]
  exact (D04.ConditionalOrder.region_interval hab f hi).2.trans he

private lemma agree (F : E 3 → E 3) (p : Patch 1 O) (u w : E 3 → ℝ)
    (hab : a ≤ b) (hr : p.region = carrier (intervalBox a b hab))
    {l r : ℝ} (hlr : l < r) (sub : Icc l r ⊆ Icc a b)
    {g v : ℝ → E 3} (hv : C1Piece g v l r)
    (hg : EqOn g (p.map ∘ scalarPoint) (Icc l r)) (hu : EqOn u w (g '' Icc l r)) :
    EqOn (weightedCoefficient p u (alpha F) ∘ scalarPoint)
      (fun t => ⟪w (g t) • F (g t), v t⟫) (Icc l r) := by
  intro t ht
  have hd := ((smooth p hab hr).2 t (sub ht)).mono sub
  have he := hd.congr hg (hg ht)
  have huniq := uniqueDiffOn_Icc hlr t ht
  have ev := ((hv.2 t ht).derivWithin huniq).symm.trans (he.derivWithin huniq)
  have ew := hu (mem_image_of_mem g ht)
  simp only [Function.comp_apply, weightedCoefficient,
    real_inner_smul_left, ev, ← ew]
  rw [hg ht]
  rfl

theorem interval : intervalType := by
  intro O F ho hf p w hw a b hab hr
  have hc := smooth p hab hr
  let γ : IntervalPath 3 a b := ⟨hab, p.map ∘ scalarPoint,
    fun t ht => (hc.2 t ht).continuousWithinAt⟩
  refine ⟨D04.GeometricPatches.weighted_integrable p _ (regular_alpha F ho hf) w hw,
    γ, rfl, ?_, ?_⟩
  · obtain ⟨P⟩ := partition_exists hab
    refine ⟨⟨P, fun _ t => fderiv ℝ p.map (scalarPoint t) (standardBasis 1 0), ?_⟩⟩
    intro i
    exact ⟨hc.1.mono (cell_subset_interval P i), fun t ht =>
      (hc.2 t (cell_subset_interval P i ht)).mono (cell_subset_interval P i)⟩
  intro d
  obtain ⟨hi, he⟩ := scalar_value F ho hf p w hw hab hr
  choose h e using fun i : Fin d.partition.n => D04.C09.riemann_congr
    (hi.subinterval (graph_point_mem d.partition i.castSucc).1
      (d.partition.strictMono.monotone (Fin.castSucc_le_succ i))
      (graph_point_mem d.partition i.succ).2)
    (agree F p w w hab hr (d.partition.strictMono (Fin.castSucc_lt_succ (i := i)))
      (cell_subset_interval d.partition i) (d.smooth i) (fun _ _ => rfl) (fun _ _ => rfl))
  refine ⟨h, he.trans ((graph_sum_cell_integrals hi d.partition).symm.trans ?_)⟩
  exact Finset.sum_congr rfl fun i _ => (e i).symm

theorem pieces : piecesType := by
  intro O F ho hf a b γ d w hw p hp
  choose hi he using fun i : Fin d.partition.n =>
    scalar_value F ho hf (p i).patch (p i).weight (p i).continuous
      (d.partition.strictMono (Fin.castSucc_lt_succ (i := i))).le (hp i).1
  choose h e using fun i : Fin d.partition.n => D04.C09.riemann_congr (hi i)
    (agree F (p i).patch (p i).weight w
      (d.partition.strictMono (Fin.castSucc_lt_succ (i := i))).le (hp i).1
      (d.partition.strictMono (Fin.castSucc_lt_succ (i := i))) (Subset.refl _)
      (d.smooth i) (hp i).2.1 (hp i).2.2)
  refine ⟨h, ?_⟩
  exact Finset.sum_congr rfl fun i _ => (he i).trans (e i).symm

theorem refined : refinedType := by
  intro O F ho hf a b γ d w hw m P L z hp hz ι _ R hr
  obtain ⟨h, he⟩ := pieces F ho hf d w hw (fun i => (L i).weighted) hp
  refine ⟨h, ?_⟩
  rw [← U173.Refine.invariant _ (regular_alpha F ho hf) hr, ← he]
  simp only [chain, map_sum, D04.GeometricPatches.chain_integral_single, hz, Finset.smul_sum]

end NotesR057.D04.U177.Arcs
