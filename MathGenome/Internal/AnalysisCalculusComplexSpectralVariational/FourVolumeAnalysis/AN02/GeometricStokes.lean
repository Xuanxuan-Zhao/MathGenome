import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.GeometricStokes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.WeightedStokes
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FiniteGeometricUnionIntegral
import MathGenome.Internal.MultivariableAnalysis.D04.C06.MeasureBridge

noncomputable section
namespace FourVolumeAnalysis.AN02.GeometricStokes
open Specs.FourVolumeAnalysis.AN02.GeometricStokes
open Filter Topology Function
open Set MeasureTheory
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model
open Specs.FourVolumeAnalysis.AN02.WeightedStokes

variable {d k n : ℕ} {O : Set (E n)}
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open D04.GeometricUnion (compact_parameter_seams_contentZero manifold_patch_expansion
  manifold_patch_value cell_interior_orientation cell_frontier_seams finite_seams
  append_seams_carrier geometric_union_integral_eq_sum compatible_regular_refl)
set_option maxHeartbeats 800000

private theorem local_null (P : Patch k O) (s : AmbientSeams k n)
    (x : E k) (hx : x ∈ P.domain) (hi : Injective (fderiv ℝ P.map x)) :
    ∃ U : Set (E k), IsOpen U ∧ x ∈ U ∧
      D04.NullCovers.Null (U ∩ P.map ⁻¹' s.carrier) := by
  have hkn : k ≤ n := by
    simpa only [finrank_euclideanSpace_fin] using
      (LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ P.map x).toLinearMap) hi)
  let V := P.domain ∩ (fderiv ℝ P.map) ⁻¹' {L : E k →L[ℝ] E n | Injective L}
  have hv : IsOpen V :=
    (P.regular.continuousOn_fderiv_of_isOpen P.open_domain le_rfl).isOpen_inter_preimage
      P.open_domain ContinuousLinearMap.isOpen_injective
  have hxv : x ∈ V := ⟨hx,hi⟩
  have hr : ManifoldRegularity 1 := ⟨le_rfl,by simp⟩
  have he : FullRankLocalExtension 1 V P.map :=
    (D04.open_fullRankLocalExtension_iff V P.map hv).mpr
      ⟨P.regular.mono inter_subset_left, fun _ h => h.2⟩
  obtain ⟨a,W,g,X,Y,q,H⟩ := D04.local_graph_and_ambient_inverse V P.map x false hr hkn
    (by simp) ⟨V,hv,by simp [Specs.D04.C14.EmbeddedManifoldCharts.Model.parameterSpace]⟩
    he hxv
  obtain ⟨r,hr',hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hv.inter H.inverse.1).mem_nhds (show x ∈ V ∩ X from ⟨hxv,H.inverse.2.2.1⟩))
  have hn := compact_parameter_seams_contentZero (Metric.closedBall x r) P.map hkn
    (isCompact_closedBall _ _) (P.regular.continuousOn.mono (fun _ h => (hb h).1.1))
    (H.inverse_left.injOn.mono hb)
    (fun _ h => ⟨V,P.map,hv,(hb h).1,fun _ _ => rfl,P.regular.mono inter_subset_left,
      fun _ hy => hy.2⟩) s
  exact ⟨Metric.ball x r,Metric.isOpen_ball,Metric.mem_ball_self hr',
    D04.NullCovers.null_mono (T := Metric.closedBall x r ∩ P.map ⁻¹' s.carrier) (fun _ h => ⟨Metric.ball_subset_closedBall h.1,h.2⟩)
      (D04.NullCovers.contentZero_null hn.2)⟩

private theorem regular_null (P : Patch k O) (s : AmbientSeams k n) :
    volume {x | x ∈ P.region ∧ P.map x ∈ s.carrier ∧ Injective (fderiv ℝ P.map x)} = 0 := by
  let S := {x | x ∈ P.region ∧ P.map x ∈ s.carrier ∧ Injective (fderiv ℝ P.map x)}
  choose U ho hu hn using fun x : S =>
    local_null P s x.val (P.contains (subset_closure x.property.1)) x.property.2.2
  obtain ⟨C,hC,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    U ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  let := hC.to_subtype
  apply D04.MeasureBridge.null_measure_zero
  refine D04.NullCovers.null_mono (T := ⋃ i : C, U i.val ∩ P.map ⁻¹' s.carrier) ?_
    (D04.NullCovers.null_iUnion_countable _ (fun i => hn i.val))
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨hc,hxU⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hc⟩,hxU,hx.2.1⟩

theorem patch_deletion : patch_deletionType := by
  intro k n O P s w η hw hη
  let f := weightedCoefficient P w η
  have he : (P.region \ P.map ⁻¹' s.carrier).indicator f =ᵐ[volume] P.region.indicator f := by
    have ha : ∀ᵐ x ∂volume, ¬ (x ∈ P.region ∧ P.map x ∈ s.carrier ∧ Injective (fderiv ℝ P.map x)) := by
      rw [ae_iff]
      simpa only [not_not] using regular_null P s
    filter_upwards [ha] with x hx
    by_cases hr : x ∈ P.region
    · by_cases hs : P.map x ∈ s.carrier
      · have hi : ¬ Injective (fderiv ℝ P.map x) := fun h => hx ⟨hr,hs,h⟩
        have hz : f x = 0 := by
          apply mul_eq_zero_of_right
          apply (η (P.map x)).map_linearDependent
          exact fun hl => hi (LinearMap.injective_of_linearIndependent
            (f := (fderiv ℝ P.map x).toLinearMap) (standardBasis k).span_eq hl)
        simp [hr,hs,hz]
      · simp [hr,hs]
    · simp [hr]
  obtain ⟨_,hi,hv⟩ := D04.MeasureBridge.region_bridge (fun x : P.region => f x)
    (D04.GeometricPatches.weighted_integrable P η hη w hw)
  rw [D04.MeasureBridge.zeroExtension_restrict f] at hi hv
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hv.symm⟩

private theorem restrict_piece (P : Piece d O) (s : AmbientSeams (d+1) n)
    (ω : FormField n d) (h : IsCrForm (some 1) O ω)
    (v : ℝ) (hv : HasBulkIntegral P ω v) :
    OnComplement P s.carrier (exteriorDerivative ω) v := by
  have hη := D04.exteriorDerivative_continuous O ω h
  obtain ⟨body,m,F,hF⟩ := P
  cases body with
  | inl c =>
    obtain ⟨Q,hr,hm,hq⟩ := D04.GeometricPatches.cell_patch_exists c
    have he := ((patch_deletion Q s (fun _ => 1) _ continuousOn_const hη).2.trans
      (hq _ hη)).trans hv.2
    unfold cut weightedCoefficient Specs.D04.C15.FiniteGeometricPatchIntegrals.Model.coefficient at he
    simp only [hr,hm,one_mul] at he
    exact he
  | inr M =>
    refine ⟨hv.2.2.1, ?_⟩
    intro Q
    obtain ⟨L,_⟩ := manifold_patch_expansion M.orientation h.1 M.subset_domain _ hη Q
    refine ⟨⟨L⟩, ?_⟩
    intro C
    refine Eq.trans ?_ ((manifold_patch_value M.orientation _ hη Q C).symm.trans
      (hv.2.2.2 Q).2)
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((Q.sign i).val * ·) (patch_deletion (C i).patch s (Q.weight i) _
      (Q.partition.1 i).continuous.continuousOn hη).2

theorem endpoints : endpointsType := by
  intro n O B ω
  exact Finset.sum_congr rfl (fun i _ => FaceExpansion.point_face (B.face i) ω)

theorem geometric : geometricType := by
  intro d n A B D s hw hs ho ω h
  constructor
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx.1
    refine ⟨j,⟨hj,?_⟩,fun i hi => by
      by_contra hn
      exact hx.2 (ho i j hn ⟨hi.1,hj⟩)⟩
    have hsingle := hs j
    generalize A.piece j = P at hj hsingle ⊢
    obtain ⟨body,m,F,hF⟩ := P
    cases body with
    | inr M => exact True.intro
    | inl c =>
      obtain ⟨u,hu,he⟩ := hj
      change InjOn (cellExtension c) (cube (d+1) \ cellExtension c ⁻¹' s.carrier) at hsingle
      refine ⟨u,⟨hu,he⟩,?_⟩
      rintro v ⟨hv,hve⟩
      exact hsingle ⟨hv,by simpa only [mem_preimage,hve] using hx.2⟩
        ⟨hu,by simpa only [mem_preimage,he] using hx.2⟩ (hve.trans he.symm)
  · obtain ⟨I,hi,hu,hb⟩ := WeightedStokes.unweighted D hw ω h
    refine ⟨I,fun j => ⟨hi j,restrict_piece _ s ω h _ (hi j)⟩,hu,hb,fun z => hb.trans ?_⟩
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg ((B.face t).sign.val * ·) (patch_deletion (B.face t).patch z
      (fun _ => 1) ω continuousOn_const (D04.LocalStokes.form_C0 _ _ h)).2.symm

open Specs.D04.C14.OrientationsAndChartSigns.Model

/-- Additional regularity for the D04 all-decompositions comparison only. -/
def RegularBody (P : Piece d O) : Prop :=
  Sum.elim (fun c => InjOn (cellExtension c) (cube (d+1)) ∧
    ∀ x ∈ cube (d+1), Injective (fderiv ℝ (cellExtension c) x))
    (fun _ => True) P.body

private theorem represent (P : Piece d O) (s : AmbientSeams (d+1) n) (hr : RegularBody P) :
    ∃ (R : Set (E n)) (o : PositiveManifoldOrientation 1 (d+1) R)
      (p : PieceRepresentation (carrier P) R o O) (t : AmbientSeams (d+1) n),
      IsCompact (carrier P) ∧ R ⊆ carrier P ∧ carrier P \ R ⊆ t.carrier ∧
      ∀ ω v, HasBulkIntegral P ω v → p.HasIntegral (exteriorDerivative ω) v := by
  obtain ⟨body,m,F,hF⟩ := P
  cases body with
  | inr M =>
    exact ⟨M.carrier,M.orientation,.manifold rfl M.subset_domain,s,M.compact,Subset.rfl,
      fun _ h => False.elim (h.2 h.1),fun _ _ h Q => (h.2.2.2 Q).2⟩
  | inl c =>
    obtain ⟨hi,hder⟩ := hr
    have hzero : (0 : E (d+1)) ∈ cube (d+1) := by
      intro i
      simp [cubeBox]
    have hkn : d+1 ≤ n := by
      simpa only [finrank_euclideanSpace_fin] using
        (LinearMap.finrank_le_finrank_of_injective
          (f := (fderiv ℝ (cellExtension c) 0).toLinearMap) (hder 0 hzero))
    obtain ⟨C,o,_,hc,hm,_,_,hp⟩ := cell_interior_orientation c (Nat.succ_pos d) hkn hi
      (fun x hx => hder x (interior_subset hx))
    obtain ⟨t,ht⟩ := cell_frontier_seams c
    refine ⟨_,o,.cell c hi hder rfl rfl C hc hm hp,t,
      (D04.DiscontinuityCriterion.carrier_compact (cubeBox (d+1))).image_of_continuousOn
        ((D04.Cells.extension_C1 c).continuousOn.mono (extension_spec c).2.1),
      image_mono interior_subset,?_,fun _ _ h => h.2⟩
    rw [ht]
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨subset_closure hx,fun h => hn (mem_image_of_mem _ h)⟩,rfl⟩

/-- In the regular case the mixed oriented display also computes D04's
canonical value, independent of every compatible regular decomposition. -/
theorem regular_union {A : Family d n} (s : AmbientSeams (d+1) n)
    (hr : ∀ j, RegularBody (A.piece j))
    (ho : ∀ i j, i ≠ j → carrier (A.piece i) ∩ carrier (A.piece j) ⊆ s.carrier) :
    ∃ G : GeometricDecomposition (d+1) n A.domain,
      G.carrier = (⋃ j, carrier (A.piece j)) ∧
      ∀ (ω : FormField n d), IsCrForm (some 1) A.domain ω →
      ∀ I : Fin A.count → ℝ, (∀ j, HasBulkIntegral (A.piece j) ω (I j)) →
      geometricUnionIntegral G (exteriorDerivative ω) = ∑ j, I j := by
  choose R o p t hc hs ht hv using fun j => represent (A.piece j) s (hr j)
  obtain ⟨z,hz⟩ := finite_seams t
  let G : GeometricDecomposition (d+1) n A.domain :=
    { count := A.count
      piece := fun j => carrier (A.piece j)
      compact := hc
      regular := R
      subset := hs
      orientation := o
      seams := appendSeams s z
      singular := by
        intro j x hx
        rw [append_seams_carrier,hz]
        exact Or.inr (mem_iUnion.mpr ⟨j, ht j hx⟩)
      overlap := by
        intro i j hij x hx
        rw [append_seams_carrier]
        exact Or.inl (ho i j hij hx)
      representation := p }
  exact ⟨G,rfl,fun ω h I hi => geometric_union_integral_eq_sum G G
    (compatible_regular_refl G.toRegularDecomposition) _
    (D04.exteriorDerivative_continuous _ _ h) I (fun j => hv j ω _ (hi j))⟩

end FourVolumeAnalysis.AN02.GeometricStokes
