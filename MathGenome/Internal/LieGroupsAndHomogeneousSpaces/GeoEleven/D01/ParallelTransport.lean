import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelTransport
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeCurveDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0104
import Batteries.Tactic.OpenPrivate

open Set Filter Bundle
open scoped ContDiff Manifold Topology
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.CurveData P202.ConnectionData P202.ParallelData
open Specs.GeoEleven.ParallelTransport Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
  Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent

namespace GeoEleven.ParallelTransport
set_option maxHeartbeats 900000

open private GeoEleven.LeviCivitaBasic.comparison from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic

noncomputable section

abbrev transport : transportType := @transportValue
abbrev piecewiseTransport : piecewiseTransportType := @piecewiseTransportValue

private theorem continuousOn_partition {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    {m : ℕ} (node : Fin (m + 1) → ℝ) (hmono : Monotone node)
    (h : ∀ i : Fin m, ContinuousOn f (Icc (node i.castSucc) (node i.succ))) :
    ContinuousOn f (Icc (node 0) (node (Fin.last m))) := by
  induction m with
  | zero =>
    change ContinuousOn f (Icc (node 0) (node 0))
    simp
  | succ m ih =>
    let q : Fin (m + 1) → ℝ := fun i => node i.castSucc
    have hq : Monotone q := fun i j hij => hmono hij
    have hp := ih q hq (fun i => by
      simpa only [q, Fin.succ_castSucc] using h i.castSucc)
    have h₁ : node 0 ≤ q (Fin.last m) := hmono (Fin.zero_le _)
    have h₂ : q (Fin.last m) ≤ node (Fin.last (m + 1)) := hmono (Fin.le_last _)
    have hlast : ContinuousOn f (Icc (q (Fin.last m)) (node (Fin.last (m + 1)))) :=
      h (Fin.last m)
    rw [← Icc_union_Icc_eq_Icc h₁ h₂]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).2 ⟨hp, hlast⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} {e : E ≃L[ℝ] Euclidean n}

local notation "MI" => 𝓘(ℝ, E)
local notation "Conn" => AffineConnectionValue (M := M) MI
local notation "VField" => SmoothVectorFieldValue (M := M) MI
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

omit [T2Space M] [SecondCountableTopology M] [IsManifold MI ∞ M] [FiniteDimensional ℝ E] in
private theorem fiberComparison_unique (L K : FiberComparison E S)
    (hL : ∀ p, Evaluates p (L p)) (hK : ∀ p, Evaluates p (K p)) : L = K := by
  funext p
  ext v : 1
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  obtain ⟨r, hr⟩ : ∃ r : M → ℝ, Germ.ofFun r = u.val := Quotient.exists_rep u.val
  exact (hL p v u r hr).trans (hK p v u r hr).symm

omit [T2Space M] [SecondCountableTopology M] in
private theorem parallelField_of_equation (D : Connection (tangentBundle S))
    {a b : ℝ} (c : PiecewiseC1Curve S a b) (W : ∀ t : ℝ, TS S (c t))
    (hW : ∀ i : Fin c.pieces, c.node i.castSucc < c.node i.succ →
      ∀ t ∈ Icc (c.node i.castSucc) (c.node i.succ),
        P202.CurveConnectionData.HasCovariantDerivativeWithinAt D c W
          (Icc (c.node i.castSucc) (c.node i.succ)) t 0) :
    ParallelField D c W := by
  let J := fun i : Fin c.pieces => Icc (c.node i.castSucc) (c.node i.succ)
  have hc (i : Fin c.pieces) : ContinuousOn (c : ℝ → M) (J i) :=
    c.continuousOn.mono (Icc_subset_Icc
      (P202.Geometry.PiecewiseCurves.node_mem c i.castSucc).1
      (P202.Geometry.PiecewiseCurves.node_mem c i.succ).2)
  have hpiece (i : Fin c.pieces) : ContinuousOn
      (fun t => (⟨c t, W t⟩ : Bundle.TotalSpace (Euclidean n) (TS S))) (J i) := by
    rcases (c.monotone_node (Fin.castSucc_le_succ i)).lt_or_eq with hi | hi
    · intro t ht
      obtain ⟨w, hw, U, hU, F, hp, v', hv', _⟩ := hW i hi t ht
      exact P202.Geometry.ParallelTransport.field_continuousWithinAt_of_coefficients
        F hp hw.1 hv'.continuousWithinAt
    · apply Set.Subsingleton.continuousOn
      dsimp [J]
      rw [hi, Icc_self]
      exact subsingleton_singleton
  refine ⟨?_, ?_, hW⟩
  · simpa only [c.first_node, c.last_node] using
      continuousOn_partition c.node c.monotone_node hpiece
  · intro i
    rcases (c.monotone_node (Fin.castSucc_le_succ i)).lt_or_eq with hi | hi
    · exact P202.Geometry.ParallelTransport.c1FieldOn_of_parallel_equation D hi
        (c.regular i) (hc i) (hpiece i) (hW i hi)
    · apply P202.Geometry.ParallelTransport.c1FieldOn_subsingleton
      rw [hi, Icc_self]
      exact subsingleton_singleton

theorem piecewiseComparison : piecewiseComparisonType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS
  obtain ⟨L, F, D, m, hL, hF, hD, hm, hLC, _⟩ := GeoEleven.LeviCivitaBasic.comparison e S hS
  obtain ⟨K, G, A, hK, hG, hA, _, hder, _⟩ := GenomeCurveDerivative.comparison e S hS
  have hKL := fiberComparison_unique K L hK hL
  subst K
  have hGF : G = F := by
    ext X p : 2
    exact (hG X p).trans (hF X p).symm
  subst G
  have hAD (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) : A C = D C := by
    have hc : (A C).cov = (D C).cov := by
      apply LinearMap.ext
      intro X
      apply LinearMap.ext
      intro Y
      obtain ⟨U, rfl⟩ := F.surjective X
      obtain ⟨V, rfl⟩ := F.surjective Y
      exact (hA C U V).symm.trans (hD C U V)
    revert hc
    cases A C
    cases D C
    intro hc
    cases hc
    rfl
  refine ⟨L, D, m, hL, hm, fun g C h => ((hLC g C).mp h).2, ?_⟩
  intro C a b c
  have heq (V : ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (c t)) :
      PiecewiseParallel C c V ↔ ParallelField (D C) c (fun t => L (c t) (V t)) := by
    have hh (i : Fin c.pieces) (hi : c.node i.castSucc < c.node i.succ)
        (t : ℝ) (ht : t ∈ Icc (c.node i.castSucc) (c.node i.succ)) :=
      hder C c V _ t 0 ht (uniqueDiffOn_Icc hi t ht)
    have hEq i hi t ht := hh i hi t ht
    simp only [hAD C, map_zero] at hEq
    exact ⟨fun h => parallelField_of_equation (D C) c _ (fun i hi t ht =>
      (hEq i hi t ht).mp (h i hi t ht)), fun h i hi t ht =>
      (hEq i hi t ht).mpr (h.2.2 i hi t ht)⟩
  refine ⟨heq, ?_⟩
  intro s t v
  obtain ⟨f, hf, hfs, hu⟩ := Geo0701.C0104.parallel_exists_unique (D C) c s (L (c s) v)
  let V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (c r) := fun r => (L (c r)).symm (f r)
  have hV : PiecewiseParallel C c V := (heq V).mpr (by simpa only [V, LinearEquiv.apply_symm_apply])
  have hVs : V s = v := by simp only [V, hfs, LinearEquiv.symm_apply_apply]
  unfold piecewiseTransportValue
  rw [dite_eq_left ⟨V, hV, hVs⟩]
  let hEx : ∃ V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (c r),
      PiecewiseParallel C c V ∧ V s = v := ⟨V, hV, hVs⟩
  have hs := Classical.choose_spec hEx
  exact (hu _ ((heq _).mp hs.1) (congrArg (L (c s)) hs.2) t t.property).trans
    (hu _ (Geo0701.C0104.selectedField_parallel (D C) c s (L (c s) v)).1
      (Geo0701.C0104.selectedField_parallel (D C) c s (L (c s) v)).2 t t.property).symm

theorem piecewiseExistsUnique : piecewiseExistsUniqueType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS C a b c s v
  obtain ⟨L, D, _, _, _, _, h⟩ := piecewiseComparison hS
  obtain ⟨f, hf, hfs, hu⟩ := Geo0701.C0104.parallel_exists_unique (D C) c s (L (c s) v)
  let V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (c r) := fun r => (L (c r)).symm (f r)
  have hV : PiecewiseParallel C c V := ((h C c).1 V).mpr (by
    simpa only [V, LinearEquiv.apply_symm_apply])
  refine ⟨V, hV, by simp only [V, hfs, LinearEquiv.symm_apply_apply], ?_⟩
  intro W hW hWs t ht
  apply (L (c t)).injective
  simpa only [V, LinearEquiv.apply_symm_apply] using
    hu _ (((h C c).1 W).mp hW) (congrArg (L (c s)) hWs) t ht

theorem piecewiseLaws : piecewiseLawsType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS C a b c
  obtain ⟨L, D, _, _, _, _, h⟩ := piecewiseComparison hS
  have hP := (h C c).2
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    obtain ⟨Q, hQ, hQi⟩ := P202.Geometry.ParallelTransport.transport_equiv (D C) c s t
    refine ⟨((L (c s)).trans Q).trans (L (c t)).symm, ?_, ?_⟩
    · intro v
      apply (L (c t)).injective
      simp [hQ, hP]
    · intro v
      apply (L (c s)).injective
      simp [hQi, hP]
  · intro s v
    apply (L (c s)).injective
    rw [hP]
    exact P202.Geometry.ParallelTransport.transport_refl (D C) c s _
  · intro s t q v
    apply (L (c q)).injective
    rw [hP, hP, hP]
    exact Geo0701.C0104.transport_comp (D C) c s t q _

theorem piecewiseIsometry : piecewiseIsometryType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS g C hC a b c s t v w
  obtain ⟨L, D, m, _, hm, hmetric, h⟩ := piecewiseComparison hS
  rw [← hm g (c t), ← hm g (c s), (h C c).2, (h C c).2]
  exact Geo0701.C0104.transport_isometry (D C) (m g) (hmetric g C hC) c s t _ _


private abbrev compactPiece (hS : Matches e S) {γ : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (hγ : ContMDiffOn 𝓘(ℝ) MI ∞ γ J) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ J) : PiecewiseC1Curve S a b where
  ordered := hab
  toFun := γ
  continuousOn := hγ.continuousOn.mono hsub
  pieces := 1
  node i := if i = 0 then a else b
  monotone_node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  first_node := rfl
  last_node := rfl
  regular := by
    intro i
    fin_cases i
    change CoordinateC1On S γ (Icc a b)
    intro t ht
    let d := chartAt E (γ t)
    have hd : d ∈ IsManifold.maximalAtlas MI ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp : γ t ∈ d.source := mem_chart_source _ _
    refine ⟨chart e d, by rw [hS]; exact ⟨d, hd, rfl⟩, hp, fun z => e (d (γ z)), ?_, rfl, ?_⟩
    · have h := (contMDiffAt_of_mem_maximalAtlas hd hp).comp t
          ((hγ t (hsub ht)).contMDiffAt (hJ.mem_nhds (hsub ht)))
      exact (e.contDiff.contDiffAt.comp t h.contDiffAt).of_le (by simp)
    · exact EventuallyEq.rfl

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem compactPiece_parallel (hS : Matches e S) {C : Conn} {γ : ℝ → M}
    {V : ∀ t : ℝ, TangentSpace MI (γ t)} {J : Set ℝ} (hJ : IsOpen J)
    (hγ : ContMDiffOn 𝓘(ℝ) MI ∞ γ J) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    PiecewiseParallel C (compactPiece hS hJ hγ hab hsub) V ↔
      (a < b → ParallelAlongOnValue C γ V (Icc a b)) := by
  constructor
  · intro h
    exact h 0
  · intro h i
    fin_cases i
    exact h

private theorem compactIVP (hS : Matches e S) (C : Conn) {γ : ℝ → M}
    {J : Set ℝ} (hJ : IsOpen J) (hγ : ContMDiffOn 𝓘(ℝ) MI ∞ γ J)
    {a b s : ℝ} (hs : s ∈ Icc a b) (hsub : Icc a b ⊆ J) (v : TangentSpace MI (γ s)) :
    ∃ V : ∀ t : ℝ, TangentSpace MI (γ t),
      (a < b → ParallelAlongOnValue C γ V (Icc a b)) ∧ V s = v ∧
      ∀ W : ∀ t : ℝ, TangentSpace MI (γ t),
        (a < b → ParallelAlongOnValue C γ W (Icc a b)) → W s = v →
        ∀ t ∈ Icc a b, W t = V t := by
  let hab := hs.1.trans hs.2
  let c := compactPiece hS hJ hγ hab hsub
  obtain ⟨V, hV, hv, hu⟩ := piecewiseExistsUnique hS C c ⟨s, hs⟩ v
  exact ⟨V, (compactPiece_parallel hS hJ hγ hab hsub).mp hV, hv,
    fun W hW => hu W ((compactPiece_parallel hS hJ hγ hab hsub).mpr hW)⟩

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem covariant_congr {C : Conn} {γ : ℝ → M}
    {V W : ∀ t : ℝ, TangentSpace MI (γ t)} {J : Set ℝ} {t : ℝ}
    (heq : ∀ r ∈ J, V r = W r) (ht : t ∈ J)
    (h : HasCovariantDerivativeWithinAtValue C γ V J t 0) :
    HasCovariantDerivativeWithinAtValue C γ W J t 0 := by
  obtain ⟨w, hw, U, b, hb, hU, hp, dv, hdv, hh⟩ := h
  refine ⟨w, hw, U, b, hb, hU, hp, dv, fun i => ?_, by rw [← heq t ht]; exact hh⟩
  exact (hdv i).congr (fun r hr => by rw [heq r hr]) (by rw [heq t ht])

theorem existsUnique : Specs.GeoEleven.ParallelTransport.existsUniqueType := by
  intro E M _ _ _ _ _ _ _ _ C γ J hJ hOrd hγ s v
  classical
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  have hInit (r : J) : (s : ℝ) ∈ Icc (min s.val r.val) (max s.val r.val) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hSub (r : J) : Icc (min s.val r.val) (max s.val r.val) ⊆ J :=
    hOrd.uIcc_subset s.property r.property
  let localField := fun r : J => Classical.choose
    (compactIVP hS C hJ hγ (hInit r) (hSub r) v)
  have hlocal (r : J) := Classical.choose_spec (compactIVP hS C hJ hγ (hInit r) (hSub r) v)
  let V : ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (γ t) :=
    fun t => if ht : t ∈ J then localField ⟨t, ht⟩ t else 0
  have hV (r : J) : V r = localField r r := by simp [V, r.property]
  have hVs : V s = v := (hV s).trans (hlocal s).2.1
  have agree {a b : ℝ} (hsub : Icc a b ⊆ J) (hs : s.val ∈ Icc a b)
      (W : ∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (γ t))
      (hW : a < b → ParallelAlongOnValue C γ W (Icc a b)) (hWs : W s = v)
      (r : ℝ) (hr : r ∈ Icc a b) : W r = V r := by
    let z : J := ⟨r, hsub hr⟩
    have hz : r ∈ Icc (min s.val z.val) (max s.val z.val) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    have hsz : Icc (min s.val z.val) (max s.val z.val) ⊆ Icc a b :=
      Icc_subset_Icc (le_min hs.1 hr.1) (max_le hs.2 hr.2)
    change W r = V z
    rw [hV z]
    exact (hlocal z).2.2 W (fun hlt q hq => GenomeCurveDerivative.restrict C hsz
      (hW ((hsz ⟨le_rfl, hlt.le⟩).1.trans_lt
        (hlt.trans_le (hsz ⟨hlt.le, le_rfl⟩).2)) q (hsz hq))) hWs r hz
  refine ⟨V, ?_, hVs, ?_⟩
  · intro t ht
    obtain ⟨l, q, ⟨hl, hq⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds ht)
    let a := min s.val ((l + t) / 2)
    let b := max s.val ((t + q) / 2)
    have ha : a < t := (min_le_right _ _).trans_lt (by linarith)
    have hb : t < b := (by linarith : t < (t + q) / 2).trans_le (le_max_right _ _)
    have hI : Icc a b ⊆ J := hOrd.out
      (min_rec' (fun z => z ∈ J) s.property (hsub ⟨by linarith, by linarith⟩))
      (max_rec' (fun z => z ∈ J) s.property (hsub ⟨by linarith, by linarith⟩))
    have hs : s.val ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨W, hW, hWs, _⟩ := compactIVP hS C hJ hγ hs hI v
    apply (GenomeCurveDerivative.openDomain C (hJ.mem_nhds ht)).mpr
    apply (GenomeCurveDerivative.openDomain C (Icc_mem_nhds ha hb)).mp
    exact covariant_congr (agree hI hs W hW hWs) ⟨ha.le, hb.le⟩
      (hW (ha.trans hb) t ⟨ha.le, hb.le⟩)
  · intro W hW hWs t ht
    let r : J := ⟨t, ht⟩
    exact agree (hSub r) (hInit r) W (fun _ q hq =>
      GenomeCurveDerivative.restrict C (hSub r) (hW q (hSub r hq))) hWs t
        ⟨min_le_right _ _, le_max_right _ _⟩

private theorem piecewiseTransport_realizes (hS : Matches e S) (C : Conn)
    {a b : ℝ} (c : PiecewiseC1Curve S a b) (s t : Icc a b)
    (V : ∀ r : ℝ, TangentSpace MI (c r)) (hV : PiecewiseParallel C c V) :
    piecewiseTransportValue C c s t (V s) = V t := by
  classical
  have hex : ∃ W, PiecewiseParallel C c W ∧ W s = V s := ⟨V, hV, rfl⟩
  obtain ⟨W, _, _, huniq⟩ := piecewiseExistsUnique hS C c s (V s)
  unfold piecewiseTransportValue
  rw [dite_eq_left hex]
  have h := Classical.choose_spec hex
  exact (huniq _ h.1 h.2 t t.property).trans (huniq V hV rfl t t.property).symm

theorem compactRestriction : compactRestrictionType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS C a b c J hJ hOrd hγ hsub s t v
  classical
  let s' : J := ⟨s, hsub s.property⟩
  let t' : J := ⟨t, hsub t.property⟩
  obtain ⟨V, hV, hv, hu⟩ := existsUnique C c J hJ hOrd hγ s' v
  have hex : ∃ W, ParallelAlongOnValue C c W J ∧ W s' = v := ⟨V, hV, hv⟩
  have hsol := Classical.choose_spec hex
  change transportValue C c J s' t' v = _
  unfold transportValue
  rw [dite_eq_left hex, hu _ hsol.1 hsol.2 t t'.property, ← hv]
  symm
  apply piecewiseTransport_realizes hS
  intro i hi r hr
  have hiab : Icc (c.node i.castSucc) (c.node i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (P202.Geometry.PiecewiseCurves.node_mem c i.castSucc).1
      (P202.Geometry.PiecewiseCurves.node_mem c i.succ).2
  exact GenomeCurveDerivative.restrict C (hiab.trans hsub) (hV r (hsub (hiab hr)))

theorem piecewiseAdvance : piecewiseAdvanceType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS C a b c i s r t v
  obtain ⟨V, hV, hv, _⟩ := piecewiseExistsUnique hS C c s v
  rw [← hv, piecewiseTransport_realizes hS C c s (segmentTime c i r) V hV,
    piecewiseTransport_realizes hS C c s (segmentTime c i t) V hV]
  apply piecewiseTransport_realizes hS
  intro j
  fin_cases j
  exact hV i

private theorem open_transport_compact (hS : Matches e S) (C : Conn) {γ : ℝ → M}
    {J : Set ℝ} (hJ : IsOpen J) (hOrd : OrdConnected J) (hγ : ContMDiffOn 𝓘(ℝ) MI ∞ γ J)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (s t : Icc a b) (v : TangentSpace MI (γ s)) :
    transportValue C γ J ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩ v =
      piecewiseTransportValue C (compactPiece hS hJ hγ hab hsub) s t v :=
  compactRestriction hS C (compactPiece hS hJ hγ hab hsub) J hJ hOrd hγ hsub s t v

theorem transportLaws : transportLawsType := by
  intro E M _ _ _ _ _ _ _ _ C γ J hJ hOrd hγ
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    have hs : s.val ∈ Icc (min s.val t.val) (max s.val t.val) :=
      ⟨min_le_left _ _, le_max_left _ _⟩
    have ht : t.val ∈ Icc (min s.val t.val) (max s.val t.val) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    have hsub := hOrd.uIcc_subset s.property t.property
    let hab := hs.1.trans hs.2
    let c := compactPiece hS hJ hγ hab hsub
    obtain ⟨L, hL, hLi⟩ := (piecewiseLaws hS C c).1 ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨L, fun v => (hL v).trans (open_transport_compact hS C hJ hOrd hγ hab hsub
      ⟨s, hs⟩ ⟨t, ht⟩ v).symm, fun v => (hLi v).trans (open_transport_compact
      hS C hJ hOrd hγ hab hsub ⟨t, ht⟩ ⟨s, hs⟩ v).symm⟩
  · intro s v
    have hsub : Icc s.val s.val ⊆ J := hOrd.out s.property s.property
    let c := compactPiece hS hJ hγ le_rfl hsub
    rw [open_transport_compact hS C hJ hOrd hγ le_rfl hsub
      (⟨s, le_rfl, le_rfl⟩ : Icc s.val s.val) ⟨s, le_rfl, le_rfl⟩ v]
    exact (piecewiseLaws hS C c).2.1 ⟨s, le_rfl, le_rfl⟩ v
  · intro s t q v
    let a := min (min s.val t.val) q.val
    let b := max (max s.val t.val) q.val
    have hs : s.val ∈ Icc a b := ⟨(min_le_left _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_left _ _)⟩
    have ht : t.val ∈ Icc a b := ⟨(min_le_left _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
    have hq : q.val ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have hsub : Icc a b ⊆ J := hOrd.out
      (min_rec' (fun z => z ∈ J) (min_rec' (fun z => z ∈ J) s.property t.property) q.property)
      (max_rec' (fun z => z ∈ J) (max_rec' (fun z => z ∈ J) s.property t.property) q.property)
    let hab := hs.1.trans hs.2
    let c := compactPiece hS hJ hγ hab hsub
    rw [open_transport_compact hS C hJ hOrd hγ hab hsub ⟨s, hs⟩ ⟨t, ht⟩,
      open_transport_compact hS C hJ hOrd hγ hab hsub ⟨t, ht⟩ ⟨q, hq⟩,
      open_transport_compact hS C hJ hOrd hγ hab hsub ⟨s, hs⟩ ⟨q, hq⟩]
    exact (piecewiseLaws hS C c).2.2 ⟨s, hs⟩ ⟨t, ht⟩ ⟨q, hq⟩ v

theorem transportIsometry : transportIsometryType := by
  intro E M _ _ _ _ _ _ _ _ g C hC γ J hJ hOrd hγ s t v w
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  have hs : s.val ∈ Icc (min s.val t.val) (max s.val t.val) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t.val ∈ Icc (min s.val t.val) (max s.val t.val) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub := hOrd.uIcc_subset s.property t.property
  let hab := hs.1.trans hs.2
  let c := compactPiece hS hJ hγ hab hsub
  rw [open_transport_compact hS C hJ hOrd hγ hab hsub ⟨s, hs⟩ ⟨t, ht⟩,
    open_transport_compact hS C hJ hOrd hγ hab hsub ⟨s, hs⟩ ⟨t, ht⟩]
  exact piecewiseIsometry hS g C hC c ⟨s, hs⟩ ⟨t, ht⟩ v w


open private transportFrame transportCoeff transportDerivative genomeFrameFormula
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeCurveDerivative

private theorem frameEquation (C : Conn)
    {γ : ℝ → M} {V : ∀ t : ℝ, TangentSpace MI (γ t)} {J : Set ℝ}
    (hJ : IsOpen J) (hγ : ContMDiffOn 𝓘(ℝ) MI ∞ γ J) (hV : ParallelAlongOnValue C γ V J)
    {U : Set M} (b : Fin (Module.finrank ℝ E) → VField) (hU : IsOpen U)
    (hb : IsSmoothTangentFrameOnValue b U) :
    ∀ t ∈ J ∩ γ ⁻¹' U, ∀ i,
      HasDerivAt (fun r => hb.coeff i (γ r) (V r))
        (-∑ j, hb.coeff j (γ t) (V t) *
          ∑ k, hb.coeff k (γ t) (mfderiv 𝓘(ℝ) MI γ t ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1)) *
            hb.coeff i (γ t) (C.cov (b k) (b j) (γ t))) t := by
  classical
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  obtain ⟨L, F, A, hL, hF, hcov, hvel, hder, _⟩ := GenomeCurveDerivative.comparison e S hS
  let B := transportFrame L F hF hb hU
  intro t ht i
  have hc := (hγ t ht.1).contMDiffAt (hJ.mem_nhds ht.1)
  let w : TangentSpace MI (γ t) := mfderiv 𝓘(ℝ) MI γ t ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1)
  have hw : HasCurveVelocityWithinAtValue γ univ t w :=
    ⟨mfderiv 𝓘(ℝ) MI γ t, (hc.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt, rfl⟩
  have hvg := (hvel γ univ t w (mem_univ _)).mp hw
  have hd := (hder C γ V univ t 0 (mem_univ _) uniqueDiffWithinAt_univ).mp
    ((GenomeCurveDerivative.openDomain C (hJ.mem_nhds ht.1)).mp (hV t ht.1))
  rw [map_zero] at hd
  obtain ⟨dv, hdv⟩ := P202.Geometry.CurveCovariantDerivative.exists_coefficients_deriv
    (A C) (mem_univ _) hd B ht.2
  have hzero : frameDerivativeValue C hb w (V t) dv = 0 := by
    apply (L (γ t)).injective
    rw [transportDerivative L F hF hb hU C (A C) (hcov C) V t ht.2 w dv, map_zero]
    exact (genomeFrameFormula hU (mem_univ _) uniqueDiffWithinAt_univ (A C) B ht.2 hvg hdv hd).symm
  have hδ (j : Fin (Module.finrank ℝ E)) : hb.coeff i (γ t) (b j (γ t)) =
      if j = i then 1 else 0 := by
    change hb.coeff i (γ t) ((fun x => b j x) (γ t)) = _
    rw [IsLocalFrameOn.coeff_apply_of_mem hb ht.2]
    rw [← hb.toBasisAt_coe ht.2 j, Module.Basis.repr_self, Finsupp.single_apply]
  have heq := congrArg (hb.coeff i (γ t)) hzero
  simp only [frameDerivativeValue, map_zero, map_sum, map_add, map_smul, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum, hδ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at heq
  have hdv' := ((hasDerivWithinAt_pi.mp hdv) i).congr_of_eventuallyEq_of_mem
    (transportCoeff L F hF hb hU (V := V) hvg.1 ht.2 i).symm (mem_univ t)
  rw [hasDerivWithinAt_univ] at hdv'
  convert hdv' using 1
  simpa only [w, Finset.mul_sum] using (eq_neg_of_add_eq_zero_left heq).symm

private theorem smoothLinearEquation {ι : Type*} [Fintype ι] {U : Set ℝ} (hU : IsOpen U)
    (A : ι → ι → ℝ → ℝ) (u : ι → ℝ → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) U)
    (hu : ∀ t ∈ U, ∀ i, HasDerivAt (u i) (-∑ j, u j t * A i j t) t) :
    ∀ i, ContDiffOn ℝ ∞ (u i) U := by
  suffices ∀ k : ℕ, ∀ i, ContDiffOn ℝ k (u i) U by
    exact fun i => contDiffOn_infty.mpr fun k => this k i
  intro k
  induction k with
  | zero =>
    intro i
    exact contDiffOn_zero.mpr fun t ht => (hu t ht i).continuousAt.continuousWithinAt
  | succ k ih =>
    intro i
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hu t ht i).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hs : ContDiffOn ℝ k (fun t => -∑ j, u j t * A i j t) U :=
      (ContDiffOn.sum fun j _ => (ih j).mul ((hA i j).of_le (by simp))).neg
    exact hs.congr fun t ht => (hu t ht i).deriv

theorem smooth : smoothType := by
  intro E M _ _ _ _ _ _ _ _ C γ J V hJ hγ hV t ht
  classical
  let T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)
  let basis := Module.finBasis ℝ E
  obtain ⟨cutoff⟩ := (inferInstance : Nonempty (SmoothBumpFunction 𝓘(ℝ, E) (γ t)))
  have hsupp : tsupport (⇑cutoff) ⊆ T.baseSet := by
    simpa [T] using cutoff.tsupport_subset_chartAt_source
  have htT : γ t ∈ T.baseSet := by simp [T]
  obtain ⟨U, hUsub, hU, htU⟩ := eventually_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 (γ t), y ∈ T.baseSet from T.open_baseSet.mem_nhds htT).and
      cutoff.eventuallyEq_one)
  let b (i : Fin (Module.finrank ℝ E)) : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) :=
    ⟨fun y => cutoff y • T.localFrame basis i y,
      cutoff.contMDiff.contMDiffOn.smul_section_of_tsupport T.open_baseSet hsupp
        (T.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) ∞ basis i)⟩
  let hframe := T.isLocalFrameOn_localFrame_baseSet (n := ∞) 𝓘(ℝ, E) basis
  have hb : IsSmoothTangentFrameOnValue b U :=
    (hframe.mono (fun y hy => (hUsub y hy).1)).congr (fun i y hy => by
      change T.localFrame basis i y = cutoff y • T.localFrame basis i y
      simp [(hUsub y hy).2])
  have hcoeff (p : M) (hp : p ∈ U) (v : TangentSpace 𝓘(ℝ, E) p) (i : Fin (Module.finrank ℝ E)) :
      hb.coeff i p v = basis.repr (T (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M)).2 i := by
    have hB : hb.toBasisAt hp = (T.isLocalFrameOn_localFrame_baseSet (n := 1)
        𝓘(ℝ, E) basis).toBasisAt (hUsub p hp).1 := by
      ext j
      simp only [IsLocalFrameOn.toBasisAt_coe]
      change cutoff p • T.localFrame basis j p = _
      simp [(hUsub p hp).2]
    change hb.coeff i p v = _
    rw [IsLocalFrameOn.coeff, dite_eq_left hp]
    change (hb.toBasisAt hp).repr v i = _
    rw [hB]
    simpa only [Bundle.Trivialization.localFrameCoeff, IsLocalFrameOn.coeff,
      dite_eq_left (hUsub p hp).1, Module.Basis.coord_apply] using
      (T.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, E)) (s := fun _ => v)
        (b := basis) (hUsub p hp).1 (i := i))
  let W := J ∩ γ ⁻¹' U
  have hW : IsOpen W := hγ.continuousOn.isOpen_inter_preimage hJ hU
  have htW : t ∈ W := ⟨ht, htU⟩
  let velocity (r : ℝ) : TangentSpace 𝓘(ℝ, E) (γ r) := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ r ((tangentSpaceCastModel 𝓘(ℝ) r).symm 1)
  have hVel (r : ℝ) (hr : r ∈ J) : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => (⟨γ z, velocity z⟩ : TangentBundle 𝓘(ℝ, E) M)) r := by
    have hone : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun z : ℝ => (⟨z, (tangentSpaceCastModel 𝓘(ℝ) z).symm 1⟩ : TangentBundle 𝓘(ℝ) ℝ)) := by
      apply contMDiff_vectorSpace_iff_contDiff.mpr
      exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)))
    have hd := (hγ r hr).contMDiffAt (hJ.mem_nhds hr)
    exact (hd.contMDiffAt_tangentMap (X := ⟨r, (tangentSpaceCastModel 𝓘(ℝ) r).symm 1⟩) (m := ∞) (by simp)).comp r hone.contMDiffAt
  let u (i : Fin (Module.finrank ℝ E)) (r : ℝ) := hb.coeff i (γ r) (V r)
  let A (i j : Fin (Module.finrank ℝ E)) (r : ℝ) :=
    ∑ k, hb.coeff k (γ r) (velocity r) * hb.coeff i (γ r) (C.cov (b k) (b j) (γ r))
  have hsmooth (Y : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (γ r))
      (hY : ∀ r ∈ W, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun z => (⟨γ z, Y z⟩ : TangentBundle 𝓘(ℝ, E) M)) r) (i : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun r => hb.coeff i (γ r) (Y r)) W := by
    intro r hr
    have hbase := (hUsub (γ r) hr.2).1
    have hg := ((T.contMDiffAt_iff (T.mem_source.mpr hbase)).mp (hY r hr)).2
    have hcoord := ((basis.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp r
      hg.contDiffAt).contDiffWithinAt (s := W)
    exact hcoord.congr (fun z hz => hcoeff (γ z) hz.2 (Y z) i) (hcoeff (γ r) hr.2 (Y r) i)
  have hA i j : ContDiffOn ℝ ∞ (A i j) W := by
    apply ContDiffOn.sum
    intro k _
    refine (hsmooth velocity (fun r hr => hVel r hr.1) k).mul (hsmooth _ ?_ i)
    intro r hr
    exact (C.cov (b k) (b j)).contMDiff_toFun.contMDiffAt.comp r
      ((hγ r hr.1).contMDiffAt (hJ.mem_nhds hr.1))
  have hUcoeff : ∀ i, ContDiffOn ℝ ∞ (u i) W :=
    smoothLinearEquation hW A u hA (frameEquation C hJ hγ hV b hU hb)
  apply ContMDiffAt.contMDiffWithinAt
  apply (T.contMDiffAt_iff (T.mem_source.mpr htT)).mpr
  refine ⟨(hγ t ht).contMDiffAt (hJ.mem_nhds ht), ?_⟩
  apply ContDiffAt.contMDiffAt
  have hcoords : ContDiffOn ℝ ∞
      (fun r => (T (⟨γ r, V r⟩ : TangentBundle 𝓘(ℝ, E) M)).2) W := by
    apply (basis.equivFun.toContinuousLinearEquiv.comp_contDiffOn_iff).mp
    apply contDiffOn_pi.mpr
    intro i
    exact (hUcoeff i).congr (fun r hr => (hcoeff (γ r) hr.2 (V r) i).symm)
  exact hcoords.contDiffAt (hW.mem_nhds htW)

end

end GeoEleven.ParallelTransport
