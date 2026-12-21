import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SliceSphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.LocalPrincipal
import Mathlib.Analysis.Normed.Module.Connected
import Batteries.Tactic.OpenPrivate

open Function Set Topology
open scoped ContDiff Manifold Pointwise

namespace GeoEleven

open Specs.GeoEleven.LocalPrincipal Specs.GeoEleven.SliceSphere
open Specs.GeoEleven.SmoothActions Specs.GeoEleven.OrbitTypes

open private orbitProjection_eq_iff norm_radialBallPoint from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SliceSphere

private theorem connected_sphereQuotient {H X : Type*} [Group H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    (τ : H →* (X ≃ₗ[ℝ] X)) (hτ : ∀ h v, ‖τ h v‖ = ‖v‖)
    (hfix : ∀ v, (∀ h, τ h v = v) → v = 0) :
    letI := restrictedAction τ (Metric.sphere (0 : X) 1) (by intro h v; simp [hτ])
    ConnectedSpace (LeftOrbitSpace H (UnitSphere X)) := by
  letI := restrictedAction τ (Metric.sphere (0 : X) 1) (by intro h v; simp [hτ])
  by_cases hdim : 1 < Module.finrank ℝ X
  · letI : ConnectedSpace (UnitSphere X) :=
      isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hdim) 0 zero_le_one)
    infer_instance
  · have hd : Module.finrank ℝ X = 1 := by
      have := Module.finrank_pos (R := ℝ) (M := X)
      omega
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := X) (x := 0) (r := 1) |>.mpr zero_le_one
    let u : UnitSphere X := ⟨v, hv⟩
    have hn : ‖v‖ = 1 := by simpa using hv
    have hv₀ : v ≠ 0 := by
      intro hz
      simp [hz] at hn
    have hsign (w : X) (hw : ‖w‖ = 1) : w = v ∨ w = -v := by
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv₀).mp hd w
      have hc : |c| = |(1 : ℝ)| := by simpa [norm_smul, hn, Real.norm_eq_abs] using hw
      rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl <;> simp
    obtain ⟨h, hh⟩ : ∃ h, τ h v ≠ v := by
      by_contra! hh
      exact hv₀ (hfix v hh)
    have hneg : τ h v = -v := ((hsign _ ((hτ h v).trans hn))).resolve_left hh
    let q := leftOrbitProjectionValue (G := H) (M := UnitSphere X)
    have hsingle (z : LeftOrbitSpace H (UnitSphere X)) : z = q u := by
      obtain ⟨w, rfl⟩ := Quotient.exists_rep z
      change q w = q u
      rcases hsign w.val (by simpa using w.property) with hw | hw
      · exact congrArg q (Subtype.ext hw)
      · exact (orbitProjection_eq_iff w u).mpr ⟨h, Subtype.ext (hneg.trans hw.symm)⟩
    rw [connectedSpace_iff_univ, show (univ : Set (LeftOrbitSpace H (UnitSphere X))) =
      {q u} from eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun z _ => hsingle z⟩]
    exact isConnected_singleton

private theorem map_conj_subgroup {H G : Type*} [Group H] [Group G]
    (i : H →* G) (a : H) (J : Subgroup H) :
    MulAut.conj (i a) • J.map i = (MulAut.conj a • J).map i := by
  change (J.map i).map (MulAut.conj (i a)).toMonoidHom =
    (J.map (MulAut.conj a).toMonoidHom).map i
  rw [Subgroup.map_map, Subgroup.map_map]
  have eq : (MulAut.conj (i a)).toMonoidHom.comp i =
      i.comp (MulAut.conj a).toMonoidHom := by
    ext x
    simp [MulAut.conj_apply]
  rw [eq]

private theorem map_subconjugate {H G : Type*} [Group H] [Group G]
    (i : H →* G) {J K : Subgroup H} (h : subgroupSubconjugate J K) :
    subgroupSubconjugate (J.map i) (K.map i) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨i a, ?_⟩
  rw [map_conj_subgroup]
  exact Subgroup.map_mono ha

private theorem conjugate_map_iff {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {H : Subgroup G} {J K : Subgroup H}
    (hJ : IsCompact ((J.map H.subtype : Subgroup G) : Set G))
    (hJK : subgroupSubconjugate J K) :
    orbitTypeOfSubgroup (J.map H.subtype) = orbitTypeOfSubgroup (K.map H.subtype) ↔
      orbitTypeOfSubgroup J = orbitTypeOfSubgroup K := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hJK
    have hm := map_conj_subgroup H.subtype a J
    have hc : IsCompact ((MulAut.conj (a : G) • J.map H.subtype : Subgroup G) : Set G) := by
      change IsCompact ((J.map H.subtype).map (MulAut.conj (a : G)).toMonoidHom : Set G)
      rw [Subgroup.coe_map]
      letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
      exact hJ.image (by change Continuous (fun x : G => (a : G) * x * (a : G)⁻¹); fun_prop)
    have hin : MulAut.conj (a : G) • J.map H.subtype ≤ K.map H.subtype :=
      hm ▸ Subgroup.map_mono ha
    have ht : orbitTypeOfSubgroup (MulAut.conj (a : G) • J.map H.subtype) =
        orbitTypeOfSubgroup (K.map H.subtype) :=
      ((orbitTypeOfSubgroup_eq_iff _ _).mpr ⟨(a : G), rfl⟩).symm.trans h
    have he := eq_of_le_of_stabilizerConjugate (E := E) hc hin
      ((orbitTypeOfSubgroup_eq_iff _ _).mp ht)
    exact (orbitTypeOfSubgroup_eq_iff _ _).mpr
      ⟨a, Subgroup.map_injective H.subtype_injective (hm.symm.trans he)⟩
  · intro h
    obtain ⟨a, ha⟩ := (orbitTypeOfSubgroup_eq_iff _ _).mp h
    apply (orbitTypeOfSubgroup_eq_iff _ _).mpr
    refine ⟨a, ?_⟩
    exact (map_conj_subgroup H.subtype a J).trans (congrArg (Subgroup.map H.subtype) ha)

private theorem dense_positiveRadii {r : ℝ} (hr : 0 < r) :
    Dense {t : Radius r | 0 < t.val} := by
  apply (IsEmbedding.subtypeVal.isInducing.dense_iff).mpr
  intro t
  have h : Subtype.val '' {t : Radius r | 0 < t.val} = Ioo (0 : ℝ) r := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.property.2⟩
    · intro hx
      exact ⟨⟨x, hx.1.le, hx.2⟩, hx.1, rfl⟩
  rw [h, closure_Ioo hr.ne]
  exact ⟨t.property.1, t.property.2.le⟩

set_option maxHeartbeats 800000 in
/-- The local slice step of the principal orbit type induction. -/
theorem localPrincipal : localPrincipalType := by
  classical
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih hact hp q₀
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₀
  let H := leftStabilizerValue (G := G) x
  obtain ⟨A, cH, lH, hH, _, X, ng, ns, hfd, L, ρ, σ, b, _, _, _, hi, τ, hτ, hτval,
    _, _, R, δ, r, hr, hδR, hB, hD, K, cQ, o, s, ho, hs, hsSlice, hball,
    e, he, heformula, hex, hstab, hzero, hstrict, hfixed, hmoving⟩ :=
    SliceSphere.exists_sliceSphere hact hp x
  letI : ChartedSpace A H := cH
  letI : LieGroup 𝓘(ℝ, A) ∞ H := lH
  letI : CompactSpace H := hH
  letI : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  letI : NormedAddCommGroup X := ng
  letI : InnerProductSpace ℝ X := ns
  letI : FiniteDimensional ℝ X := hfd
  let P := fixedSpace σ
  let W := Pᗮ
  letI := restrictedAction τ (Metric.ball (0 : W) r) (by
    intro h w; simp [Metric.mem_ball, dist_zero_right, hτ])
  letI := restrictedAction τ (Metric.sphere (0 : W) 1) (by intro h w; simp [hτ])
  let U := range e
  let u₀ : OpenBall P r := ⟨0, by simpa using hr⟩
  have hU : IsOpen U := he.isOpen_range
  have hU₀ : leftOrbitProjectionValue (G := G) x ∈ U := hex
  letI : ConnectedSpace (OpenBall P r) :=
    isConnected_iff_connectedSpace.mp (Metric.isConnected_ball hr)
  have types (u : OpenBall P r) (w : OpenBall W r) :
      quotientOrbitTypeValue (e (u, leftOrbitProjectionValue (G := H) w)) =
        orbitTypeOfSubgroup ((leftStabilizerValue (G := H) w).map H.subtype) := by
    rw [heformula]
    change orbitTypeOfSubgroup (leftStabilizerValue (G := G) _) = _
    rw [hstab]
  have types_zero (u : OpenBall P r) (w : OpenBall W r) (hw : w.val = 0) :
      quotientOrbitTypeValue (e (u, leftOrbitProjectionValue (G := H) w)) =
        orbitTypeOfSubgroup H := by
    rw [heformula]
    change orbitTypeOfSubgroup (leftStabilizerValue (G := G) _) = _
    rw [hzero u w hw]
  by_cases hW : W = ⊥
  · have ht : ∀ q ∈ U, quotientOrbitTypeValue q = orbitTypeOfSubgroup H := by
      rintro _ ⟨⟨u, q⟩, rfl⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      exact types_zero u w (Subtype.ext (hW.le w.val.property))
    obtain ⟨d, _⟩ := hfixed hW
    have heq : U ∩ orbitTypeLocusValue (M := M) (orbitTypeOfSubgroup H) = U :=
      inter_eq_left.mpr ht
    refine ⟨U, orbitTypeOfSubgroup H, hU, hU₀, ⟨?_, ?_⟩, ?_⟩
    · rw [heq]
      exact ⟨_, hU₀⟩
    · intro q hq
      rw [ht q hq]
      exact (orbitTypeSubconjugate_iff _ _).mpr ⟨1, by simp⟩
    · rw [heq]
      letI : ConnectedSpace U := d.surjective.connectedSpace d.continuous
      exact ⟨hU, subset_closure, isConnected_iff_connectedSpace.mpr inferInstance⟩
  · letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    have noFixed (v : W) (hv : ∀ h, τ h v = v) : v = 0 := by
      have hmem : (v : X) ∈ P := fun h => (hτval h v).symm.trans (congrArg Subtype.val (hv h))
      exact Subtype.ext (inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal P _).mp v.property _ hmem))
    have hconn := connected_sphereQuotient τ hτ noFixed
    obtain ⟨hrad, hS, _, n, hn, hlt, hman, hsm, hprop, hrstab⟩ := hmoving hW
    letI := hn
    letI : IsManifold (𝓡 n) ∞ (UnitSphere W) := hman
    obtain ⟨a, ha, _, _, _, haOpen, haDense, haConn⟩ := ih
      (B := EuclideanSpace ℝ (Fin n)) (by simpa only [finrank_euclideanSpace_fin] using hlt)
      hsm hprop hconn
    let Y := LeftOrbitSpace H (UnitSphere W)
    let qb := leftOrbitProjectionValue (G := H) (M := OpenBall W r)
    let qs := leftOrbitProjectionValue (G := H) (M := UnitSphere W)
    let S : Set Y := orbitTypeLocusValue a
    obtain ⟨y, hy⟩ := ha.1
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    have hv : orbitTypeOfSubgroup (leftStabilizerValue (G := H) v) = a := hy.2
    let J := (leftStabilizerValue (G := H) v).map H.subtype
    let aG := orbitTypeOfSubgroup J
    let t₀ : PositiveRadius r := ⟨r / 2, by constructor <;> linarith⟩
    let tpos (t : PositiveRadius r) : Radius r := ⟨t.val, t.property.1.le, t.property.2⟩
    have hJ : IsCompact (J : Set G) := by
      change IsCompact (((leftStabilizerValue (G := H) v).map H.subtype : Subgroup G) : Set G)
      rw [← hrstab t₀ v, ← hstab u₀ (radialBallPoint (tpos t₀) v)]
      exact properLeftStabilizer_isCompact hp _
    have hJH : subgroupSubconjugate J H := by
      refine ⟨1, ?_⟩
      rw [map_one, one_smul]
      rintro _ ⟨h, _, rfl⟩
      exact h.property
    have hnJH : aG ≠ orbitTypeOfSubgroup H := by
      intro h
      have hw : (radialBallPoint (tpos t₀) v).val ≠ 0 := by
        intro h0
        have heq := norm_radialBallPoint (tpos t₀) v
        rw [h0, norm_zero] at heq
        exact t₀.property.1.ne' heq.symm
      apply (hstrict _ hw).2
      rw [hrstab t₀ v]
      exact (orbitTypeOfSubgroup_eq_iff _ _).mp h
    obtain ⟨_, c, _, hc, j, hj, _, hjc⟩ := hrad
    let f : OpenBall P r × (Radius r × Y) → LeftOrbitSpace G M :=
      fun p => e (p.1, c (radialPoint r p.2.1 p.2.2))
    let k : OpenBall P r × (PositiveRadius r × Y) → LeftOrbitSpace G M :=
      fun p => e (p.1, j p.2)
    have hf : Continuous f :=
      he.continuous.comp (continuous_fst.prodMk
        (c.continuous.comp (continuous_quotient_mk' (s := radialSetoid r Y) |>.comp continuous_snd)))
    have hk : IsOpenEmbedding k :=
      he.comp (IsOpenEmbedding.id.prodMap hj)
    have hfrange : range f = U := by
      refine subset_antisymm (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩) ?_
      rintro _ ⟨⟨u, q⟩, rfl⟩
      obtain ⟨p, hp⟩ := Quotient.exists_rep (c.symm q)
      exact ⟨(u, p), congrArg (fun z => e (u, c z)) hp |>.trans
        (congrArg (fun z => e (u, z)) (c.apply_symm_apply q))⟩
    have hkernel (u : OpenBall P r) (t : Radius r) (w : UnitSphere W) :
        orbitTypeSubconjugateValue aG (quotientOrbitTypeValue (f (u, t, qs w))) ∧
        (quotientOrbitTypeValue (f (u, t, qs w)) = aG ↔ 0 < t.val ∧ qs w ∈ S) := by
      have hform : f (u, t, qs w) = e (u, qb (radialBallPoint t w)) :=
        congrArg (fun z => e (u, z)) (hc t w)
      rw [hform]
      by_cases hz : t.val = 0
      · rw [types_zero u _ (by simp [radialBallPoint, hz])]
        exact ⟨(orbitTypeSubconjugate_iff _ _).mpr hJH, by simp [hz, Ne.symm hnJH]⟩
      · have ht : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm hz)
        let t' : PositiveRadius r := ⟨t.val, ht, t.property.2⟩
        have hsub : subgroupSubconjugate (leftStabilizerValue (G := H) v)
            (leftStabilizerValue (G := H) w) := by
          apply (orbitTypeSubconjugate_iff _ _).mp
          rw [hv]
          exact ha.2 (qs w) (mem_univ _)
        rw [types, show leftStabilizerValue (G := H) (radialBallPoint t w) =
          leftStabilizerValue (G := H) w from hrstab t' w]
        refine ⟨(orbitTypeSubconjugate_iff _ _).mpr (map_subconjugate H.subtype hsub), ?_⟩
        rw [eq_comm, conjugate_map_iff (E := E) hJ hsub, hv, and_iff_right ht]
        exact eq_comm
    let T : Set (OpenBall P r × (PositiveRadius r × Y)) := univ ×ˢ (univ ×ˢ S)
    have hkf (u : OpenBall P r) (t : PositiveRadius r) (y : Y) :
        k (u, t, y) = f (u, tpos t, y) := congrArg (fun z => e (u, z)) (hjc t y)
    have hloc : U ∩ orbitTypeLocusValue aG = k '' T := by
      ext q
      constructor
      · rintro ⟨hq, htype⟩
        rw [← hfrange] at hq
        obtain ⟨⟨u, t, y⟩, rfl⟩ := hq
        obtain ⟨w, rfl⟩ := Quotient.exists_rep y
        obtain ⟨ht, hw⟩ := (hkernel u t w).2.mp htype
        let t' : PositiveRadius r := ⟨t.val, ht, t.property.2⟩
        exact ⟨(u, t', qs w), ⟨mem_univ _, mem_univ _, hw⟩, hkf u t' (qs w)⟩
      · rintro ⟨⟨u, t, y⟩, hy, rfl⟩
        obtain ⟨w, rfl⟩ := Quotient.exists_rep y
        refine ⟨⟨(u, j (t, qs w)), rfl⟩, ?_⟩
        change quotientOrbitTypeValue (k (u, t, qs w)) = aG
        rw [hkf]
        exact (hkernel u (tpos t) w).2.mpr ⟨t.property.1, hy.2.2⟩
    have hOpen : IsOpen (k '' T) := hk.isOpenMap _ (isOpen_univ.prod (isOpen_univ.prod haOpen))
    letI : ConnectedSpace (PositiveRadius r) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo hr)
    have hConn : IsConnected (k '' T) :=
      (isConnected_univ.prod (isConnected_univ.prod haConn)).image _ hk.continuous.continuousOn
    let D : Set (OpenBall P r × (Radius r × Y)) :=
      univ ×ˢ ({t : Radius r | 0 < t.val} ×ˢ S)
    have hdense : Dense D := dense_univ.prod (dense_positiveRadii hr |>.prod haDense)
    have himage : f '' D ⊆ k '' T := by
      rintro _ ⟨⟨u, t, y⟩, ht, rfl⟩
      let t' : PositiveRadius r := ⟨t.val, ht.2.1, t.property.2⟩
      exact ⟨(u, t', y), ⟨mem_univ _, mem_univ _, ht.2.2⟩, hkf u t' y⟩
    refine ⟨U, aG, hU, hU₀, ⟨hloc.symm ▸ hConn.nonempty, ?_⟩, ?_⟩
    · intro q hq
      rw [← hfrange] at hq
      obtain ⟨⟨u, t, y⟩, rfl⟩ := hq
      obtain ⟨w, rfl⟩ := Quotient.exists_rep y
      exact (hkernel u t w).1
    · rw [hloc]
      refine ⟨hOpen, ?_, hConn⟩
      rw [← hfrange]
      rintro _ ⟨p, rfl⟩
      exact closure_mono himage (image_closure_subset_closure_image hf ⟨p, hdense p, rfl⟩)

end GeoEleven
