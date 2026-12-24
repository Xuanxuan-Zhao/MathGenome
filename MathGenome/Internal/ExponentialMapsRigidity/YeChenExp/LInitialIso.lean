import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInitialIso
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Metric Function D12Complex
open scoped Topology

namespace YeChenExp

private theorem locallyUniformly_of_holomorphicConvergesOn
    {l : Filter ℕ} {O : ℕ → Set ℂ} {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : HolomorphicConvergesOn l O D F f) :
    TendstoLocallyUniformlyOn F f l D :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact h.1.1).mpr
    fun _ hKD hK => (h.2.2 hK hKD).2

private theorem locallyUniformly_comp
    {l : Filter ℕ} {D E : Set ℂ} {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}
    (hD : IsOpen D) (hE : IsOpen E) (hf : ContinuousOn f E) (hg : ContinuousOn g D)
    (hm : MapsTo g D E)
    (hF : TendstoLocallyUniformlyOn F f l E) (hG : TendstoLocallyUniformlyOn G g l D) :
    TendstoLocallyUniformlyOn (fun n => F n ∘ G n) (f ∘ g) l D := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mpr
  intro K hKD hK
  have hI := hK.image_of_continuousOn (hg.mono hKD)
  obtain ⟨ρ, hρ, hρE⟩ := hI.exists_cthickening_subset_open hE (image_subset_iff.mpr (hm.mono hKD subset_rfl))
  let L := cthickening ρ (g '' K)
  have hL : IsCompact L := hI.cthickening
  have huF := (tendstoLocallyUniformlyOn_iff_forall_isCompact hE).mp hF L hρE hL
  have huG := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hG K hKD hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous (hf.mono hρE)) (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huF (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp huG (min ρ δ) (lt_min hρ hδ)] with n hnF hnG z hz
  have hzI : g z ∈ g '' K := mem_image_of_mem g hz
  have hclose := lt_min_iff.mp (hnG z hz)
  have hnL : G n z ∈ L := mem_cthickening_of_dist_le _ _ _ _ hzI (by
    rw [dist_comm]
    exact hclose.1.le)
  have hzL : g z ∈ L := self_subset_cthickening _ hzI
  change dist (f (g z)) (F n (G n z)) < ε
  calc
    dist (f (g z)) (F n (G n z)) ≤
        dist (f (g z)) (f (G n z)) + dist (f (G n z)) (F n (G n z)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (huc _ hzL _ hnL hclose.2) (hnF _ hnL)
    _ = ε := add_halves ε

private theorem rescaledIterate_sub_comp_right {c U r s j} (hr : IsScale U r)
    (hj : ∀ᶠ n in freeFilter U, j n ≤ s n) :
    ∀ᶠ n in freeFilter U, rescaledIterate c r s n =
      rescaledIterate c r j n ∘ rescaledIterate c r (fun k => s k - j k) n := by
  filter_upwards [hj] with n hn
  have heq : j n + (s n - j n) = s n := by omega
  funext z
  simpa only [rescaledIterate, heq] using
    congrFun (rescaledIterate_add c r j (fun k => s k - j k) n (hr.1 n).ne') z

/-- Compact inverse branches transfer the identity convergence and give the
complementary limit on the image of a univalent initial limit. -/
private theorem initialLimit_on_image
    {c U r s a j} {H : ℂ → ℂ} (hr : IsScale U r)
    (hj : ∀ᶠ n in freeFilter U, j n ≤ s n)
    (hH : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (returnComponent c U r s a)
      (rescaledIterate c r j) H)
    (hInj : InjOn H (returnComponent c U r s a)) :
    let A := returnComponent c U r s a
    MapsTo H A (identityConvergenceSet c U r s) ∧
      ∃ g, BiholomorphicPair A (H '' A) H g ∧
        TendstoLocallyUniformlyOn (rescaledIterate c r (fun n => s n - j n)) g
          (freeFilter U) (H '' A) := by
  let A := returnComponent c U r s a
  let I := H '' A
  let F := rescaledIterate c r j
  let S := rescaledIterate c r s
  let R := rescaledIterate c r (fun n => s n - j n)
  let l := freeFilter U
  have : l.NeBot := U.1.neBot
  obtain ⟨V, g, J, _, _, hpair, happ, hJ, _⟩ :=
    inverseOnCompacta l (fun _ => univ) A F H hH hInj
  have hA : IsOpen A := hH.1.1
  have hI : IsOpen I := hpair.2.1.1
  have hg : ContinuousOn g I := fun z hz => (hpair.2.1.2 z hz).continuousAt.continuousWithinAt
  have hcontH : ContinuousOn H A := fun z hz => (hH.1.2 z hz).continuousAt.continuousWithinAt
  have hm : MapsTo g I A := hpair.2.2.2.1
  have hs : TendstoLocallyUniformlyOn S id l A :=
    (tendsto_identityConvergenceSet c U r s).mono (connectedComponentIn_subset _ _)
  have hsJ : TendstoLocallyUniformlyOn (fun n => S n ∘ J n) g l I := by
    simpa only [id_comp] using locallyUniformly_comp hI hA continuousOn_id hg hm hs
      (locallyUniformly_of_holomorphicConvergesOn hJ)
  have hR : TendstoLocallyUniformlyOn R g l I := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hI).mpr
    intro K hKI hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hI).mp hsJ K hKI hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, (hJ.2.2 hK hKI).1,
      happ, rescaledIterate_sub_comp c U r j s hr hj] with n hn hKn hp heq z hz
    have hright := hp.2.2.2.2.2 (hKn hz)
    have he : S n (J n z) = R n z := by
      change rescaledIterate c r s n (J n z) = R n z
      rw [heq]
      change R n (F n (J n z)) = R n z
      rw [hright]
    simpa only [comp_apply, he] using hn z hz
  have hFR := locallyUniformly_comp hI hA hcontH hg hm
    (locallyUniformly_of_holomorphicConvergesOn hH) hR
  have hRet : TendstoLocallyUniformlyOn S id l I := by
    apply TendstoLocallyUniformlyOn.congr_right
      (hFR.congr_inseparable (G := S) ?_) (fun z hz => hpair.2.2.2.2.2 hz)
    filter_upwards [rescaledIterate_sub_comp_right hr hj] with n hn z _
    exact Inseparable.of_eq ((congrFun hn z).symm)
  refine ⟨?_, g, hpair, hR⟩
  intro x hx
  have hmem : H x ∈ I := mem_image_of_mem H hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hI _ hmem
  exact mem_sUnion_of_mem (mem_ball_self hδ)
    ⟨H x, δ, hδ, rfl, hRet.mono hsub⟩


private theorem mapsTo_returnComponent
    {c U r s a} {H : ℂ → ℂ}
    (ha : a ∈ identityConvergenceSet c U r s)
    (hm : MapsTo H (returnComponent c U r s a) (identityConvergenceSet c U r s))
    (hH : ContinuousOn H (returnComponent c U r s a)) :
    MapsTo H (returnComponent c U r s a) (returnComponent c U r s (H a)) := by
  have hpre : IsPreconnected (H '' returnComponent c U r s a) :=
    isPreconnected_connectedComponentIn.image H hH
  exact (mapsTo_image H _).mono subset_rfl
    (hpre.subset_connectedComponentIn (mem_image_of_mem H (mem_connectedComponentIn ha))
      (image_subset_iff.mpr hm))

open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

section
attribute [local instance] sphereMetric

private theorem sphericalCompact_tendsto_at
    {U : FreeUltrafilter} {D : Set ℂ} {F : ℕ → ℂ → ℂ} {P : ℂ → Sphere}
    (hP : SphericalCompactConvergesOn (freeFilter U) (fun _ => univ) D (fun n => sphereFinite ∘ F n) P)
    {z : ℂ} (hz : z ∈ D) :
    Tendsto (fun n => sphereFinite (F n z)) (freeFilter U) (𝓝 (P z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (hP {z} isCompact_singleton (singleton_subset_iff.mpr hz)).2 ε hε
  filter_upwards [he] with n hn
  rw [dist_comm, sphere_dist]
  exact hn z (mem_singleton z)

end

/-- A univalent limit on one return component is a biholomorphism onto the
component containing its marked image. The complementary time converges to the
inverse throughout that target component. -/
theorem initialIterate_biholomorphic :
    Specs.YeChenExp.LInitialIso.initialIterate_biholomorphic_type := by
  intro c U r s a j H hc hr hs ha hj A hH hInj
  let C := returnComponent c U r s (H a)
  let k : ℕ → ℕ := fun n => s n - j n
  let R := rescaledIterate c r k
  let l := freeFilter U
  have : l.NeBot := U.1.neBot
  have haA : a ∈ A := mem_connectedComponentIn ha
  obtain ⟨hm, g, hpair, hR⟩ := initialLimit_on_image hr hj hH hInj
  have hb := hm haA
  refine ⟨hb, ?_⟩
  have hcontH : ContinuousOn H A := fun z hz => (hH.1.2 z hz).continuousAt.continuousWithinAt
  have hmC : MapsTo H A C := mapsTo_returnComponent ha hm hcontH
  have hIC : H '' A ⊆ C := image_subset_iff.mpr hmC
  have hk : ∀ᶠ n in l, k n ≤ s n := Eventually.of_forall fun _ => Nat.sub_le _ _
  obtain ⟨P, hP, hconst | ⟨G, hG, _, _, hconv⟩⟩ := initialIterate_limit hc hr hs hb hk
  · obtain ⟨b, hb'⟩ := hconst
    have heq (x : ℂ) (hx : x ∈ A) : sphereFinite x = b := by
      have hw : H x ∈ H '' A := mem_image_of_mem H hx
      have h₁ := continuous_sphereFinite.continuousAt.tendsto.comp (hR.tendsto_at hw)
      have h₂ := sphericalCompact_tendsto_at hP (hIC hw)
      have h := tendsto_nhds_unique h₁ h₂
      exact (congrArg sphereFinite (hpair.2.2.2.2.1 hx)).symm.trans (h.trans (hb' (hIC hw)))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hH.1.1 a haA
    let x : ℂ := a + ((δ / 2 : ℝ) : ℂ)
    have hx : x ∈ A := hball (by
      change dist x a < δ
      have hdiff : x - a = ((δ / 2 : ℝ) : ℂ) := by dsimp [x]; abel
      rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have he : x = a := sphereFinite_injective ((heq x hx).trans (heq a haA).symm)
    have hzero : (((δ / 2 : ℝ) : ℂ)) = 0 := by
      have hh : a + ((δ / 2 : ℝ) : ℂ) = a + 0 := by simpa only [add_zero] using he
      exact add_left_cancel hh
    exact False.elim ((show ((δ / 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast (half_pos hδ).ne') hzero)
  · have hEq : EqOn g G (H '' A) := hR.unique ((locallyUniformly_of_holomorphicConvergesOn hconv).mono hIC)
    have hleft : LeftInvOn G H A := by
      intro x hx
      rw [← hEq (mem_image_of_mem H hx)]
      exact hpair.2.2.2.2.1 hx
    have hGa : G (H a) = a := hleft haA
    obtain ⟨hmG, _⟩ := initialLimit_on_image hr hk hconv hG.2
    have hcontG : ContinuousOn G C := fun z hz => (hG.1.2 z hz).continuousAt.continuousWithinAt
    have hmA : MapsTo G C A := by
      have h := mapsTo_returnComponent hb hmG hcontG
      simpa only [hGa] using h
    refine ⟨G, ⟨hH.1, hG.1, hmC, hmA, hleft, ?_⟩, hconv⟩
    intro w hw
    exact hG.2 (hmC (hmA hw)) hw (hleft (hmA hw))

end YeChenExp
