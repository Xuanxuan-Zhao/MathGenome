import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

noncomputable section

open Set Filter Function
open scoped Topology

namespace YeChenII

open JuliaExistSpec

set_option linter.style.haveILetI false
open GermSpec (Model Holomorphic)
open LimitSpec (TendstoLocallyUniformlyOn)
open NormalitySpec
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private continuousOn_of_compact_convergence from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem dist_sphere (x y : S) :
    @dist S sphericalSpace.toDist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem rat_continuous {d : ℕ} (f : Rat d) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp
    (rat_holomorphic f)).2 x (mem_univ x) |>.1

private theorem rat_openMap {d : ℕ} (f : Rat d) : IsOpenMap f.val := by
  intro U hU
  apply Germs.open_image (M := .sphere) (N := .sphere) (rat_holomorphic f) _ hU (subset_univ U)
  intro x _ h
  apply rat_nonconstant f
  refine ⟨f.val x, funext fun y => h ?_⟩
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ y

private theorem iterate_continuous {d : ℕ} (f : Rat d) (n : ℕ) :
    Continuous (ratIterate f n) :=
  (rat_continuous f).iterate n

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f n) := by
  obtain ⟨g, hg⟩ := rat_iterate f n
  change Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f n)
  rw [← hg]
  exact rat_holomorphic g

private theorem iterate_surjective {d : ℕ} (f : Rat d) (n : ℕ) :
    Surjective (ratIterate f n) :=
  (rat_surjective f).iterate n

private theorem mem_fatouSet_iff {d : ℕ} {f : Rat d} {x : S} :
    x ∈ fatouSet f ↔ ∃ U, x ∈ U ∧ NormalOn U (iterateFamily f) := by
  simp only [fatouSet, mem_sUnion, mem_ofPred_eq]
  aesop

theorem fatouSet_open : fatouSet_open_type := by
  intro d f
  exact isOpen_sUnion fun U hU => hU.1

theorem juliaSet_closed : juliaSet_closed_type := by
  intro d f
  exact (fatouSet_open f).isClosed_compl

private theorem normalOn_fatouSet {d : ℕ} (f : Rat d) :
    NormalOn (fatouSet f) (iterateFamily f) := by
  letI := sphericalSpace
  apply normalOn_of_locallyNormal (fatouSet_open f)
  intro x hx
  obtain ⟨U, hxU, hU⟩ := mem_fatouSet_iff.mp hx
  exact ⟨U, fun _ hy => mem_fatouSet_iff.mpr ⟨U, hy, hU⟩, hxU, hU⟩

private theorem pointwise_at {F : ℕ → S → S} {g : S → S} {U : Set S}
    (h : TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U) F U g)
    {x : S} (hx : x ∈ U) : Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
  letI := sphericalSpace
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [h.2 {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε] with n hn
  rw [dist_sphere]
  exact hn x (mem_singleton x)

private theorem normalOn_preimage {U : Set S} {H : Set (S → S)} {p : S → S}
    (hp : Continuous p) (h : NormalOn U H) :
    NormalOn (p ⁻¹' U) ((fun q => q ∘ p) '' H) := by
  refine ⟨h.1.preimage hp, ?_⟩
  intro F hF
  choose G hG hEq using hF
  obtain ⟨σ, g, hσ, hg, hconv⟩ := h.2 G hG
  refine ⟨σ, g ∘ p, hσ, hg.comp hp.continuousOn (fun _ hx => hx), ?_⟩
  refine ⟨fun _ _ hK => Eventually.of_forall fun _ => hK, ?_⟩
  intro K hK hKU ε hε
  have hsub : p '' K ⊆ U := image_subset_iff.mpr hKU
  filter_upwards [hconv.2 (p '' K) (hK.image hp) hsub ε hε] with n hn x hx
  simpa only [Function.comp_apply, ← hEq (σ n)] using hn (p x) (mem_image_of_mem _ hx)

private theorem fatou_backward {d : ℕ} (f : Rat d) {x : S}
    (hx : f.val x ∈ fatouSet f) : x ∈ fatouSet f := by
  obtain ⟨U, hxU, hU⟩ := mem_fatouSet_iff.mp hx
  have hp := normalOn_preimage (rat_continuous f) hU
  apply mem_fatouSet_iff.mpr
  refine ⟨_, hxU, hp.1, ?_⟩
  intro F hF
  by_cases hid : ∃ᶠ n in atTop, F n = id
  · obtain ⟨τ, hτ, hτF⟩ := extraction_of_frequently_atTop hid
    refine ⟨τ, id, hτ, continuous_id.continuousOn, ?_⟩
    refine ⟨fun _ _ hK => Eventually.of_forall fun _ => hK, fun K _ _ ε hε => ?_⟩
    letI := sphericalSpace
    exact Eventually.of_forall fun n x _ => by
      simpa only [Function.comp_apply, hτF, ← dist_sphere, dist_self] using hε
  · obtain ⟨τ, hτ, hτF⟩ := extraction_of_eventually_atTop
      (show ∀ᶠ n in atTop, F n ∈ (fun q => q ∘ f.val) '' iterateFamily f from
        (not_frequently.mp hid).mono fun n hn => by
          obtain ⟨k, hk⟩ := hF n
          cases k with
          | zero => exact (hn hk.symm).elim
          | succ k =>
            exact ⟨ratIterate f k, mem_range_self k, (Function.iterate_succ _ _).symm.trans hk⟩)
    obtain ⟨ρ, g, hρ, hg, hconv⟩ := hp.2 (F ∘ τ) hτF
    exact ⟨τ ∘ ρ, g, hτ.comp hρ, hg, hconv⟩

private theorem fatou_forward {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ fatouSet f) : f.val x ∈ fatouSet f := by
  obtain ⟨U, hxU, hU⟩ := mem_fatouSet_iff.mp hx
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU.1 hxU
  let V := f.val '' interior K
  have hV : IsOpen V := rat_openMap f _ isOpen_interior
  refine mem_fatouSet_iff.mpr ⟨V, mem_image_of_mem _ hxK, hV, ?_⟩
  intro F hF
  have hcomp (n : ℕ) : F n ∘ f.val ∈ iterateFamily f := by
    obtain ⟨k, hk⟩ := hF n
    exact ⟨k + 1, by rw [← hk]; exact Function.iterate_succ _ _⟩
  obtain ⟨σ, g, hσ, _, hconv⟩ := hU.2 (fun n => F n ∘ f.val) hcomp
  have hfiber {a b : S} (ha : a ∈ U) (hb : b ∈ U) (he : f.val a = f.val b) :
      g a = g b := by
    apply tendsto_nhds_unique (pointwise_at hconv ha)
    simpa only [Function.comp_apply, he] using pointwise_at hconv hb
  let G := g ∘ invFunOn f.val (interior K)
  have hG : TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => V) (F ∘ σ) V G := by
    refine ⟨fun _ _ hL => Eventually.of_forall fun _ => hL, ?_⟩
    intro L hL hLV ε hε
    have hLc : IsCompact (K ∩ f.val ⁻¹' L) :=
      hK.inter_right (hL.isClosed.preimage (rat_continuous f))
    filter_upwards [hconv.2 _ hLc (inter_subset_left.trans hKU) ε hε] with n hn y hy
    obtain ⟨a, ha, rfl⟩ := hLV hy
    have hai := invFunOn_mem (mem_image_of_mem f.val ha)
    have he := invFunOn_eq (mem_image_of_mem f.val ha)
    have hEq := hfiber (hKU (interior_subset hai)) (hKU (interior_subset ha)) he
    simpa only [G, Function.comp_apply, hEq] using hn a ⟨interior_subset ha, hy⟩
  refine ⟨σ, G, hσ, ?_, hG⟩
  refine continuousOn_of_compact_convergence sphericalSpace rfl dist_sphere hV
    (Eventually.of_forall fun n => ?_) hG
  obtain ⟨k, hk⟩ := hF (σ n)
  change ContinuousOn (F (σ n)) V
  rw [← hk]
  exact (iterate_continuous f k).continuousOn

theorem fatouSet_preimage : fatouSet_preimage_type := by
  intro d f
  ext x
  exact ⟨fatou_backward f, fatou_forward f⟩

theorem juliaSet_preimage : juliaSet_preimage_type := by
  intro d f
  change f.val ⁻¹' (fatouSet f)ᶜ = (fatouSet f)ᶜ
  exact congrArg (fun s : Set S => sᶜ) (fatouSet_preimage f)

private theorem normal_iterateFamily_of_power {d m : ℕ} {f : Rat d}
    {g : Rat (d ^ m)} (hm : 0 < m) (hg : g.val = ratIterate f m) {U : Set S}
    (hU : NormalOn U (iterateFamily g)) : NormalOn U (iterateFamily f) := by
  refine ⟨hU.1, ?_⟩
  intro F hF
  choose k hk using hF
  let residue (n : ℕ) : Fin m := ⟨k n % m, Nat.mod_lt _ hm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin m, ∃ᶠ n in atTop, residue n = r :=
    frequently_exists.mp (Frequently.of_forall fun n => ⟨residue n, rfl⟩)
  obtain ⟨τ, hτ, hτr⟩ := extraction_of_frequently_atTop hr
  let G (n : ℕ) := ratIterate g (k (τ n) / m)
  obtain ⟨σ, q, hσ, hq, hconv⟩ := hU.2 G (fun n => mem_range_self (k (τ n) / m))
  have hEq (n : ℕ) : F (τ n) = ratIterate f r ∘ G n := by
    have hmod : k (τ n) % m = r.val := congrArg Fin.val (hτr n)
    have hnum : r.val + m * (k (τ n) / m) = k (τ n) := by
      rw [← hmod]
      exact Nat.mod_add_div _ _
    rw [← hk]
    change f.val^[k (τ n)] = f.val^[r.val] ∘ g.val^[k (τ n) / m]
    rw [hg]
    change f.val^[k (τ n)] = f.val^[r.val] ∘ (f.val^[m])^[k (τ n) / m]
    rw [← Function.iterate_mul, ← Function.iterate_add, hnum]
  let P := ratIterate f r
  have hP : Continuous P := iterate_continuous f r
  refine ⟨τ ∘ σ, P ∘ q, hτ.comp hσ, hP.comp_continuousOn hq, ?_⟩
  refine ⟨fun _ _ hK => Eventually.of_forall fun _ => hK, ?_⟩
  intro K hK hKU ε hε
  letI := sphericalSpace
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hP) ε hε
  filter_upwards [hconv.2 K hK hKU δ hδ] with n hn x hx
  change DiskSpec.sphericalDist (F (τ (σ n)) x) (P (q x)) < ε
  rw [hEq, Function.comp_apply, ← dist_sphere]
  exact hclose (by simpa only [dist_sphere, Function.comp_apply] using hn x hx)

theorem fatouSet_iterate : fatouSet_iterate_type := by
  intro d f m hm g hg
  apply Subset.antisymm
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := mem_fatouSet_iff.mp hx
    exact mem_fatouSet_iff.mpr ⟨U, hxU, normal_iterateFamily_of_power hm hg hU⟩
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := mem_fatouSet_iff.mp hx
    refine mem_fatouSet_iff.mpr ⟨U, hxU, hU.1, fun F hF => hU.2 F ?_⟩
    intro n
    obtain ⟨k, hk⟩ := hF n
    exact ⟨m * k, by
      change f.val^[m * k] = F n
      rw [Function.iterate_mul]
      exact (congrArg (fun p : S → S => p^[k]) hg).symm.trans hk⟩

theorem juliaSet_iterate : juliaSet_iterate_type := by
  intro d f m hm g hg
  exact congrArg (fun U : Set S => Uᶜ) (fatouSet_iterate f hm g hg)

open CompactConvergenceSpec (HolomorphicConvergence coordinateDomain)
open GermSpec (chart chosenChart coordinateMap degree)
open private chart_open_preimage holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private degree_one_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

/-- A sequence of holomorphic self-maps converging uniformly to the identity
is eventually injective. The local inverse theorem supplies the neighborhoods,
and a Lebesgue number makes the local injectivity estimates global. -/
private theorem eventually_injective_of_converges_id {F : ℕ → S → S}
    (h : HolomorphicConvergence (M := .sphere) (N := .sphere)
      atTop (fun _ => univ) F univ id) : ∀ᶠ n in atTop, Injective (F n) := by
  classical
  have hlocal (x : S) :
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∀ᶠ n in atTop, InjOn (F n) U := by
    let c := chosenChart .sphere x
    have hx : x ∈ (chart c).source := Germs.chart_valid .sphere x
    have hdeg : degree (M := .sphere) (N := .sphere) id x = 1 :=
      degree_one_of_injOn (holomorphic_id (M := .sphere)) (fun _ _ _ _ he => he) (mem_univ x)
    obtain ⟨r, s, hr, _, _, _, _, hlate, _⟩ :=
      regularInverseGermConvergence c c h (mem_univ x) hx hx hdeg
    let B := Metric.ball (chart c x) r
    refine ⟨(chart c).source ∩ chart c ⁻¹' B,
      chart_open_preimage c Metric.isOpen_ball, ⟨hx, Metric.mem_ball_self hr⟩, ?_⟩
    filter_upwards [hlate] with n hn a ha b hb he
    have hcoor : chart c a = chart c b :=
      hn.2.1 ha.2 hb.2 (by
        change chart c (F n ((chart c).symm (chart c a))) =
          chart c (F n ((chart c).symm (chart c b)))
        rw [(chart c).left_inv ha.1, (chart c).left_inv hb.1, he])
    exact (chart c).injOn ha.1 hb.1 hcoor
  choose U hU hxU hUn using hlocal
  have hcover : (univ : Set S) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  letI := sphericalSpace
  have hcover' : (univ : Set S) ⊆ ⋃ x : ↥T, U x := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hyT, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y, hyT⟩, hxy⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x : ↥T => hU x) hcover'
  have hinj : ∀ᶠ n in atTop, ∀ x ∈ T, InjOn (F n) (U x) :=
    (eventually_all_finset T).mpr fun x _ => hUn x
  filter_upwards [hinj, h.2.2.2 univ isCompact_univ (subset_refl _) (δ / 2) (by positivity)]
    with n hni hn x y he
  obtain ⟨z, hz⟩ := hball x (mem_univ x)
  apply hni z z.property (hz (Metric.mem_ball_self hδ)) (hz ?_) he
  change dist y x < δ
  have hx' : dist (F n x) x < δ / 2 := by
    rw [dist_sphere]
    exact hn x (mem_univ x)
  have hy' : dist (F n y) y < δ / 2 := by
    rw [dist_sphere]
    exact hn y (mem_univ y)
  calc
    dist y x ≤ dist y (F n y) + dist (F n y) x := dist_triangle _ _ _
    _ = dist (F n y) y + dist (F n x) x := by rw [dist_comm y, he]
    _ < δ := by linarith

theorem juliaSet_nonempty : juliaSet_nonempty_type := by
  intro d f hd
  by_contra hj
  have hf : fatouSet f = univ := by
    ext x
    simp only [mem_univ, iff_true]
    by_contra hx
    exact hj ⟨x, hx⟩
  have hnormal := normalOn_fatouSet f
  rw [hf] at hnormal
  obtain ⟨σ, g, hσ, _, hconv⟩ := hnormal.2 (ratIterate f) (fun n => mem_range_self n)
  let gap (n : ℕ) := σ (n + 1) - σ n
  have hgap (n : ℕ) : 0 < gap n := Nat.sub_pos_of_lt (hσ (Nat.lt_succ_self n))
  have hsum (n : ℕ) : gap n + σ n = σ (n + 1) :=
    Nat.sub_add_cancel (hσ.monotone (Nat.le_succ n))
  have hId : HolomorphicConvergence (M := .sphere) (N := .sphere)
      atTop (fun _ => univ) (fun n => ratIterate f (gap n)) univ id := by
    refine ⟨isOpen_univ, Eventually.of_forall fun n => iterate_holomorphic f (gap n), ?_⟩
    refine ⟨fun _ _ hK => Eventually.of_forall fun _ => hK, ?_⟩
    intro K _ _ ε hε
    letI := sphericalSpace
    have hh := hconv.2 univ isCompact_univ (subset_refl _) (ε / 2) (by positivity)
    have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
      (show StrictMono (fun n : ℕ => n + 1) from fun _ _ a => Nat.add_lt_add_right a 1).tendsto_atTop
    filter_upwards [hh, hsucc.eventually hh] with n hn hnext y _
    obtain ⟨x, rfl⟩ := iterate_surjective f (σ n) y
    have he : ratIterate f (gap n) (ratIterate f (σ n) x) = ratIterate f (σ (n + 1)) x := by
      change f.val^[gap n] (f.val^[σ n] x) = f.val^[σ (n + 1)] x
      rw [← Function.iterate_add_apply, hsum]
    have h1 : dist (ratIterate f (σ n) x) (g x) < ε / 2 := by
      rw [dist_sphere]
      exact hn x (mem_univ x)
    have h2 : dist (ratIterate f (σ (n + 1)) x) (g x) < ε / 2 := by
      rw [dist_sphere]
      exact hnext x (mem_univ x)
    change DiskSpec.sphericalDist _ _ < ε
    rw [he, ← dist_sphere]
    change dist (ratIterate f (σ (n + 1)) x) (ratIterate f (σ n) x) < ε
    calc
      _ ≤ dist (ratIterate f (σ (n + 1)) x) (g x) + dist (g x) (ratIterate f (σ n) x) :=
        dist_triangle _ _ _
      _ < ε := by rw [dist_comm (g x)]; linarith
  obtain ⟨n, hn⟩ := (eventually_injective_of_converges_id hId).exists
  obtain ⟨g, hg⟩ := rat_iterate f (gap n)
  have hinj : Injective g.val := hg.symm ▸ (show Injective (RatdefsSpec.ratIterate f (gap n)) from hn)
  have hdg := (rat_bijective_iff g).mp ⟨hinj, rat_surjective g⟩
  have hp : 1 < d ^ gap n := one_lt_pow₀ (by omega) (Nat.ne_of_gt (hgap n))
  omega

end YeChenII
