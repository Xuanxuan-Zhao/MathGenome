import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimeIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DimensionDrop
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
noncomputable section
open Filter Topology Metric Module Set
namespace FourVolumes.AN05
namespace Drop
variable {n m r : ℕ}

/- Extend coordinates on the range and kernel to the two ambient spaces. -/
lemma splitMap (L : Cn n →L[ℂ] Cn m) (hr : finrank ℂ L.range = r) :
    ∃ (p : Cn m →L[ℂ] Cn r) (q : Cn n →L[ℂ] Cn (n-r)),
      Function.Bijective ((p.comp L).prod q) := by
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℂ L.range + finrank ℂ L.ker = finrank ℂ (Cn n) at h
  rw [hr, show finrank ℂ (Cn n) = n by simp [Cn]] at h
  let e : L.range ≃ₗ[ℂ] Cn r := LinearEquiv.ofFinrankEq _ _ (by simp [Cn, hr])
  let j : L.ker ≃ₗ[ℂ] Cn (n-r) := LinearEquiv.ofFinrankEq _ _ (by
    rw [show finrank ℂ (Cn (n-r)) = n-r by simp [Cn]]; omega)
  obtain ⟨P,hP⟩ := e.toLinearMap.exists_extend
  obtain ⟨Q,hQ⟩ := j.toLinearMap.exists_extend
  let p := P.toContinuousLinearMap
  let q := Q.toContinuousLinearMap
  let A := (p.comp L).prod q
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro x hx
    have u : e ⟨L x, LinearMap.mem_range_self _ x⟩ = 0 := by
      rw [← LinearEquiv.coe_coe, ← hP]
      exact congrArg Prod.fst hx
    have v : x ∈ L.ker := congrArg Subtype.val (e.map_eq_zero_iff.mp u)
    have w : j ⟨x,v⟩ = 0 := by
      rw [← LinearEquiv.coe_coe, ← hQ]
      exact congrArg Prod.snd hx
    exact congrArg Subtype.val (j.map_eq_zero_iff.mp w)
  refine ⟨p,q,inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) ?_).mp inj⟩
  simp [Cn, Module.finrank_prod]; omega

lemma restrictedInjective (L : Cn n →L[ℂ] Cn m) (p : Cn m →L[ℂ] Cn r)
    (hr : finrank ℂ L.range ≤ r) (hs : Function.Surjective (p.comp L)) :
    Set.InjOn p L.range := by
  let t := p.toLinearMap.comp L.range.subtype
  have h : Function.Surjective t := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨⟨L x, LinearMap.mem_range_self _ x⟩,hx⟩
  have eq : finrank ℂ L.range = finrank ℂ (Cn r) :=
    le_antisymm (by simpa [Cn] using hr) (LinearMap.finrank_le_finrank_of_surjective h)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := t) eq).mpr h
  exact fun x hx y hy he => congrArg Subtype.val (hi (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)

lemma inverseBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (Cn n)} (o : IsOpen U) {a : Cn n} (ha : a ∈ U)
    (F : Cn n → E) (df : DifferentiableOn ℂ F U) (h : ContDiffAt ℂ 1 F a)
    (A : Cn n →L[ℂ] E) (hd : HasFDerivAt F A a) (hb : Function.Bijective A) :
    ∃ V : Set (Cn n), ∃ ε : ℝ, ∃ g : E → Cn n,
      0 < ε ∧ IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      DifferentiableOn ℂ g (ball (F a) ε) ∧ MapsTo F V (ball (F a) ε) ∧
      MapsTo g (ball (F a) ε) V ∧ LeftInvOn g F V ∧ LeftInvOn F g (ball (F a) ε) := by
  let L := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hL : HasFDerivAt F (L : Cn n →L[ℂ] E) a := hd
  have hs := h.hasStrictFDerivAt' hL one_ne_zero
  let g := hs.localInverse F _ _
  have hl : ∀ᶠ x in 𝓝 a, g (F x) = x := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (F a), F (g y) = y := hs.eventually_right_inverse
  have hg : ContDiffAt ℂ 1 g (F a) := h.to_localInverse hL one_ne_zero
  obtain ⟨X,hx,ox,ax⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds ha) hl)
  have xu : X ⊆ U := fun _ t => (hx t).1
  have pre : g ⁻¹' X ∈ 𝓝 (F a) :=
    hg.continuousAt.preimage_mem_nhds (ox.mem_nhds (hl.self_of_nhds.symm ▸ ax))
  obtain ⟨ε,he,hw⟩ := Metric.mem_nhds_iff.mp
    (inter_mem pre (inter_mem hr (hg.eventually (by simp))))
  refine ⟨X ∩ F ⁻¹' ball (F a) ε,ε,g,he,
    (df.mono xu).continuousOn.isOpen_inter_preimage ox isOpen_ball,
    ⟨ax,mem_ball_self he⟩,inter_subset_left.trans xu,?_,fun _ t => t.2,?_,
    fun _ t => (hx t.1).2, fun _ t => (hw t).2.1⟩
  · exact fun y t => ((show ContDiffAt ℂ 1 g y from (hw t).2.2).differentiableAt
      one_ne_zero).differentiableWithinAt
  · intro y hy
    exact ⟨(hw hy).1, show F (g y) ∈ ball (F a) ε from
      (show F (g y) = y from (hw hy).2.1).symm ▸ hy⟩

/- The projection is injective on every derivative range in the chart.
Thus a vertical vector, killed by the projected derivative, is killed by the full derivative. -/
lemma graph {s : ℕ} {U : Set (Cn n)} {f : Cn n → Cn m}
    (hf : HolomorphicMapOn f U) (hr : ∀ x ∈ U, finrank ℂ (fderiv ℂ f x).range ≤ r)
    (p : Cn m →L[ℂ] Cn r) (g : Cn r × Cn s → Cn n)
    {b : Cn r} {c : Cn s} {ε : ℝ} (he : 0 < ε)
    (dg : DifferentiableOn ℂ g (ball b ε ×ˢ ball c ε))
    (mg : MapsTo g (ball b ε ×ˢ ball c ε) U)
    (hp : ∀ w ∈ ball b ε ×ˢ ball c ε, p (f (g w)) = w.1) :
    ∃ h : Cn r → Cn m, HolomorphicMapOn h (ball b ε) ∧ LeftInvOn p h (ball b ε) ∧
      ∀ y ∈ ball b ε, ∀ z ∈ ball c ε, f (g (y,z)) = h y := by
  let H := f ∘ g
  have op : IsOpen (ball b ε ×ˢ ball c ε) := isOpen_ball.prod isOpen_ball
  have df := (holomorphicMapIff hf.1).mp hf
  have dh := df.comp dg mg
  refine ⟨fun y => H (y,c), (holomorphicMapIff isOpen_ball).mpr
    (dh.comp (differentiableOn_id.prodMk (differentiableOn_const c))
      (fun _ t => ⟨t,mem_ball_self he⟩)), fun y t => hp (y,c) ⟨t,mem_ball_self he⟩,?_⟩
  intro y hy z hz
  have dy : DifferentiableOn ℂ (fun v => H (y,v)) (ball c ε) :=
    dh.comp ((differentiableOn_const y).prodMk differentiableOn_id) (fun _ t => ⟨hy,t⟩)
  refine (convex_ball c ε).is_const_of_fderivWithin_eq_zero dy ?_ hz (mem_ball_self he)
  intro v hv
  let w := (y,v)
  have hw : w ∈ ball b ε ×ˢ ball c ε := ⟨hy,hv⟩
  let L := fderiv ℂ f (g w)
  let G := fderiv ℂ g w
  have dH : HasFDerivAt H (L.comp G) w :=
    (df.differentiableAt (hf.1.mem_nhds (mg hw))).hasFDerivAt.comp w
      (dg.differentiableAt (op.mem_nhds hw)).hasFDerivAt
  have eq : p.comp (L.comp G) = ContinuousLinearMap.fst ℂ (Cn r) (Cn s) :=
    ((p.hasFDerivAt.comp w dH).congr_of_eventuallyEq
      ((op.eventually_mem hw).mono fun u hu => (hp u hu).symm)).unique
        (ContinuousLinearMap.fst ℂ (Cn r) (Cn s)).hasFDerivAt
  have ep (u : Cn r × Cn s) : p (L (G u)) = u.1 := DFunLike.congr_fun eq u
  have inj := restrictedInjective L p (hr _ (mg hw)) (fun t => ⟨G (t,0),ep (t,0)⟩)
  have di : HasFDerivAt (fun t : Cn s => (y,t)) (ContinuousLinearMap.inr ℂ _ _) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id (𝕜 := ℂ) v)
  rw [fderivWithin_of_isOpen isOpen_ball hv]
  refine (dH.comp v di).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro u
  exact inj (LinearMap.mem_range_self _ (G (0,u))) (Submodule.zero_mem _)
    ((ep (0,u)).trans (map_zero p).symm)

end Drop
open Drop

theorem holomorphicConstantRank_conditional : Expected.holomorphicConstantRank := by
  intro n m r U f a hf ha hr hb
  obtain ⟨p,q,bj⟩ := splitMap _ hr
  let F := fun x => (p (f x),q x)
  have df := (holomorphicMapIff hf.1).mp hf
  have dF : DifferentiableOn ℂ F U :=
    (p.differentiable.comp_differentiableOn df).prodMk q.differentiable.differentiableOn
  have hc : ContDiffAt ℂ 1 F a :=
    (p.contDiff.contDiffAt.comp a (hf.smoothOne ha)).prodMk q.contDiff.contDiffAt
  have hd := (p.hasFDerivAt.comp a
    (df.differentiableAt (hf.1.mem_nhds ha)).hasFDerivAt).prodMk (q.hasFDerivAt (x := a))
  obtain ⟨V,ε,g,he,ov,av,vu,dg,mf,mg,lf,lg⟩ := inverseBall hf.1 ha F dF hc _ hd bj
  change DifferentiableOn ℂ g (ball (p (f a),q a) ε) at dg
  have eq : ball (F a) ε = ball (p (f a)) ε ×ˢ ball (q a) ε := (ball_prod_same _ _ _).symm
  rw [← ball_prod_same] at dg
  rw [eq] at mf mg lg
  obtain ⟨h,hh,lh,eh⟩ := graph hf hb p g he dg (fun _ t => vu (mg t))
    (fun _ t => congrArg Prod.fst (lg t))
  exact ⟨p,q,V,ε,g,h,he,ov,av,vu,dF.mono vu,dg,mf,mg,lf,lg,hh,lh,eh⟩

namespace Drop
variable {n m d k : ℕ}

set_option maxHeartbeats 800000 in
/- A finite fiber cannot contain a positive-dimensional ball. In equal
dimension the output projection is invertible and the image contains an open set. -/
lemma finiteRank {U : Set (Cn n)} {f : Cn n → Cn m}
    (hf : HolomorphicMapOn f U) (hne : U.Nonempty)
    (fin : ∀ y, (U ∩ f ⁻¹' {y}).Finite)
    (thin : ∀ W : Set (Cn m), IsOpen W → W.Nonempty → W ⊆ f '' U → False) : n < m := by
  let R := fun x => finrank ℂ (fderiv ℂ f x).range
  have bound : BddAbove (R '' U) := by
    refine ⟨m,?_⟩
    rintro _ ⟨x,_,rfl⟩
    simpa [Cn] using (fderiv ℂ f x).range.finrank_le
  obtain ⟨a,ha,ea⟩ := Nat.sSup_mem (hne.image R) bound
  let r := R a
  have hr : ∀ x ∈ U, R x ≤ r := fun x hx => (le_csSup bound (mem_image_of_mem R hx)).trans_eq ea.symm
  obtain ⟨p,q,V,ε,g,h,he,ov,av,vu,_,_,_,mg,_,lg,hh,lh,eh⟩ :=
    holomorphicConstantRank_conditional (r := r) hf ha rfl hr
  let b := p (f a)
  let c := q a
  have hb : b ∈ ball b ε := mem_ball_self he
  have hc : c ∈ ball c ε := mem_ball_self he
  have nr : n ≤ r := by
    by_contra! bad
    have : Nonempty (Fin (n-r)) := ⟨⟨0,by omega⟩⟩
    apply infinite_of_mem_nhds c (ball_mem_nhds c he)
    apply ((fin (h b)).image q).subset
    intro z hz
    refine ⟨g (b,z),⟨vu (mg ⟨hb,hz⟩),eh b hb z hz⟩,?_⟩
    have hgz := lg (x := (b,z)) ⟨hb,hz⟩
    exact congrArg Prod.snd hgz
  by_contra! bad
  have rm : r ≤ m := by simpa [Cn] using (fderiv ℂ f a).range.finrank_le
  have dh := ((holomorphicMapIff hh.1).mp hh).differentiableAt (ball_mem_nhds b he)
  have eq : p.comp (fderiv ℂ h b) = ContinuousLinearMap.id ℂ _ :=
    ((p.hasFDerivAt.comp b dh.hasFDerivAt).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hb).mono fun _ t => (lh t).symm)).unique
      (hasFDerivAt_id (𝕜 := ℂ) b)
  have sur : Function.Surjective p := fun y => ⟨_,DFunLike.congr_fun eq y⟩
  have inj : Function.Injective p := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := p.toLinearMap) (by simp [Cn]; omega)).mpr sur
  apply thin (p ⁻¹' ball b ε) (isOpen_ball.preimage p.continuous) ⟨f a,hb⟩
  intro y hy
  exact ⟨g (p y,c),vu (mg ⟨hy,hc⟩),(eh _ hy _ hc).trans (inj (lh hy))⟩

open Sheets
open private zeroLocus contraction from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimeIdeal

lemma idealReflects {S T : OriginGerm n}
    (le : germVanishingIdeal T ≤ germVanishingIdeal S) : S ≤ T := by
  obtain ⟨U,Z,hu,an,e⟩ := T.property
  obtain ⟨V,o,hv,_,l,f,hf,ef⟩ := an.2.2 0 hu
  obtain ⟨_,Y,_,_,ey⟩ := S.property
  have H (i : Fin l) : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Y → f i x = 0 := by
    let u : Rn n := ⟨↑(f i),f i,⟨V,o,hv,hf i⟩,rfl⟩
    have h : u ∈ germVanishingIdeal T := by
      change Germ.LiftRel (fun p c => p → c = 0) T.val (↑(f i) : Germ (𝓝 (0 : Cn n)) ℂ)
      rw [← e]
      exact (o.eventually_mem hv).mono fun x hx hz => (ef x hx).mp hz i
    have t := le h
    change Germ.LiftRel (fun p c => p → c = 0) S.val (↑(f i) : Germ (𝓝 (0 : Cn n)) ℂ) at t
    rw [← ey] at t
    exact t
  change S.val ≤ T.val
  rw [← ey,← e]
  exact ((eventually_all.mpr H).and (o.eventually_mem hv)).mono fun x hx hy =>
    (ef x hx.2).mpr fun i => hx.1 i hy

/- Restrict an adapted representative to a neighborhood containing the subgerm. -/
lemma finiteNear {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    {T : OriginGerm n} (le : P ≤ germVanishingIdeal T)
    {Z : Set (Cn n)} (ez : RepresentsGerm T Z) :
    ∃ N ∈ 𝓝 (0 : Cn n), ∀ y, ((N ∩ Z) ∩ base b ⁻¹' {y}).Finite := by
  obtain ⟨c,t,ht,et⟩ := a.linearForm
  obtain ⟨l,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n P)
  obtain ⟨S,hS,eS⟩ := zeroLocus G hG
  have sub : T.val ≤ S.val := hS.2 le
  rw [← show ((fun x => x ∈ Z) : Germ (𝓝 (0 : Cn n)) Prop) = T.val from ez,eS] at sub
  let L := locus (rep ∘ G)
  have hL : {x | x ∈ Z → x ∈ L} ∈ 𝓝 (0 : Cn n) := sub
  obtain ⟨ε,he,H⟩ := (ordinarySheets a c t ht et G (rep ∘ G) hG
    (fun i => (rep_eq (G i)).symm)).2
  let r : Trans n d → ℝ := fun _ => ε/2
  obtain ⟨η,hh,K⟩ := H r (fun _ => ⟨half_pos he,half_lt_self he⟩)
  let s : Polyradius d := ⟨fun _ => η/2,fun _ => half_pos hh⟩
  obtain ⟨_,_,_,_,_,_,fin,_,_⟩ := K s (fun _ => half_lt_self hh)
  let A := base b ⁻¹' polydisc 0 s ∩ tube b r
  have ha : A ∈ 𝓝 (0 : Cn n) := by
    apply ((GermSeries.discOpen s |>.preimage (base_diff b).continuous).inter
      (tube_open (b := b) r)).mem_nhds
    exact ⟨by change base b 0 ∈ polydisc 0 s; rw [show base b 0 = 0 by ext; simp [Sheets.base]]; exact GermSeries.discZero s,fun i => by simp [r,he]⟩
  refine ⟨_,inter_mem ha hL,fun y => ?_⟩
  by_cases hy : y ∈ polydisc 0 s
  · exact (fin y hy).subset fun x hx => ⟨⟨hx.1.1.1,hx.1.1.2 hx.1.2⟩,hx.2⟩
  · apply (finite_empty).subset
    exact fun x hx => (hy ((show base b x = y from hx.2) ▸
      (show base b x ∈ polydisc 0 s from hx.1.1.1.1))).elim

/- The contraction of the larger vanishing ideal contains a nonzero base germ.
Its zero locus has empty interior by the identity theorem. -/
lemma dropOrigin (reg : Expected.connectedRegularRepresentatives)
    (S T : OriginGerm n) (hs : IrreducibleGerm S) (lt : T < S)
    (d : ℕ) (hd : GermDimension S d) (k : ℕ) (hk : k ∈ NearbyRegularDimensions T) : k < d := by
  obtain ⟨e,⟨b,⟨a⟩⟩,he,_⟩ := reg S hs
  obtain rfl := hd.unique he
  obtain ⟨Z,ez,freq⟩ := hk
  obtain ⟨_,Y,_,_,ey⟩ := S.property
  have le : germVanishingIdeal S ≤ germVanishingIdeal T := by
    have sub : T.val ≤ S.val := lt.le
    unfold RepresentsGerm at ez
    rw [← ez,← ey] at sub
    intro u hu
    change Germ.LiftRel (fun p c => p → c = 0) S.val u.val at hu
    change Germ.LiftRel (fun p c => p → c = 0) T.val u.val
    rw [← ey, ← rep_eq u] at hu
    rw [← ez, ← rep_eq u]
    exact (hu.and (Germ.coe_le.mp sub)).mono fun _ h hz => h.1 (h.2 hz)
  obtain ⟨N,hn,fin⟩ := finiteNear a le ez
  have ex : ∃ u, b.pull u ∈ germVanishingIdeal T ∧ u ≠ 0 := by
    by_contra! h
    exact lt.not_ge (idealReflects (contraction b _ le h).le)
  obtain ⟨u,hu,nu⟩ := ex
  change Germ.LiftRel (fun p c => p → c = 0) T.val (b.pull u).val at hu
  unfold RepresentsGerm at ez
  rw [← ez,b.pull_eq u (rep u) (rep_eq u).symm] at hu
  have van : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → rep u (base b x) = 0 := hu
  obtain ⟨D,oD,zD,hD⟩ := u.property.choose_spec.1
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp (oD.mem_nhds zD)
  have tend : Tendsto (base b) (𝓝 0) (𝓝 0) := by
    simpa only [show base b 0 = 0 by ext; simp [Sheets.base]] using (base_diff b).continuous.tendsto 0
  obtain ⟨A,sa,oa,za⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hn (inter_mem van (tend (ball_mem_nhds _ hρ))))
  obtain ⟨x,⟨xz,U,V,f,g,xu,hf,hg,mf,mg,lf,lg⟩,xa⟩ :=
    (freq.and_eventually (oa.eventually_mem za)).exists
  let W := V ∩ g ⁻¹' A
  have dg := (holomorphicMapIff hg.1).mp hg
  have ow : IsOpen W := dg.continuousOn.isOpen_inter_preimage hg.1 oa
  have ne : W.Nonempty := by
    exact ⟨f x,mf ⟨xu,xz⟩,by change g (f x) ∈ A; rw [lf ⟨xu,xz⟩]; exact xa⟩
  apply finiteRank (f := base b ∘ g) ((holomorphicMapIff ow).mpr
    ((base_diff b).comp_differentiableOn (dg.mono inter_subset_left))) ne
  · intro y
    apply ((fin y).image f).subset
    rintro v ⟨⟨hv,ha⟩,hy⟩
    exact ⟨g v,⟨⟨(sa ha).1,(mg hv).2⟩,hy⟩,lg hv⟩
  intro B ob nb sb
  have all (z) (hz : z ∈ B) : z ∈ ball 0 ρ ∧ rep u z = 0 := by
    obtain ⟨v,⟨hv,ha⟩,rfl⟩ := sb hz
    exact ⟨(sa ha).2.2,(sa ha).2.1 (mg hv).2⟩
  have eq := identityOnDomain isOpen_ball ((convex_ball _ _).isConnected
    ⟨0,mem_ball_self hρ⟩) ((holomorphicIff isOpen_ball).mpr ((powerDifferentiable hD).mono sub))
      ((holomorphicIff isOpen_ball).mpr (differentiableOn_const 0))
      ob nb (fun z hz => (all z hz).1) (fun z hz => (all z hz).2)
  apply nu
  apply Subtype.ext
  change u.val = 0
  rw [← rep_eq u]
  exact Germ.coe_eq.mpr ((isOpen_ball.eventually_mem (mem_ball_self hρ)).mono fun _ h => eq h)

section Change
variable {a b : Cn n} (e : Cn n ≃ Cn n) (de : Differentiable ℂ e)
  (he : e b = a)

lemma toward (de : Differentiable ℂ e) (he : e b = a) : Tendsto e (𝓝 b) (𝓝 a) :=
  he ▸ de.continuous.tendsto b

def changeGerm (de : Differentiable ℂ e) (he : e b = a)
    (S : AnalyticSetGerm a) : AnalyticSetGerm b := by
  refine ⟨S.val.compTendsto e (toward e de he),?_⟩
  obtain ⟨U,Z,hu,an,eq⟩ := S.property
  refine ⟨e ⁻¹' U,e ⁻¹' Z,show e b ∈ U by rwa [he],?_,by rw [← eq]; rfl⟩
  refine ⟨an.1.preimage de.continuous,preimage_mono an.2.1,fun x hx => ?_⟩
  obtain ⟨V,o,hv,sub,l,f,hf,ef⟩ := an.2.2 (e x) hx
  refine ⟨e ⁻¹' V,o.preimage de.continuous,hv,preimage_mono sub,l,fun i => f i ∘ e,
    fun i => (holomorphicIff (o.preimage de.continuous)).mpr
      ((powerDifferentiable (hf i)).comp de.differentiableOn (fun _ h => h)),
    fun y hy => ef (e y) hy⟩

include de he in
lemma changeMono : Monotone (changeGerm e de he) := by
  intro S T h
  change S.val ≤ T.val at h
  change S.val.compTendsto e (toward e de he) ≤ T.val.compTendsto e (toward e de he)
  obtain ⟨_,_,_,_,es⟩ := S.property
  obtain ⟨_,_,_,_,et⟩ := T.property
  rw [← es,← et] at h ⊢
  exact (toward e de he).eventually (Germ.coe_le.mp h)

variable (di : Differentiable ℂ e.symm)
include de he di

lemma changeBack (S : AnalyticSetGerm a) :
    changeGerm e.symm di (e.symm_apply_eq.mpr he.symm) (changeGerm e de he S) = S := by
  apply Subtype.ext
  simp only [changeGerm]
  obtain ⟨_,Z,_,_,es⟩ := S.property
  rw [← es,Germ.coe_compTendsto,Germ.coe_compTendsto]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun x => by simp)

lemma changeLt : StrictMono (changeGerm e de he) := by
  intro S T h
  refine lt_of_le_not_ge (changeMono e de he h.le) fun bad => h.not_ge ?_
  have p := changeMono e.symm di (e.symm_apply_eq.mpr he.symm) bad
  rwa [changeBack e de he di, changeBack e de he di] at p

lemma changeIrred {S : AnalyticSetGerm a} (hs : IrreducibleGerm S) :
    IrreducibleGerm (changeGerm e de he S) := by
  have hi := e.symm_apply_eq.mpr he.symm
  let c := changeGerm e.symm di hi
  have back : c (changeGerm e de he S) = S := changeBack e de he di S
  constructor
  · intro h
    apply hs.1
    rw [← back]
    change (changeGerm e de he S).val.compTendsto e.symm (toward e.symm di hi) = _
    rw [h]
    rfl
  intro T U ht hu eq
  have sm : StrictMono c := changeLt e.symm di hi de
  apply hs.2 (c T) (c U) (by simpa only [back] using sm ht) (by simpa only [back] using sm hu)
  rw [← back]
  simp only [c,changeGerm] at eq ⊢
  rw [← eq]
  obtain ⟨_,_,_,_,et⟩ := T.property
  obtain ⟨_,_,_,_,eu⟩ := U.property
  rw [← et,← eu]
  rfl

omit he in
lemma changeRegular {Z : Set (Cn n)} {x : Cn n} (hx : ReducedRegularAt Z x k) :
    ReducedRegularAt (e ⁻¹' Z) (e.symm x) k := by
  obtain ⟨xz,U,V,f,g,xu,hf,hg,mf,mg,lf,lg⟩ := hx
  refine ⟨by simpa, e ⁻¹' U,V,f ∘ e,e.symm ∘ g,by simpa,
    (holomorphicMapIff (hf.1.preimage de.continuous)).mpr
      (((holomorphicMapIff hf.1).mp hf).comp de.differentiableOn (fun _ h => h)),
    (holomorphicMapIff hg.1).mpr (di.comp_differentiableOn ((holomorphicMapIff hg.1).mp hg)),
    fun _ h => mf h,?_,?_,?_⟩
  · intro y hy
    change e (e.symm (g y)) ∈ U ∩ Z
    simpa using mg hy
  · intro y hy
    change e.symm (g (f (e y))) = y
    rw [lf (show e y ∈ U ∩ Z from hy),e.symm_apply_apply]
  · intro y hy
    change f (e (e.symm (g y))) = y
    rw [e.apply_symm_apply,lg hy]

/- Transport representatives and frequent regular points along the inverse map. -/
lemma changeNearby (S : AnalyticSetGerm a) :
    NearbyRegularDimensions S ⊆ NearbyRegularDimensions (changeGerm e de he S) := by
  rintro k ⟨Z,ez,freq⟩
  refine ⟨e ⁻¹' Z,?_,?_⟩
  · unfold RepresentsGerm at *
    simp only [changeGerm]
    rw [← ez]
    rfl
  · intro bad
    apply freq
    exact ((toward e.symm di (e.symm_apply_eq.mpr he.symm)).eventually bad).mono
      fun _ h hx => h (changeRegular e de di hx)

lemma changeDimension {S : AnalyticSetGerm a} (hd : GermDimension S d) :
    GermDimension (changeGerm e de he S) d := by
  refine ⟨changeNearby e de he di S hd.1,?_⟩
  have sub := changeNearby e.symm di (e.symm_apply_eq.mpr he.symm) de (changeGerm e de he S)
  rw [changeBack e de he di S] at sub
  exact fun _ hk => hd.2 (sub hk)

end Change
end Drop

theorem dimensionDrop_conditional (reg : Expected.connectedRegularRepresentatives) :
    Expected.dimensionDrop := by
  intro n a S T hs lt d hd k hk
  let e := Equiv.addRight a
  have de : Differentiable ℂ e := differentiable_id.add (differentiable_const a)
  have di : Differentiable ℂ e.symm := differentiable_id.sub (differentiable_const a)
  have he : e 0 = a := zero_add a
  exact dropOrigin reg _ _ (changeIrred e de he di hs) (changeLt e de he di lt)
    d (changeDimension e de he di hd) k (changeNearby e de he di T hk)

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«dimensionDrop» : _root_.«FourVolumes».«AN05».«Expected».«dimensionDrop» :=
  @_root_.«FourVolumes».«AN05».«dimensionDrop_conditional» (@_root_.«FourVolumes».«AN05».«connectedRegularRepresentatives»)
theorem _root_.«FourVolumes».«AN05».«holomorphicConstantRank» : _root_.«FourVolumes».«AN05».«Expected».«holomorphicConstantRank» :=
  @_root_.«FourVolumes».«AN05».«holomorphicConstantRank_conditional»
