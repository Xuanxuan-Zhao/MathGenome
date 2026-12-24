import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CoverTower
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenLoop
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PathSurface
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenExp.CoverTower

open Set Function
open scoped unitInterval
open Specs.YeChenExp.CoverTower
open Specs.YeChenExp.Base (Sphere)
open Specs.YeChenExp.Geometry (HolomorphicInChartsOn SphereHolomorphicCover sphereCharts)
open Specs.YeChenExp.OpenLoop (HasThreeOmissions SeparatesByCoverTower)
open YeChenExp.PathSurface (Surface charts projection basepoint)

abbrev Tower : Tower_type := Specs.YeChenExp.CoverTower.tower

open private holomorphic_id from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
open private holomorphicCover_of_inverse from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenLoop
open private mobius_sends_to_infty from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PolygonLoops

private theorem identityCover {V : Set Sphere} (hV : IsOpen V) :
    SphereHolomorphicCover V V id := by
  have hhol := holomorphic_id Cover.sphere_atlas hV
  exact holomorphicCover_of_inverse hhol hhol (mapsTo_id V) (mapsTo_id V)
    (fun _ _ => rfl) (fun _ _ => rfl)

private structure Level (U : Set Sphere) (u : U) where
  domain : Set Sphere
  open_domain : IsOpen domain
  connected_domain : IsConnected domain
  omissions : HasThreeOmissions domain
  endpoint : Surface u → Sphere
  holomorphic : HolomorphicInChartsOn (charts u) sphereCharts univ endpoint
  mapsTo : MapsTo endpoint univ domain
  toBase : Sphere → Sphere
  baseCover : SphereHolomorphicCover domain U toBase
  overBase : toBase ∘ endpoint = Subtype.val ∘ projection

private abbrev AtLevel {U : Set Sphere} {u : U} (V : Set Sphere)
    (f : Surface u → Sphere) : Prop :=
  HolomorphicInChartsOn (charts u) sphereCharts univ f ∧ MapsTo f univ V

private def toLevel {U : Set Sphere} {u : U} {V : Set Sphere} {f : Surface u → Sphere}
    (hf : AtLevel V f) : C(Surface u, V) :=
  ⟨fun x => ⟨f x, hf.2 (mem_univ x)⟩, (continuousOn_univ.mp hf.1.2.1).subtype_mk _⟩

private theorem liftFiniteTower {U : Set Sphere} {u : U}
    (hU : IsOpen U) (hS : SimplyConnectedSpace (Surface u))
    {V : Set Sphere} {γ : C(I, V)} (h : SeparatesByCoverTower V γ) :
    ∀ (α : C(I, Surface u)) (f : Surface u → Sphere), AtLevel V f →
      (∀ t, f (α t) = (γ t).val) →
      ∃ (W : Set Sphere) (p : Sphere → Sphere) (g : Surface u → Sphere),
        IsOpen W ∧ IsConnected W ∧ HasThreeOmissions W ∧
        SphereHolomorphicCover W V p ∧ AtLevel W g ∧ p ∘ g = f ∧
        g (α 0) ≠ g (α 1) := by
  induction h with
  | @opened V γ hV hVc hVo hend =>
    intro α f hf he
    refine ⟨V, id, f, hV, hVc, hVo, identityCover hV, hf, rfl, ?_⟩
    exact fun h => hend (Subtype.ext ((he 0).symm.trans (h.trans (he 1))))
  | @lift V W γ δ p _ _ _ hp hδ htop ih =>
    intro α f hf he
    obtain ⟨g, hg, hgm, hg0, hcomp, _⟩ :=
      Cover.pointed_holomorphic_lift (PathSurface.surface_atlas hU u)
        Cover.sphere_atlas Cover.sphere_atlas (D := univ)
        (by
          let := hS
          exact (Homeomorph.Set.univ (Surface u)).toHomotopyEquiv.simplyConnectedSpace) hp hf.1 hf.2
        (mem_univ (α 0)) (δ 0).property ((hδ 0).trans (he 0).symm)
    obtain ⟨hm, _, hcov⟩ := hp.2.2.1
    let G := (toLevel ⟨hg, hgm⟩).comp α
    have hG : (hm.restrict p W V) ∘ G = (hm.restrict p W V) ∘ δ := by
      funext t
      apply Subtype.ext
      exact (hcomp (mem_univ (α t))).trans ((he t).trans (hδ t).symm)
    have hGδ := hcov.eq_of_comp_eq G.continuous δ.continuous hG 0 (Subtype.ext hg0)
    obtain ⟨Z, q, k, hZ, hcZ, hoZ, hq, hk, hqk, hne⟩ :=
      ih α g ⟨hg, hgm⟩ (fun t => congrArg Subtype.val (congrFun hGδ t))
    refine ⟨Z, p ∘ q, k, hZ, hcZ, hoZ, Cover.holomorphic_cover_comp
      Cover.sphere_atlas Cover.sphere_atlas Cover.sphere_atlas hq hp, hk, ?_, hne⟩
    exact (comp_assoc p q k).trans ((congrArg (p ∘ ·) hqk).trans
      (funext fun x => hcomp (mem_univ x)))

private theorem openLoop {V : Set Sphere} (hV : IsOpen V) (hC : IsConnected V)
    (hO : HasThreeOmissions V) {y : V} (p : Path y y) (hp : ¬p.Homotopic (Path.refl y)) :
    ∃ q : Path y y, p.Homotopic q ∧ SeparatesByCoverTower V q.toContinuousMap := by
  have ⟨a, _, _, ha, _⟩ := hO
  obtain ⟨M, hM, hMa⟩ := mobius_sends_to_infty a
  obtain ⟨q, hpq, z, _, r, n, v, hqr, hn, hr, hv, _⟩ :=
    YeChenExp.polygonLoop V hV hC.2 a ha M hM hMa y p hp
  exact ⟨q, hpq, YeChenExp.openPolygonLoop V hV hC hO a ha M hM hMa y q
    (fun h => hp (hpq.trans h)) z r n v hqr hn hr hv⟩

private theorem sameLiftEndpoint {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsCoveringMap p) {a b : B} {r s : Path a b}
    (hrs : r.Homotopic s) {α β : C(I, E)} (ha : p ∘ α = r) (hb : p ∘ β = s)
    (h0 : α 0 = β 0) : α 1 = β 1 := by
  have hr0 : r 0 = p (α 0) := (congrFun ha 0).symm
  have hs0 : s 0 = p (α 0) := (congrFun hb 0).symm.trans (congrArg p h0.symm)
  have ha' := (hp.eq_liftPath_iff' hr0).mpr ⟨ha, rfl⟩
  have hb' := (hp.eq_liftPath_iff' hs0).mpr ⟨hb, h0.symm⟩
  rw [ha', hb']
  exact hp.liftPath_apply_one_eq_of_homotopicRel hrs (α 0) hr0 hs0

private def levelMap {U : Set Sphere} {u : U} (L : Level U u) : C(Surface u, L.domain) :=
  toLevel ⟨L.holomorphic, L.mapsTo⟩

private theorem levelMap_overBase {U : Set Sphere} {u : U} (L : Level U u)
    {hm : MapsTo L.toBase L.domain U} (x : Surface u) :
    hm.restrict L.toBase L.domain U (levelMap L x) = projection x :=
  Subtype.ext (congrFun L.overBase x)

private structure Refinement {U : Set Sphere} {u : U} (L : Level U u) (x y : Surface u) where
  upper : Level U u
  bond : Sphere → Sphere
  cover : SphereHolomorphicCover upper.domain L.domain bond
  compatible : bond ∘ upper.endpoint = L.endpoint
  separates : x ≠ y → upper.endpoint x ≠ upper.endpoint y

private theorem exists_refinement {U : Set Sphere} {u : U}
    (hU : IsOpen U) (hS : SimplyConnectedSpace (Surface u))
    [PathConnectedSpace (Surface u)] (hproj : IsCoveringMap (projection (u := u)))
    (L : Level U u) (x y : Surface u) : Nonempty (Refinement L x y) := by
  classical
  by_cases hx : x = y
  · exact ⟨⟨L, id, identityCover L.open_domain, rfl, fun h => (h hx).elim⟩⟩
  by_cases he : L.endpoint x = L.endpoint y
  · let α := PathConnectedSpace.somePath x y
    let F := levelMap L
    let p : Path (F x) (F x) :=
      ⟨F.comp α.toContinuousMap, congrArg F α.source, (congrArg F α.target).trans (Subtype.ext he.symm)⟩
    obtain ⟨hm, _, hcov⟩ := L.baseCover.2.2.1
    let B : C(L.domain, U) := ⟨hm.restrict L.toBase L.domain U, hcov.continuous⟩
    have hα : projection ∘ α.toContinuousMap = p.map B.continuous := by
      funext t
      exact (levelMap_overBase L (hm := hm) (α t)).symm
    have hp : ¬ p.Homotopic (Path.refl (F x)) := by
      intro hn
      have hc : projection ∘ ContinuousMap.const I x = (Path.refl (F x)).map B.continuous := by
        funext t
        exact (levelMap_overBase L (hm := hm) x).symm
      have h := sameLiftEndpoint hproj (hn.map B) hα hc α.source
      exact hx (h.symm.trans α.target)
    obtain ⟨q, hpq, hq⟩ := openLoop L.open_domain L.connected_domain L.omissions p hp
    have hq0 : (q.map B.continuous) 0 = projection x := by
      rw [Path.source]
      exact levelMap_overBase L (hm := hm) x
    let β := hproj.liftPath (q.map B.continuous).toContinuousMap x hq0
    have hβ0 : β 0 = x := hproj.liftPath_zero _ _ _
    have hβp : projection ∘ β = q.map B.continuous := hproj.liftPath_lifts _ _ _
    have hβ1 : β 1 = y :=
      (sameLiftEndpoint hproj (hpq.map B) hα hβp (α.source.trans hβ0.symm)).symm.trans α.target
    have hcomp : B ∘ F.comp β = B ∘ q.toContinuousMap := by
      funext t
      exact (levelMap_overBase L (hm := hm) (β t)).trans (congrFun hβp t)
    have hFβ := hcov.eq_of_comp_eq (F.comp β).continuous q.continuous hcomp 0
      ((congrArg F hβ0).trans q.source.symm)
    obtain ⟨W, b, g, hWo, hWc, hWom, hb, hg, hbg, hne⟩ :=
      liftFiniteTower hU hS hq β L.endpoint ⟨L.holomorphic, L.mapsTo⟩
        (fun t => congrArg Subtype.val (congrFun hFβ t))
    refine ⟨⟨⟨W, hWo, hWc, hWom, g, hg.1, hg.2, L.toBase ∘ b,
      Cover.holomorphic_cover_comp Cover.sphere_atlas Cover.sphere_atlas Cover.sphere_atlas hb L.baseCover,
      (comp_assoc L.toBase b g).trans ((congrArg (L.toBase ∘ ·) hbg).trans L.overBase)⟩,
      b, hb, hbg, fun _ => ?_⟩⟩
    simpa only [hβ0, hβ1] using hne
  · exact ⟨⟨L, id, identityCover L.open_domain, rfl, fun _ => he⟩⟩

private theorem separates_via_base_fiber {U : Set Sphere} {u : U}
    [PathConnectedSpace U] (hproj : IsCoveringMap (projection (u := u)))
    (L : ℕ → Level U u)
    (hsep : ∀ x y : Surface u, projection x = u → projection y = u → x ≠ y →
      ∃ n, (L n).endpoint x ≠ (L n).endpoint y)
    {x y : Surface u} (hxy : x ≠ y) :
    ∃ n, (L n).endpoint x ≠ (L n).endpoint y := by
  by_cases he : projection x = projection y
  · let γ := PathConnectedSpace.somePath (projection x) u
    have hx0 : γ 0 = projection x := γ.source
    have hy0 : γ 0 = projection y := γ.source.trans he
    let α := hproj.liftPath γ.toContinuousMap x hx0
    let β := hproj.liftPath γ.toContinuousMap y hy0
    have ha := hproj.liftPath_lifts γ.toContinuousMap x hx0
    have hb := hproj.liftPath_lifts γ.toContinuousMap y hy0
    have ha0 : α 0 = x := hproj.liftPath_zero _ _ _
    have hb0 : β 0 = y := hproj.liftPath_zero _ _ _
    have hne : α 1 ≠ β 1 := by
      intro h
      have hab := hproj.eq_of_comp_eq α.continuous β.continuous (ha.trans hb.symm) 1 h
      exact hxy (ha0.symm.trans ((congrFun hab 0).trans hb0))
    obtain ⟨n, hn⟩ := hsep (α 1) (β 1) ((congrFun ha 1).trans γ.target)
      ((congrFun hb 1).trans γ.target) hne
    refine ⟨n, fun h => hn ?_⟩
    obtain ⟨hm, _, hc⟩ := (L n).baseCover.2.2.1
    let F := levelMap (L n)
    have hab : hm.restrict (L n).toBase (L n).domain U ∘ F.comp α =
        hm.restrict (L n).toBase (L n).domain U ∘ F.comp β := by
      funext t
      exact (levelMap_overBase (L n) (hm := hm) (α t)).trans
        ((congrFun (ha.trans hb.symm) t).trans (levelMap_overBase (L n) (hm := hm) (β t)).symm)
    have hf := hc.eq_of_comp_eq (F.comp α).continuous (F.comp β).continuous hab 0
      ((congrArg F ha0).trans ((Subtype.ext h).trans (congrArg F hb0.symm)))
    exact congrArg Subtype.val (congrFun hf 1)
  · refine ⟨0, fun h => he (Subtype.ext ?_)⟩
    exact ((congrFun (L 0).overBase x).symm.trans
      (congrArg (L 0).toBase h)).trans (congrFun (L 0).overBase y)

private theorem separates_neighborhoods {U : Set Sphere} {u : U}
    (T : Tower U u) {x y : Surface u} {N : ℕ} (h : T.endpoint N x ≠ T.endpoint N y) :
    ∃ (A B : Set (Surface u)), IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ n ≥ N, Disjoint (T.endpoint n '' A) (T.endpoint n '' B) := by
  obtain ⟨A, B, hA, hB, hx, hy, hd⟩ := t2_separation h
  have hc := continuousOn_univ.mp (T.endpoint_holomorphic N).2.1
  refine ⟨T.endpoint N ⁻¹' A, T.endpoint N ⁻¹' B,
    hA.preimage hc, hB.preimage hc, hx, hy, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact hd.mono (image_preimage_subset _ _) (image_preimage_subset _ _)
  | succ n _ ih =>
    rw [Set.disjoint_left] at ih ⊢
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
    apply ih (mem_image_of_mem _ ha)
    exact ⟨b, hb, by
      have hcompat z := congrFun (T.compatible n) z
      exact (hcompat b).symm.trans ((congrArg (T.bond n) heq).trans (hcompat a))⟩

theorem coverTower : coverTower_type := by
  classical
  intro U hU hC hO u
  obtain ⟨hsurj, hproj, _, hpath, hS, hcount, _⟩ := PathSurface.surface hU hC hO u
  let := hpath
  let : PathConnectedSpace U := hsurj.pathConnectedSpace hproj.continuous
  let K := (projection (u := u) ⁻¹' {u} : Set (Surface u))
  let : Nonempty K := ⟨⟨basepoint u, PathSurface.projection_basepoint u⟩⟩
  let : Countable K := hcount u
  obtain ⟨enumerate, hall⟩ := exists_surjective_nat (K × K)
  let initial : Level U u :=
    ⟨U, hU, hC, hO, Subtype.val ∘ projection,
      (PathSurface.holomorphic_projection hU hC u).2.1,
      fun x _ => (projection x).property, id, identityCover hU, rfl⟩
  let refineAt (n : ℕ) (L : Level U u) : Refinement L (enumerate n).1.val (enumerate n).2.val :=
    Classical.choice (exists_refinement hU hS hproj L _ _)
  let L : ℕ → Level U u := Nat.rec initial (fun n a => (refineAt n a).upper)
  let T : Tower U u :=
    { domain := fun n => (L n).domain
      mark := fun n => (L n).endpoint (basepoint u)
      bond := fun n => (refineAt n (L n)).bond
      endpoint := fun n => (L n).endpoint
      domain_zero := rfl
      endpoint_zero := rfl
      isOpen_domain := fun n => (L n).open_domain
      isConnected_domain := fun n => (L n).connected_domain
      omissions := fun n => (L n).omissions
      covering := fun n => (refineAt n (L n)).cover
      endpoint_holomorphic := fun n => (L n).holomorphic
      endpoint_mapsTo := fun n => (L n).mapsTo
      endpoint_mark := fun _ => rfl
      compatible := fun n => (refineAt n (L n)).compatible }
  refine ⟨T, ?_, ?_⟩
  · intro n D y a hy x hx z hz he
    obtain ⟨_, e, he'⟩ := PathSurface.sheet_chart hU D a hy
    have hp : (projection x).val = (projection z).val :=
      ((congrFun (L n).overBase x).symm.trans (congrArg (L n).toBase he)).trans
        (congrFun (L n).overBase z)
    have hs : e ⟨x, hx⟩ = e ⟨z, hz⟩ :=
      Subtype.ext ((he' ⟨x, hx⟩).trans ((congrArg D.coord hp).trans (he' ⟨z, hz⟩).symm))
    exact congrArg Subtype.val (e.injective hs)
  · intro x y hxy
    have hbase : ∀ x y : Surface u, projection x = u → projection y = u → x ≠ y →
        ∃ n, (L n).endpoint x ≠ (L n).endpoint y := by
      intro a b ha hb hab
      obtain ⟨n, hn⟩ := hall (⟨a, ha⟩, ⟨b, hb⟩)
      refine ⟨n + 1, ?_⟩
      change (refineAt n (L n)).upper.endpoint a ≠ (refineAt n (L n)).upper.endpoint b
      have h₁ : (enumerate n).1.val = a := congrArg (fun t : K × K => t.1.val) hn
      have h₂ : (enumerate n).2.val = b := congrArg (fun t : K × K => t.2.val) hn
      have hne := (refineAt n (L n)).separates (fun h => hab (h₁.symm.trans (h.trans h₂)))
      let f := (refineAt n (L n)).upper.endpoint
      intro he
      exact hne ((congrArg f h₁).trans (he.trans (congrArg f h₂.symm)))
    obtain ⟨n, hn⟩ := separates_via_base_fiber hproj L hbase hxy
    obtain ⟨A, B, hA, hB, hx, hy, hd⟩ := separates_neighborhoods T hn
    exact ⟨A, B, n, hA, hB, hx, hy, hd⟩

end YeChenExp.CoverTower
