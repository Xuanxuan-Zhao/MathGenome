import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Tower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.PathSpace
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopSeparation
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Topology
open scoped ContinuousMap unitInterval

namespace YeChenII

open DiskSpec CoverdefsSpec LoopSeparationSpec LiftSpec PathSpaceSpec TowerSpec
open P202Specs.Topology
open P202.Topology.SubgroupCoverConstruction

open private semilocal locally_path_connected disk_small disk_coverNeighborhood
  mem_chart_target trivial_subgroup plane_domain countable_loop_classes
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.PathSpace
open private holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift

namespace Tower

private theorem id_cover {U : Set S} (hU : IsOpen U) :
    IsUnbranchedHolomorphicCover U U id := by
  refine ⟨holomorphic_id (B := .sphere) hU, hU, ⟨mapsTo_id _, surjective_id, ?_⟩, ?_⟩
  · change IsCoveringMap (id : U → U)
    intro x
    have hh : IsEvenlyCovered (id : U → U) x PUnit.{1} :=
      ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ.preimage continuous_id,
        (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩
    exact hh.to_isEvenlyCovered_preimage
  · intro x hx
    exact ⟨U, U, id, hU, hU, hx, hx, Subset.rfl, Subset.rfl, mapsTo_id _, mapsTo_id _,
      fun _ _ => rfl, fun _ _ => rfl, holomorphic_id (B := .sphere) hU⟩

private theorem composite_cover {V U : Set S} {p : S → S}
    (h : FiniteComposite V U p) (hU : IsOpen U) :
    IsUnbranchedHolomorphicCover V U p := by
  induction h with
  | id => exact id_cover hU
  | step _ _ hr _ ih =>
    exact Lift.holomorphic_cover_comp (A := .sphere) (E := .sphere) (B := .sphere) hr (ih hU)

private theorem composite_comp {W V U : Set S} {r p : S → S}
    (hr : FiniteComposite W V r) (hp : FiniteComposite V U p) :
    FiniteComposite W U (p ∘ r) := by
  induction hr with
  | id => exact hp
  | @step A B C k j hC hO hcov _ ih =>
    change FiniteComposite C U ((p ∘ k) ∘ j)
    exact FiniteComposite.step hC hO hcov (ih hp)

private structure PointedCover {U : Set S} (u : U) where
  domain : Set S
  isOpen_domain : IsOpen domain
  isConnected_domain : IsConnected domain
  omitsThree_domain : OmitsThree domain
  point : domain
  map : S → S
  composite : FiniteComposite domain U map
  map_point : map point.val = u.val

private theorem PointedCover.cover {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : IsUnbranchedHolomorphicCover P.domain U P.map :=
  composite_cover P.composite hU

private def PointedCover.project {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : P.domain → U :=
  fun x => ⟨P.map x.val, (P.cover hU).2.2.1.choose x.property⟩

private theorem PointedCover.topCover {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : SurjectiveCover (P.project hU) :=
  (P.cover hU).2.2.1.choose_spec

private theorem PointedCover.project_point {U : Set S} {u : U} (P : PointedCover u)
    (hU : IsOpen U) : P.project hU P.point = u :=
  Subtype.ext P.map_point

private def PointedCover.identity {U : Set S} (u : U) (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) : PointedCover u :=
  ⟨U, hU, hC, hO, u, id, .id U, rfl⟩

private abbrev PointedCover.comp {U : Set S} {u : U} (P : PointedCover u)
    (R : PointedCover P.point) : PointedCover u :=
  ⟨R.domain, R.isOpen_domain, R.isConnected_domain, R.omitsThree_domain, R.point,
    P.map ∘ R.map, composite_comp R.composite P.composite, (congrArg P.map R.map_point).trans P.map_point⟩

private theorem PointedCover.project_comp {U : Set S} {u : U} (P : PointedCover u)
    (R : PointedCover P.point) (hU : IsOpen U) :
    (P.comp R).project hU = P.project hU ∘ R.project P.isOpen_domain :=
  rfl

private theorem liftTower_composite {U V : Set S} {α : C(I, U)} {β : C(I, V)}
    (h : LiftTower U α V β) (hU : IsOpen U) (hC : IsConnected U) (hO : OmitsThree U) :
    ∃ p : S → S, FiniteComposite V U p ∧ IsOpen V ∧ IsConnected V ∧ OmitsThree V ∧
      ∀ t, p (β t).val = (α t).val := by
  induction h with
  | refl => exact ⟨id, .id _, hU, hC, hO, fun _ => rfl⟩
  | step hstep _ ih =>
    obtain ⟨hC', hO', r, hr, hα⟩ := hstep
    obtain ⟨p, hp, hW, hCW, hOW, hβ⟩ := ih hr.1.1 hC' hO'
    exact ⟨r ∘ p, composite_comp hp (show FiniteComposite _ _ (id ∘ r) from .step hC' hO' hr (.id _)), hW, hCW, hOW,
      fun t => (congrArg r (hβ t)).trans (hα t)⟩

open D12Complex.Mobius
open private mobiusHomeomorph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LoopSeparation

/-- Find an open lift of a polygonal representative, then use homotopy lifting
to recover the endpoint of the original loop. -/
private theorem exists_open_lift {U : Set S} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) {u : U} (a : Path u u) (ha : ¬ a.Homotopic (Path.refl u)) :
    ∃ (P : PointedCover u) (β : C(I, P.domain)),
      P.project hU ∘ β = a ∧ β 0 = P.point ∧ β 0 ≠ β 1 := by
  obtain ⟨x, _, y, _, z, hz, hxy, hxz, hyz⟩ := (show OmitsThree U from hO)
  let M := normalizedCoefficients x y z
  have hM : Regular M := normalizedCoefficients_regular x y z hxy hxz hyz
  let e₀ := mobiusHomeomorph M hM
  let e := e₀.symm
  have he₀ : e₀ z = sphereInfty := (crossRatio_normalizes x y z hxy hxz hyz).2.2
  have heZ : e sphereInfty = z := e₀.symm_apply_eq.mpr he₀.symm
  let f : ℂ → S := e ∘ sphereFinite
  have hf : IsOpenEmbedding f := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hr : U ⊆ range f := by
    intro w hw
    have hfin : e₀ w ≠ sphereInfty := fun he => hz (e₀.injective (he₀.trans he.symm) ▸ hw)
    obtain ⟨s, hs⟩ := OnePoint.ne_infty_iff_exists.mp hfin
    exact ⟨s, (congrArg e hs).trans (e₀.symm_apply_apply w)⟩
  let T := f ⁻¹' U
  let H : T ≃ₜ U := hf.isEmbedding.homeomorphOfSubsetRange hr
  let z₀ := H.symm u
  let a₀ : Path z₀ z₀ := a.map H.symm.continuous
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : ConnectedSpace T := H.connectedSpace_iff.mpr inferInstance
  have hT : IsConnected T := isConnected_iff_connectedSpace.mpr inferInstance
  obtain ⟨q, n, v, hqhom, hpoly, hgen, _, hfin⟩ :=
    polygonalRepresentative T ⟨hT.1, hU.preimage hf.continuous, hT.2⟩ z₀ a₀
  let b : Path u u := (q.map H.continuous).cast (H.apply_symm_apply u).symm
    (H.apply_symm_apply u).symm
  have hab : a.Homotopic b := by
    have hh := (hqhom.some.map ⟨H, H.continuous⟩).pathCast
      (H.apply_symm_apply u).symm (H.apply_symm_apply u).symm
    have he : ((a₀.map H.continuous).cast (H.apply_symm_apply u).symm
        (H.apply_symm_apply u).symm) = a :=
      Path.ext (funext fun t => H.apply_symm_apply (a t))
    rw [he] at hh
    exact ⟨hh⟩
  have hb : ¬ b.Homotopic (Path.refl u) := fun h => ha (hab.trans h)
  obtain ⟨V, γ, hγ, hopen⟩ := separatePolygonalLoop U hU hC hO u b hb
    e (inverseCoefficients M) (regular_inverseCoefficients M hM) rfl
    (heZ ▸ hz) z₀ q n v hpoly hgen hfin (fun _ => rfl)
  obtain ⟨p, hp, hV, hCV, hOV, hpg⟩ := liftTower_composite hγ hU hC hO
  let P : PointedCover u :=
    ⟨V, hV, hCV, hOV, γ 0, p, hp, (hpg 0).trans (congrArg Subtype.val b.source)⟩
  let cov := (P.topCover hU).2
  have hzero (r : Path u u) : r 0 = P.project hU P.point :=
    r.source.trans (P.project_point hU).symm
  let β := cov.liftPath a.toContinuousMap P.point (hzero a)
  have hγ' : P.project hU ∘ γ = b := funext fun t => Subtype.ext (hpg t)
  have heγ : γ = cov.liftPath b.toContinuousMap P.point (hzero b) :=
    (cov.eq_liftPath_iff' (hzero b)).mpr ⟨hγ', rfl⟩
  have hβ₁ : β 1 = γ 1 := by
    rw [heγ]
    exact cov.liftPath_apply_one_eq_of_homotopicRel hab P.point (hzero a) (hzero b)
  refine ⟨P, β, cov.liftPath_lifts a.toContinuousMap P.point (hzero a),
    cov.liftPath_zero a.toContinuousMap P.point (hzero a), ?_⟩
  rw [cov.liftPath_zero, hβ₁]
  exact hopen

private theorem local_surface {U : Set S} (hU : IsOpen U) (hC : IsConnected U) (u : U) :
    LocallyPathConnectedSpace (Surface u) := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hC
  let : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  exact P202.Topology.SubgroupCoverConstruction.locallyPathConnected U (semilocal hU) u ⊥

private theorem surface_omissions {U : Set S} (hO : OmitsThree U) :
    ∃ a b c : S, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hO
  exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩

private theorem endpoint_exists {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (P : PointedCover u) :
    ∃ q : C(Surface u, P.domain), q (basepoint u) = P.point ∧ P.project hU ∘ q = projection := by
  have hs := PathSpace.surface hU hC (surface_omissions hO) u
  let : SimplyConnectedSpace (Surface u) := hs.2.2.2.1
  let : LocallyPathConnectedSpace (Surface u) := local_surface hU hC u
  exact (Lift.pointed_lift (P.topCover hU) ⟨projection, hs.1.2.continuous⟩
    (basepoint u) P.point (P.project_point hU)).exists

private def endpoint {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (P : PointedCover u) : C(Surface u, P.domain) :=
  (endpoint_exists hU hC hO P).choose

private theorem endpoint_point {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (P : PointedCover u) :
    endpoint hU hC hO P (basepoint u) = P.point :=
  (endpoint_exists hU hC hO P).choose_spec.1

private theorem endpoint_over {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (P : PointedCover u) :
    P.project hU ∘ endpoint hU hC hO P = projection :=
  (endpoint_exists hU hC hO P).choose_spec.2

private theorem endpoint_path {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)}
    (hq₀ : q (basepoint u) = P.point) (hq : P.project hU ∘ q = projection) (a : Path u y) :
    ∃ β : C(I, P.domain), P.project hU ∘ β = a ∧ β 0 = P.point ∧ β 1 = q (classOf a) := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  let H : Subgroup (Pi1 U u) := ⊥
  let α : C(I, Surface u) :=
    ⟨SubgroupCover.prefixClasses H a, prefixClasses_continuous H (semilocal hU) a⟩
  refine ⟨q.comp α, funext fun t => congrFun hq (α t), ?_, ?_⟩
  · exact (congrArg q (prefixClasses_zero H a)).trans hq₀
  · exact congrArg q (prefixClasses_one H a)

private theorem endpoint_comp {U : Set S} {u : U} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (P : PointedCover u) (R : PointedCover P.point) :
    R.project P.isOpen_domain ∘ endpoint hU hC hO (P.comp R) = endpoint hU hC hO P := by
  let : PathConnectedSpace (Surface u) := (PathSpace.surface hU hC (surface_omissions hO) u).2.2.1
  apply (P.topCover hU).2.eq_of_comp_eq
    ((R.topCover P.isOpen_domain).2.continuous.comp (endpoint hU hC hO (P.comp R)).continuous)
    (endpoint hU hC hO P).continuous _ (basepoint u)
  · exact (congrArg (R.project P.isOpen_domain) (endpoint_point hU hC hO (P.comp R))).trans
      ((R.project_point P.isOpen_domain).trans (endpoint_point hU hC hO P).symm)

  · rw [← comp_assoc, ← P.project_comp R hU, endpoint_over, endpoint_over]

/-- A closed lift of a non-null loop is still non-null in the current domain.
A loop that is already open requires only the identity refinement. -/
private theorem refine_for_loop {U : Set S} {u : U} (hU : IsOpen U)
    (hC : IsConnected U) (hO : OmitsThree U) (P : PointedCover u) (a : Path u u) :
    ∃ R : PointedCover P.point, ¬ a.Homotopic (Path.refl u) →
      endpoint hU hC hO (P.comp R) (classOf a) ≠ (P.comp R).point := by
  classical
  by_cases he : endpoint hU hC hO P (classOf a) = P.point
  · by_cases ha : a.Homotopic (Path.refl u)
    · exact ⟨.identity P.point P.isOpen_domain P.isConnected_domain P.omitsThree_domain,
        fun hn => (hn ha).elim⟩
    obtain ⟨β, hβ, hβ₀, hβ₁⟩ := endpoint_path (P := P) hU
      (endpoint_point hU hC hO P) (endpoint_over hU hC hO P) a
    let b : Path P.point P.point := ⟨β, hβ₀, hβ₁.trans he⟩
    have hb : ¬ b.Homotopic (Path.refl P.point) := by
      intro h
      apply ha
      have hmap : ((b.map (P.topCover hU).2.continuous).cast
          (P.project_point hU).symm (P.project_point hU).symm) = a :=
        Path.ext hβ
      have hid : (((Path.refl P.point).map (P.topCover hU).2.continuous).cast
          (P.project_point hU).symm (P.project_point hU).symm) = Path.refl u :=
        Path.ext (funext fun _ => P.project_point hU)
      rw [← hmap, ← hid]
      exact ⟨(h.some.map ⟨P.project hU, (P.topCover hU).2.continuous⟩).pathCast _ _⟩
    obtain ⟨R, γ, hγ, hγ₀, hγne⟩ :=
      exists_open_lift P.isOpen_domain P.isConnected_domain P.omitsThree_domain b hb
    refine ⟨R, fun _ h => hγne ?_⟩
    obtain ⟨δ, hδ, hδ₀, hδ₁⟩ := endpoint_path (P := P.comp R) hU
      (endpoint_point hU hC hO _) (endpoint_over hU hC hO _) a
    have hγδ : γ = δ := by
      apply DFunLike.coe_injective
      apply ((P.comp R).topCover hU).2.eq_of_comp_eq γ.continuous δ.continuous _ 0
      · exact hγ₀.trans hδ₀.symm
      · rw [hδ, P.project_comp, comp_assoc, hγ]
        exact hβ
    exact hγ₀.trans ((hδ₁.trans h).symm.trans (congrArg (fun f : C(I, R.domain) => f 1) hγδ).symm)
  · refine ⟨.identity P.point P.isOpen_domain P.isConnected_domain P.omitsThree_domain, fun _ h => he ?_⟩
    let R := PointedCover.identity P.point P.isOpen_domain P.isConnected_domain P.omitsThree_domain
    have hh := congrFun (endpoint_comp hU hC hO P R) (classOf a)
    exact hh.symm.trans ((congrArg (R.project P.isOpen_domain) h).trans (R.project_point _))

private theorem loops_countable {U : Set S} (hU : IsOpen U) (hC : IsConnected U)
    (hO : OmitsThree U) (u : U) : Countable (Path.Homotopic.Quotient u u) := by
  obtain ⟨a, _, b, _, c, hc, hab, hac, hbc⟩ := hO
  obtain ⟨V, hV, ⟨e⟩⟩ := plane_domain hU hC hc hab hac hbc
  exact countable_loop_classes e.symm u (YeChenII.countableBasedLoops V hV (e.symm u))

private theorem same_endpoint_opens_difference {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)}
    (hq₀ : q (basepoint u) = P.point) (hq : P.project hU ∘ q = projection) (a b : Path u y)
    (he : q (classOf a) = q (classOf b)) :
    q (classOf (a.trans b.symm)) = P.point := by
  let cov := (P.topCover hU).2
  let e : P.project hU ⁻¹' {u} := ⟨P.point, P.project_point hU⟩
  have hm {z : U} (c : Path u z) : (cov.monodromy (.mk c) e).val = q (classOf c) := by
    obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := endpoint_path hU hq₀ hq c
    exact (cov.monodromy_eq_apply_one hγ hγ₀).trans hγ₁
  have hab : cov.monodromy (.mk a) e = cov.monodromy (.mk b) e :=
    Subtype.ext ((hm a).trans (he.trans (hm b).symm))
  rw [← hm]
  change (cov.monodromy ((Path.Homotopic.Quotient.mk a).trans
    (Path.Homotopic.Quotient.mk b).symm) e).val = P.point
  rw [cov.monodromy_trans_apply, hab, ← cov.monodromy_trans_apply,
    Path.Homotopic.Quotient.trans_symm, cov.monodromy_refl]
  rfl

private theorem endpoint_injOn {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)} (hq : P.project hU ∘ q = projection)
    (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y) (hy : y ∈ D.carrier) :
    InjOn q (sheet a D.carrier) := by
  intro x hx z hz h
  exact (sheet_bijOn (⊥ : Subgroup (Pi1 U u)) a (disk_coverNeighborhood D) hy).2.1 hx hz
    ((congrFun hq x).symm.trans ((congrArg (P.project hU) h).trans (congrFun hq z)))

/-- On one base disk, an intersection of the images would make the two lifts
from that disk equal by uniqueness. -/
private theorem sheets_apart {U : Set S} {u y : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)} (hq : P.project hU ∘ q = projection)
    (D : CoordinateDisk U) (hy : y ∈ D.carrier) (a b : Path u y)
    (hne : q (classOf a) ≠ q (classOf b)) :
    Disjoint (q '' sheet (.mk a) D.carrier) (q '' sheet (.mk b) D.carrier) := by
  let : LocallyPathConnectedSpace U := locally_path_connected hU
  have hD := disk_coverNeighborhood D
  obtain ⟨ea, hea⟩ := sheetHomeomorph U (semilocal hU) u y ⊥ (.mk a) D.carrier hD hy
  obtain ⟨eb, heb⟩ := sheetHomeomorph U (semilocal hU) u y ⊥ (.mk b) D.carrier hD hy
  let s := q ∘ Subtype.val ∘ ea.symm
  let t := q ∘ Subtype.val ∘ eb.symm
  have hsa (z : D.carrier) : P.project hU (s z) = z.val := by
    rw [show P.project hU (s z) = projection (ea.symm z).val from congrFun hq _]
    exact (hea (ea.symm z)).symm.trans (congrArg Subtype.val (ea.apply_symm_apply z))
  have hsb (z : D.carrier) : P.project hU (t z) = z.val := by
    rw [show P.project hU (t z) = projection (eb.symm z).val from congrFun hq _]
    exact (heb (eb.symm z)).symm.trans (congrArg Subtype.val (eb.apply_symm_apply z))
  have ha : classOf a ∈ SubgroupCover.sheet ⊥ (.mk a) D.carrier := center_mem_sheet ⊥ _ hy
  have hb : classOf b ∈ SubgroupCover.sheet ⊥ (.mk b) D.carrier := center_mem_sheet ⊥ _ hy
  have hya : ea ⟨classOf a, ha⟩ = ⟨y, hy⟩ := Subtype.ext (hea _)
  have hyb : eb ⟨classOf b, hb⟩ = ⟨y, hy⟩ := Subtype.ext (heb _)
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, he⟩
  let z := ea ⟨x, hx⟩
  have hz : z = eb ⟨w, hw⟩ := Subtype.ext ((hea _).trans
    ((congrFun hq x).symm.trans ((congrArg (P.project hU) he.symm).trans
      ((congrFun hq w).trans (heb ⟨w, hw⟩).symm))))
  have hsz : s z = q x := congrArg (q ∘ Subtype.val) (ea.symm_apply_apply ⟨x, hx⟩)
  have htz : t z = q w := by rw [hz]; exact congrArg (q ∘ Subtype.val) (eb.symm_apply_apply ⟨w, hw⟩)
  let : PathConnectedSpace D.carrier := isPathConnected_iff_pathConnectedSpace.mp hD.2.1
  have hst := (P.topCover hU).2.eq_of_comp_eq (q.continuous.comp
    (continuous_subtype_val.comp ea.symm.continuous)) (q.continuous.comp
    (continuous_subtype_val.comp eb.symm.continuous))
    (funext fun z => (hsa z).trans (hsb z).symm) z (hsz.trans (he.symm.trans htz.symm))
  have h := congrFun hst ⟨y, hy⟩
  change q (ea.symm ⟨y, hy⟩).val = q (eb.symm ⟨y, hy⟩).val at h
  have ha' := ea.symm_apply_eq.mpr hya.symm
  have hb' := eb.symm_apply_eq.mpr hyb.symm
  exact hne ((congrArg (q ∘ Subtype.val) ha').symm.trans (h.trans (congrArg (q ∘ Subtype.val) hb')))

private theorem endpoint_holomorphic {U : Set S} {u : U} (hU : IsOpen U)
    {P : PointedCover u} {q : C(Surface u, P.domain)} (hq : P.project hU ∘ q = projection) :
    HolomorphicEndpointMap q := by
  classical
  intro y D a hy e he
  let B := Metric.ball D.center D.radius
  let f : ℂ → S := (D12Complex.sphereCoordinate D.coord).symm
  let g₀ : B → S := Subtype.val ∘ q ∘ Subtype.val ∘ e.symm
  let g : ℂ → S := fun z => if hz : z ∈ B then g₀ ⟨z, hz⟩ else P.point.val
  have hg (z : B) : g z.val = g₀ z := dite_eq_left z.property
  have hgc : ContinuousOn g B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (q.continuous.comp
      (continuous_subtype_val.comp e.symm.continuous))).congr fun z => (hg z).symm
  have hf : PlaneSphereHolomorphicOn B f := by
    refine ⟨Metric.isOpen_ball, fun z _ => ?_⟩
    have ht := mem_chart_target D.coord z
    have hs := (D12Complex.sphereCoordinate D.coord).map_target ht
    refine ⟨?_, D.coord, hs, ?_⟩
    · have hfcont (c : D12Complex.SphereCoordinate) :
          Continuous (D12Complex.sphereCoordinate c).symm := by
        cases c
        · exact D12Complex.continuous_sphereFinite
        · exact D12Complex.continuous_infinityParametrization
      exact (hfcont D.coord).continuousAt
    · have h := D12Complex.sphereCoordinate_transition D.coord D.coord (f z) hs hs
      rwa [(D12Complex.sphereCoordinate D.coord).right_inv ht] at h
  refine ⟨g, Lift.holomorphic_lift (A := .plane) (E := .sphere) (B := .sphere)
      (P.cover hU) hf hgc (fun z hz => ?_) (fun z hz => ?_), hg⟩
  · rw [hg ⟨z, hz⟩]
    exact (q (e.symm ⟨z, hz⟩).val).property
  · have hx := sheet_endpoint_mem (⊥ : Subgroup (Pi1 U u)) a (e.symm ⟨z, hz⟩).property
    have hcoord := he (e.symm ⟨z, hz⟩)
    rw [e.apply_symm_apply] at hcoord
    change z = D12Complex.sphereCoordinate D.coord (projection (e.symm ⟨z, hz⟩).val).val at hcoord
    change P.map (g z) = f z
    rw [hg ⟨z, hz⟩]
    exact (congrArg Subtype.val (congrFun hq (e.symm ⟨z, hz⟩).val)).trans
      (by rw [show f z = _ from congrArg f hcoord]; exact
        ((D12Complex.sphereCoordinate D.coord).left_inv hx.1).symm)


private theorem sequence_separates {U : Set S} {u : U} (hU : IsOpen U)
    (hC : IsConnected U) (hO : OmitsThree U) (P : ℕ → PointedCover u)
    (hs : ∀ x : Surface u, projection x = u → x ≠ basepoint u →
      ∃ N, ∀ n ≥ N, endpoint hU hC hO (P n) x ≠ (P n).point)
    (x y : Surface u) (hxy : x ≠ y) :
    ∃ (D E : CoordinateDisk U) (v w : U) (a : Path.Homotopic.Quotient u v)
      (b : Path.Homotopic.Quotient u w) (N : ℕ),
      v ∈ D.carrier ∧ w ∈ E.carrier ∧ x ∈ sheet a D.carrier ∧ y ∈ sheet b E.carrier ∧
      ∀ n ≥ N, Disjoint (endpoint hU hC hO (P n) '' sheet a D.carrier)
        (endpoint hU hC hO (P n) '' sheet b E.carrier) := by
  classical
  obtain ⟨v, a, rfl⟩ : ∃ (v : U) (a : Path u v), classOf a = x := by
    obtain ⟨a, ha⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) x
    exact ⟨_, a, ha⟩
  obtain ⟨w, b, rfl⟩ : ∃ (w : U) (b : Path u w), classOf b = y := by
    obtain ⟨b, hb⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) y
    exact ⟨_, b, hb⟩
  by_cases hvw : v = w
  · subst w
    let α := a.trans b.symm
    have hα : classOf α ≠ basepoint u := by
      intro h
      apply hxy
      have hclass := (trivial_subgroup (.mk α) (.refl u)).mp h
      change (Path.Homotopic.Quotient.mk a).trans (Path.Homotopic.Quotient.mk b).symm = _ at hclass
      have he := congrArg (fun k => k.trans (.mk b)) hclass
      apply congrArg (SubgroupCover.mkClass (⊥ : Subgroup (Pi1 U u)))
      simpa only [α, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using he
    obtain ⟨N, hN⟩ := hs (classOf α) rfl hα
    obtain ⟨D, hv, _⟩ := disk_small hU isOpen_univ (mem_univ v)
    refine ⟨D, D, v, v, .mk a, .mk b, N, hv, hv, center_mem_sheet ⊥ _ hv,
      center_mem_sheet ⊥ _ hv, fun n hn => ?_⟩
    apply sheets_apart hU (endpoint_over hU hC hO _) D hv a b
    intro he
    exact hN n hn (same_endpoint_opens_difference hU
      (endpoint_point hU hC hO _) (endpoint_over hU hC hO _) a b he)
  · let : T2Space U := inferInstance
    obtain ⟨G, H, hG, hH, hv, hw, hGH⟩ := t2_separation hvw
    obtain ⟨D, hvD, hDG⟩ := disk_small hU hG hv
    obtain ⟨E, hwE, hEH⟩ := disk_small hU hH hw
    refine ⟨D, E, v, w, .mk a, .mk b, 0, hvD, hwE, center_mem_sheet ⊥ _ hvD,
      center_mem_sheet ⊥ _ hwE, fun n _ => disjoint_left.mpr ?_⟩
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have h := endpoint_over hU hC hO (P n)
    have he' := (congrFun h y).symm.trans
      ((congrArg ((P n).project hU) he).trans (congrFun h x))
    have hyH : projection y ∈ H := hEH (sheet_endpoint_mem ⊥ _ hy)
    have hxH : projection x ∈ H := by rw [← he']; exact hyH
    exact disjoint_left.mp hGH (hDG (sheet_endpoint_mem ⊥ _ hx)) hxH

end Tower

open Tower in
/-- The tower starts with the identity cover, and the bonding maps carry
each lifted endpoint to the lifted endpoint one level down. -/
theorem tower_with_compatible_endpoints {U : Set S} (hU : IsOpen U)
    (hC : IsConnected U) (hO : OmitsThree U) (u : U) :
    ∃ T : PointedTower u,
      (∀ x : T.domain 0, (T.projectionToBase 0 x).val = x.val) ∧
      ∀ n, T.bonding n ∘ T.endpoint (n + 1) = T.endpoint n := by
  classical
  let : Countable (Path.Homotopic.Quotient u u) := loops_countable hU hC hO u
  let : Nonempty (Path.Homotopic.Quotient u u) := ⟨.refl u⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Path.Homotopic.Quotient u u)
  let a (n : ℕ) : Path u u := Quotient.out (f n)
  have ha (n : ℕ) : Path.Homotopic.Quotient.mk (a n) = f n := Quotient.out_eq _
  let R (n : ℕ) (P : PointedCover u) : PointedCover P.point :=
    (refine_for_loop hU hC hO P (a n)).choose
  let P : ℕ → PointedCover u :=
    Nat.rec (.identity u hU hC hO) (fun n prev => prev.comp (R n prev))
  let q := fun n => endpoint hU hC hO (P n)
  have hr (n : ℕ) :
      (R n (P n)).project (P n).isOpen_domain ∘ q (n + 1) = q n :=
    endpoint_comp hU hC hO (P n) (R n (P n))
  refine ⟨{
    domain := fun n => (P n).domain
    initial := rfl
    isOpen_domain := fun n => (P n).isOpen_domain
    isConnected_domain := fun n => (P n).isConnected_domain
    omitsThree_domain := fun n => (P n).omitsThree_domain
    point := fun n => (P n).point
    projectionToBase := fun n => (P n).project hU
    projectionCover := fun n => ⟨(P n).map, (P n).composite, (P n).cover hU, fun _ => rfl⟩
    bonding := fun n => (R n (P n)).project (P n).isOpen_domain
    bondingCover := fun n => ⟨(R n (P n)).map, (R n (P n)).composite,
      (R n (P n)).cover (P n).isOpen_domain, fun _ => rfl⟩
    point_over_base := fun n => (P n).project_point hU
    bonding_point := fun n => (R n (P n)).project_point _
    bonding_over_base := fun _ => rfl
    endpoint := q
    endpoint_over_base := fun n => endpoint_over hU hC hO (P n)
    endpoint_lift := fun n _ a => endpoint_path hU
      (endpoint_point hU hC hO (P n)) (endpoint_over hU hC hO (P n)) a
    endpoint_holomorphic := fun n => endpoint_holomorphic hU (endpoint_over hU hC hO (P n))
    endpoint_injOn_sheet := fun n _ D a hy => endpoint_injOn hU (endpoint_over hU hC hO (P n)) D a hy
    endpoint_separates := sequence_separates hU hC hO P ?_
  }, fun _ => rfl, hr⟩
  intro x hx hne
  obtain ⟨v, b, rfl⟩ : ∃ (v : U) (b : Path u v), classOf b = x := by
    obtain ⟨b, hb⟩ := representatives U u (⊥ : Subgroup (Pi1 U u)) x
    exact ⟨_, b, hb⟩
  change v = u at hx
  subst v
  obtain ⟨n, hn⟩ := hf (Path.Homotopic.Quotient.mk b)
  have hab : (a n).Homotopic b := Path.Homotopic.Quotient.eq.mp ((ha n).trans hn)
  have hclass := (PathSpace.quotient_eq _ _).mpr hab
  have hnon : ¬ (a n).Homotopic (Path.refl u) := by
    intro h
    exact hne (hclass.symm.trans ((PathSpace.quotient_eq _ _).mpr h))
  have hopen : q (n + 1) (classOf b) ≠ (P (n + 1)).point :=
    hclass ▸ (refine_for_loop hU hC hO (P n) (a n)).choose_spec hnon
  refine ⟨n + 1, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hopen
  | succ k hk ih =>
    intro he
    apply ih
    exact (congrFun (hr k) _).symm.trans
      ((congrArg ((R k (P k)).project (P k).isOpen_domain) he).trans
        ((R k (P k)).project_point _))

theorem tower : TowerSpec.tower_type := by
  intro U hU hC hO u
  obtain ⟨T, _, _⟩ := tower_with_compatible_endpoints hU hC hO u
  exact ⟨T⟩

end YeChenII
