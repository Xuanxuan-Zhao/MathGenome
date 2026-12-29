import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanMultilinear
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanPerturb
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRidgeCoordinates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedFaces
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Set Module
open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry.FanVolume
open GFanPerturb
open private rows dim inj cone counts maxVertex facetIndex preserve realized normal_iff from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanPerturb
open private projected projected_slice projected_poly intervalVol from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyVolumeInduction
open private slice_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_04
open private sum_identities full_dir normals_eq from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : ConvexBody V}

lemma vertexLinear (hk : IsSimplePolytope (K : Set V)) {x : V}
    (hx : x ∈ (K : Set V).extremePoints ℝ) :
    ∃ A : Coord K →ₗ[ℝ] V, ∀ L, Actual K L →
      A (supportCoordinates K L) ∈ L ∧
      normalCone (K : Set V) x = normalCone (L : Set V) (A (supportCoordinates K L)) := by
  obtain ⟨ι,_,a,b,e,hr,_,hu⟩ := unitPresentation hk.1
  obtain ⟨f,_,ef,_⟩ := facetIndex e hr hu
  let s := activeIndices a b x
  have h := hk
  have ht := hx
  rw [e] at h ht hr
  have hi := inj h.1 ht
  have hd : finrank ℝ V = finrank ℝ (s → ℝ) :=
    (counts h hr x ht).symm.trans (dim s).symm
  let E := LinearEquiv.ofBijective (rows a s)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let g : Coord K →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun i => LinearMap.proj (f i.val)
  refine ⟨E.symm.toLinearMap.comp g, fun L hl => ?_⟩
  obtain ⟨y,hy,ey⟩ := Ridge.match_vertex hk.1.1 hl.2 hx
  have eq : g (supportCoordinates K L) = E y := by
    funext i
    change bodySupport L (f i.val).val = ⟪a i.val,y⟫
    rw [ef]
    apply Eq.symm
    apply (normal_iff _ hy.1).mp
    rw [← ey,e,cone ht.1]
    exact PointedCone.subset_hull (mem_image_of_mem _ i.property)
  change E.symm (g _) ∈ L ∧ _ = normalCone _ (E.symm (g _))
  rw [eq,E.symm_apply_apply]
  exact ⟨hy.1,ey⟩

lemma supportLinear (hk : IsSimplePolytope (K : Set V)) (w : V) :
    ∃ A : Coord K →ₗ[ℝ] ℝ, ∀ L, Actual K L →
      A (supportCoordinates K L) = bodySupport L w := by
  obtain ⟨x,hx,hw⟩ := maxVertex hk.1 w
  obtain ⟨A,hA⟩ := vertexLinear hk hx
  refine ⟨(innerₗ V w).comp A, fun L hl => ?_⟩
  exact (normal_iff w (hA L hl).1).mp ((hA L hl).2 ▸ hw)

lemma Actual.scale (hl : Actual K L) {t : ℝ} (ht : 0 < t) : Actual K (t • L) := by
  let E := LinearEquiv.smulOfNeZero ℝ V t ht.ne'
  rw [Actual,ConvexBody.coe_smul]
  constructor
  · refine ⟨IsPolytope.affineImage E.toLinearMap.toAffineMap hl.1.1,?_⟩
    rw [interior_smul₀ ht.ne']
    exact hl.1.2.image _
  · have eq (x : V) : normalCone (L : Set V) x = normalCone (E '' (L : Set V)) (E x) := by
      ext w
      constructor
      · rintro h _ ⟨y,hy,rfl⟩
        change ⟪w,t • y - t • x⟫ ≤ 0
        rw [← smul_sub,real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le (h y hy)
      · intro h y hy
        have a : ⟪w,t • y - t • x⟫ ≤ 0 := h _ (smul_mem_smul_set hy)
        rw [← smul_sub,real_inner_smul_right] at a
        exact le_of_not_gt fun h => (mul_pos ht h).not_ge a
    apply Eq.trans hl.2
    change normalFan _ = normalFan (E '' (L : Set V))
    ext C
    unfold normalFan
    simp only [mem_ofPred_eq,← image_extremePoints,exists_mem_image,← eq]

private lemma nearFull {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ}
    (h : IsFullPolytope (rowPolyhedron a b))
    (hr : IsIrredundantPresentation (rowPolyhedron a b) a b) :
    ∀ᶠ c in 𝓝 b, IsFullPolytope (rowPolyhedron a c) := by
  obtain ⟨p,hp⟩ := h.2
  have lt := hr.strict h.1.1.convex (interior_subset_intrinsicInterior hp)
  have ev : ∀ᶠ c in 𝓝 b, ∀ i, ⟪a i,p⟫ < c i ∧ c i < 2*b i - ⟪a i,p⟫ := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually (Ioo_mem_nhds (lt i) (by linarith [lt i]))
  filter_upwards [ev] with c hc
  refine ⟨⟨⟨ι,inferInstance,a,c,rfl⟩,?_⟩,p,mem_interior_iff_mem_nhds.mpr ?_⟩
  · have compact := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨h.1.1.isClosed,h.1.2⟩).image
      (show Continuous (fun x : V => (2:ℝ) • x - p) by fun_prop)
    apply compact.isBounded.subset
    intro x hx
    refine ⟨(2:ℝ)⁻¹ • (x+p),fun i => ?_,by simp⟩
    rw [real_inner_smul_right,inner_add_right]
    linarith [hx i,(hc i).2]
  · change ∀ᶠ x in 𝓝 p, ∀ i, ⟪a i,x⟫ ≤ c i
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun x : V => ⟪a i,x⟫) := continuous_const.inner continuous_id
    exact (hcont.continuousAt.eventually (gt_mem_nhds (hc i).1)).mono fun _ hx => le_of_lt hx

lemma decompose (hk : IsSimplePolytope (K : Set V)) (x : Coord K) :
    ∃ P Q, Actual K P ∧ Actual K Q ∧ x = supportCoordinates K P - supportCoordinates K Q := by
  obtain ⟨ι,_,a,b,e,hr,_,hu⟩ := unitPresentation hk.1
  obtain ⟨f,hf,ef,he⟩ := facetIndex e hr hu
  have h := hk
  rw [e] at h hr
  let g := fun t : ℝ => b + t • (x ∘ f)
  have tg : Tendsto g (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht,hfull,hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((tg.eventually (nearFull h.1 hr)).and (tg.eventually (preserve h.1 (counts h hr))))).exists
  have pos : 0 < t := ht
  obtain ⟨fan,hm⟩ := hs hfull
  obtain ⟨L,el,es⟩ := realized hk.1 e he hfull hm
  have hl : Actual K L := ⟨el.symm ▸ hfull,by rw [el,e]; exact fan⟩
  have hK : Actual K K := ⟨hk.1,rfl⟩
  refine ⟨_,_,hl.scale (inv_pos.mpr pos),hK.scale (inv_pos.mpr pos),?_⟩
  funext j
  obtain ⟨i,rfl⟩ := hf j
  simp only [Pi.sub_apply,supportCoordinates,ef,support_smul _ _ (inv_pos.mpr pos).le,es,he]
  change x (f i) = t⁻¹ * (b i + t * x (f i)) - t⁻¹ * b i
  field_simp
  <;> ring

lemma supportSums (hk : IsSimplePolytope (K : Set V)) {P Q R S : ConvexBody V}
    (hp : Actual K P) (hq : Actual K Q) (hr : Actual K R) (hs : Actual K S)
    (e : supportCoordinates K P - supportCoordinates K Q =
      supportCoordinates K R - supportCoordinates K S) (w : V) :
    bodySupport (P + S) w = bodySupport (R + Q) w := by
  obtain ⟨A,hA⟩ := supportLinear hk w
  have h := congrArg A e
  rw [map_sub,map_sub,hA _ hp,hA _ hq,hA _ hr,hA _ hs] at h
  rw [support_add,support_add]
  linarith

theorem differences : GFanMultilinearSpec.differences.{u} := by
  intro V _ _ _ K hk x
  obtain ⟨P,Q,hp,hq,e⟩ := decompose hk x
  refine ⟨fun w => bodySupport P w - bodySupport Q w,⟨P,Q,hp,hq,e,fun _ => rfl⟩,?_⟩
  rintro f ⟨R,S,hr,hs,d,hf⟩
  funext w
  have h := supportSums hk hp hq hr hs (e.symm.trans d) w
  rw [support_add,support_add] at h
  rw [hf]
  linarith

lemma facetLinear (hk : IsSimplePolytope (K : Set V)) (i : unitFacetNormals K)
    (w : Plane i) :
    ∃ A : Coord K →ₗ[ℝ] ℝ, ∀ L, Actual K L →
      A (supportCoordinates K L) = bodySupport (projected L i.val) w := by
  obtain ⟨z,hz,hw⟩ := maxVertex (Ridge.simpleT hk i.property.2 i.property.1).1 w
  have hx := Ridge.extremeT.mp hz
  rw [(Ridge.sf K i.val).2.extremePoints_eq] at hx
  obtain ⟨A,hA⟩ := vertexLinear hk hx.2
  have hw' := (Ridge.coneT K i.property.1 z w).mp hw
  have hf := hx.1
  rw [Ridge.support_eq] at hw' hf
  obtain ⟨t,ht⟩ := (Ridge.tilt hk.1.1 hf).mp hw'
  refine ⟨(innerₗ V w.val).comp A - ⟪w.val,i.val⟫ • LinearMap.proj i,fun L hl => ?_⟩
  obtain ⟨hy,eq⟩ := hA L hl
  have hm := (Ridge.max_iff hy).mpr (eq.subset ((Ridge.max_iff hx.2.1).mp hf))
  have hn := (Ridge.tilt hl.1.1 hm).mpr (show ∃ s : ℝ, w.val + s • i.val ∈ _ from ⟨t,eq.subset ht⟩)
  rw [← Ridge.support_eq] at hn hm
  obtain ⟨y,hy',ey⟩ := (show A (supportCoordinates K L) ∈
    Ridge.liftF L i.val '' translatedFace L i.val i.property.1 by rw [Ridge.image]; exact hm)
  rw [← ey] at hn
  have hny := (Ridge.coneT L i.property.1 y w).mpr hn
  have ep := (projected_slice L _ i.property.1).trans (slice_eq L _ i.property.1)
  rw [← ep] at hy' hny
  rw [← (normal_iff w hy').mp hny]
  change ⟪w.val,A (supportCoordinates K L)⟫ - ⟪w.val,i.val⟫ * bodySupport L i.val = ⟪w.val,y.val⟫
  rw [← ey,show Ridge.liftF L i.val y = y.val + bodySupport L i.val • i.val from rfl,
    inner_add_right,real_inner_smul_right]
  ring

variable [MeasurableSpace V] [BorelSpace V] {n m : ℕ}

lemma unique (hk : IsSimplePolytope (K : Set V)) {B C : Form K n}
    (hb : Agrees K B) (hc : Agrees K C) : B = C := by
  classical
  have aux (s : Finset (Fin n)) (x : Fin n → Coord K)
      (h : ∀ i, i ∉ s → ∃ L, Actual K L ∧ x i = supportCoordinates K L) : B x = C x := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      choose P hp ep using fun i => h i (by simp)
      have e : x = supportCoordinates K ∘ P := funext ep
      rw [e,hb P hp,hc P hp]
    | @insert i s hi ih =>
      have step (L) (hl : Actual K L) :
          B (Function.update x i (supportCoordinates K L)) =
          C (Function.update x i (supportCoordinates K L)) := by
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          exact ⟨L,hl,Function.update_self ..⟩
        rw [Function.update_of_ne e]
        exact h j (by simp [e,hj])
      obtain ⟨P,Q,hp,hq,eq⟩ := decompose hk (x i)
      have e : Function.update x i (supportCoordinates K P - supportCoordinates K Q) = x := by
        rw [← eq,Function.update_eq_self]
      exact calc
        B x = B (Function.update x i (supportCoordinates K P - supportCoordinates K Q)) := congrArg B e.symm
        _ = C (Function.update x i (supportCoordinates K P - supportCoordinates K Q)) := by
          rw [B.map_update_sub,C.map_update_sub,step P hp,step Q hq]
        _ = C x := congrArg C e
  exact MultilinearMap.ext fun x => aux Finset.univ x (by simp)

lemma symmetric (hd : finrank ℝ V = n) (hk : IsSimplePolytope (K : Set V))
    {B : Form K n} (hb : Agrees K B) : Symm B := by
  intro x σ
  have e : B.domDomCongr σ = B := by
    apply unique hk _ hb
    intro P hp
    exact (hb (P ∘ σ) (fun i => hp _)).trans (mixedVolume_symmetric hd P σ)
  exact DFunLike.congr_fun e x

theorem interval : GFanMultilinearSpec.interval.{u} := by
  intro V _ _ _ _ _ e K _ B hb x f hf
  have hd := e.toLinearEquiv.finrank_eq.trans (finrank_self ℝ)
  let A := (MultilinearMap.ofSubsingleton ℝ (Coord K) ℝ (0 : Fin 1)).symm B
  have h (L) (hl : Actual K L) :
      A (supportCoordinates K L) = bodySupport L (e.symm 1) + bodySupport L (-e.symm 1) :=
    (hb (fun _ => L) (fun _ => hl)).trans ((mixedVolume_diagonal hd L).trans (intervalVol e L))
  obtain ⟨P,Q,hp,hq,rfl,hf⟩ := hf
  change A _ = _
  rw [map_sub,h P hp,h Q hq,hf,hf]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
private lemma sumNormals (hk : IsSimplePolytope (K : Set V)) [Nonempty (Fin m)]
    (P : Fin m → ConvexBody V) (hp : ∀ i, Actual K (P i)) :
    (interior ((∑ i, P i : ConvexBody V) : Set V)).Nonempty ∧
      facetNormals (∑ i, P i) = unitFacetNormals K := by
  have dirs (w : V) (i : Fin m) :
      affineDirection (supportFace (P i) w) = affineDirection (supportFace K w) := by
    obtain ⟨x,hx⟩ := Ridge.vertex (Ridge.sp hk.1.1 w) (supportFace_nonempty K w)
    obtain ⟨y,hy,e⟩ := Ridge.sm hk.1.1 (hp i).1.1 (hp i).2 w x hx
    have he : (affineDirection (supportFace (P i) w))ᗮ = (affineDirection (supportFace K w))ᗮ := by
      ext v
      rw [Ridge.perp hx.1,Ridge.perp hy.1,e]
    simpa using congrArg Submodule.orthogonal he
  have sums (w : V) := (sum_identities Finset.univ P (fun _ => 1) (fun _ => one_pos) w).2
  have hd : affineDirection ((∑ i, P i : ConvexBody V) : Set V) = ⊤ := by
    have h (i) := full_dir (hp i).1.2
    simpa [h] using (sums 0).2
  let S := ∑ i, P i
  refine ⟨S.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (S.nonempty.mono (subset_affineSpan ℝ (S : Set V)))).mp hd),?_⟩
  apply normals_eq (Q := K) (hd.trans (full_dir hk.1.2).symm)
  intro w
  simpa [dirs] using (sums w).1

private lemma actualFormula (hd : finrank ℝ V = m+1) (hm : 1 ≤ m)
    (hk : IsSimplePolytope (K : Set V)) (D : ∀ i : unitFacetNormals K, Facet K m i)
    (L : ConvexBody V) (hl : Actual K L) (P : Fin m → ConvexBody V)
    (hp : ∀ j, Actual K (P j)) :
    ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) =
      ∑ᶠ i : unitFacetNormals K, bodySupport L i.val *
        (D i).B (fun j => (D i).T (supportCoordinates K (P j))) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨hi,he⟩ := sumNormals hk P hp
  obtain ⟨F,hF,_,eq⟩ := mixedVolume_faces hd hm P (fun j => (hp j).1.1) hi
  have ep (M : ConvexBody V) (u : V) (hu : ‖u‖ = 1) :=
    (projected_slice M u hu).trans (slice_eq M u hu)
  let s (U : Set V) := ∑ᶠ i : U, bodySupport L i.val *
      mixedVolume (fun j : Fin m => projected (P j) i.val)
  calc
    _ = s (facetNormals (∑ j, P j)) := by
      rw [eq L hl.1.1]
      unfold s
      congr 1
      funext w
      have e : F w = fun j => projected (P j) w.val := by
        funext j
        exact SetLike.coe_injective ((hF w j).trans (ep _ _ w.property.1).symm)
      rw [e]
    _ = s (unitFacetNormals K) := congrArg s he
    _ = _ := by
      unfold s
      congr 1
      funext i
      choose G hG hg ht using fun j => (D i).maps (P j) (hp j)
      have e : (fun j => projected (P j) i.val) = G := by
        funext j
        exact SetLike.coe_injective ((ep _ _ i.property.1).trans (hG j).symm)
      rw [e,← (D i).agrees G hg]
      simp only [ht,Function.comp_def]

private lemma build (hd : finrank ℝ V = m+1) (hm : 1 ≤ m)
    (hk : IsSimplePolytope (K : Set V)) (D : ∀ i : unitFacetNormals K, Facet K m i) :
    ∃ B : Form K (m+1), Agrees K B ∧
      ∀ (x : Coord K) (y : Fin m → Coord K),
        ((m+1 : ℕ) : ℝ) * B (Fin.cons x y) =
          ∑ᶠ i : unitFacetNormals K, x i * (D i).B (fun j => (D i).T (y j)) := by
  classical
  letI : Fintype (unitFacetNormals K) := (facetNormals_finite hk.1.1 (full_dir hk.1.2)).fintype
  let A : Coord K →ₗ[ℝ] Form K m := ∑ i : unitFacetNormals K,
    (LinearMap.proj i : Coord K →ₗ[ℝ] ℝ).smulRight
      ((D i).B.compLinearMap (fun _ => (D i).T))
  let d := ((m+1 : ℕ) : ℝ)
  let B : Form K (m+1) := d⁻¹ • LinearMap.uncurryLeft (M := fun _ : Fin (m+1) => Coord K) A
  have hne : d ≠ 0 := by unfold d; positivity
  have ev (z : Fin (m+1) → Coord K) :
      d * B z = ∑ᶠ i : unitFacetNormals K, z 0 i *
        (D i).B (fun j => (D i).T (z j.succ)) := by
    change d * (d⁻¹ * A (z 0) (Fin.tail z)) = _
    rw [mul_inv_cancel_left₀ hne,finsum_eq_sum_of_fintype]
    simp only [A,LinearMap.sum_apply,MultilinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,MultilinearMap.smul_apply,smul_eq_mul,MultilinearMap.compLinearMap_apply]
    <;> rfl
  refine ⟨B,?_,fun x y => by simpa [d] using ev (Fin.cons x y)⟩
  intro P hp
  apply mul_left_cancel₀ hne
  rw [ev]
  have h := actualFormula hd hm hk D (P 0) (hp 0) (Fin.tail P) (fun j => hp j.succ)
  rw [Fin.cons_self_tail] at h
  exact h.symm

private def ExistsForm (n : ℕ) : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W], finrank ℝ W = n →
    ∀ M : ConvexBody W, IsSimplePolytope (M : Set W) → ∃ B : Form M n, Agrees M B

private lemma facetData (hd : finrank ℝ V = m+1)
    (hk : IsSimplePolytope (K : Set V)) (ih : ExistsForm.{u} m) (i : unitFacetNormals K) :
    Nonempty (Facet K m i) := by
  let F := projected K i.val
  have ep (L : ConvexBody V) : (projected L i.val : Set (Plane i)) =
      translatedFace L i.val i.property.1 :=
    (projected_slice L _ i.property.1).trans (slice_eq L _ i.property.1)
  have hs : IsSimplePolytope (F : Set (Plane i)) := by
    rw [show (F : Set (Plane i)) = _ from ep K]
    exact Ridge.simpleT hk i.property.2 i.property.1
  have hr : finrank ℝ (Plane i) = m := Nat.succ.inj ((Ridge.rank i.property.1).trans hd)
  obtain ⟨B,hb⟩ := ih hr F hs
  choose T ht using fun j : unitFacetNormals F => facetLinear hk i j.val
  refine ⟨⟨F,ep K,hs,LinearMap.pi T,?_,B,hb,symmetric hr hs hb⟩⟩
  intro L hl
  refine ⟨projected L i.val,ep L,?_,funext fun j => ht j L hl⟩
  unfold Actual F
  rw [ep L,ep K]
  refine ⟨⟨?_,Ridge.interiorT hl.1 (Ridge.transfer hk.1 hl.1 hl.2 i.property.2) i.property.1⟩,
    Set.Subset.antisymm
      (Ridge.matchesT (Ridge.sm hk.1.1 hl.1.1 hl.2 _) i.property.1).fan
      (Ridge.matchesT (Ridge.sm hl.1.1 hk.1.1 (Eq.symm hl.2) _) i.property.1).fan⟩
  rw [← ep L]
  exact projected_poly L hl.1.1 _

private lemma existsForm (n : ℕ) : ExistsForm.{u} n := by
  induction n with
  | zero =>
    intro W _ _ _ _ _ hd M _
    exact ⟨MultilinearMap.constOfIsEmpty ℝ _ 1,fun P _ => (mixedVolume_zero hd P).symm⟩
  | succ n ih =>
    intro W _ _ _ _ _ hd M hk
    by_cases h : n = 0
    · subst n
      let e : W ≃ₗᵢ[ℝ] ℝ := ((stdOrthonormalBasis ℝ W).reindex
        (finCongr (hd.trans (finrank_self ℝ).symm))).repr.trans
          (stdOrthonormalBasis ℝ ℝ).repr.symm
      obtain ⟨A,ha⟩ := supportLinear hk (e.symm 1)
      obtain ⟨C,hc⟩ := supportLinear hk (-e.symm 1)
      refine ⟨MultilinearMap.ofSubsingleton ℝ (Coord M) ℝ (0 : Fin 1) (A+C),?_⟩
      intro P hp
      change A (supportCoordinates M (P 0)) + C (supportCoordinates M (P 0)) = mixedVolume P
      rw [ha _ (hp 0),hc _ (hp 0),← intervalVol e,← mixedVolume_diagonal hd]
      exact congrArg mixedVolume (funext fun i => congrArg P (Subsingleton.elim (α := Fin 1) 0 i))
    · let D := fun i => Classical.choice (facetData hd hk ih i)
      obtain ⟨B,hb,_⟩ := build hd (Nat.one_le_iff_ne_zero.mpr h) hk D
      exact ⟨B,hb⟩

theorem extension : GFanMultilinearSpec.extension.{u} := by
  intro V _ _ _ _ _ n hd K hk
  obtain ⟨B,hb⟩ := existsForm n hd K hk
  exact ⟨B,⟨hb,symmetric hd hk hb⟩,fun _ h => unique hk h.1 hb⟩

theorem faces : GFanMultilinearSpec.faces.{u} := by
  intro V _ _ _ _ _ m hd hm K hk B hb
  let D := fun i => Classical.choice (facetData hd hk (existsForm m) i)
  obtain ⟨C,hc,eq⟩ := build hd hm hk D
  rw [unique hk hb hc]
  exact ⟨D,eq⟩

end A056.Geometry.FanVolume
