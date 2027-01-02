import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairInterpolation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalInterpolation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Admissible

noncomputable section
open Classical Filter Topology Set
open scoped ContDiff
namespace IndexGeometry.TOP08.Comparison
open Refinement PolyMetric Structures Interpolation
variable {E G F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [T2Space X]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ F]
  {A : Set (Patch X F)} {a : Patch X F} {B : Set X} {l : F →L[ℝ] ℝ} {V Q : Set F}
  {K L : Mesh E} {J : Mesh G} {f : E → X} {g : G → X} {P : Set E} {R : Set G}
  {j : E → G} {ε : ℝ}
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

/-- Both middle windows are boxes. Use lower endpoint −2 in each coordinate
except for the normal coordinate of the half-cube, where it is 0. -/
lemma box_poly {n : ℕ} (lo hi : Fin n → ℝ) (h : ∀ i, lo i ≤ hi i) :
    Poly (univ.pi (fun i => Icc (lo i) (hi i))) := by
  let T := fun i => ({lo i, hi i} : Set ℝ)
  have ht : (univ.pi T).Finite := Set.Finite.pi (fun i => (finite_singleton _).insert _)
  refine ⟨{ht.toFinset},finite_singleton _,?_⟩
  simp only [biUnion_singleton,hull,ht.coe_toFinset,convexHull_pi,T,convexHull_pair,
    segment_eq_Icc (h _)]

lemma lift_cont {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {D : Set Y} {p : Y → Z} (hp : IsEmbedding (D.domRestrict p))
    {q : W → Y} (hq : ∀ w, q w ∈ D) (hc : Continuous (p ∘ q)) : Continuous q := by
  let r : W → D := fun w => ⟨q w,hq w⟩
  have h : Continuous r := hp.isInducing.continuous_iff.mpr hc
  exact continuous_subtype_val.comp h

lemma inj {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {D : Set Y} {p : Y → Z} (hp : IsEmbedding (D.domRestrict p)) : InjOn p D :=
  fun x hx y hy h => congrArg Subtype.val (hp.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)

lemma open_image {U : Set G} (ho : IsOpen U) (p : U → G) (hc : Continuous p)
    (hi : Function.Injective p) : IsOpen (range p) := by
  let e := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin (Module.finrank ℝ G) → ℝ)
    (F := G) (by simp)).toHomeomorph
  let d : ↥(e ⁻¹' U) → U := fun x => ⟨e x,x.property⟩
  have hd : Continuous d := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have di : Function.Injective d := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  have ds : Function.Surjective d := fun y =>
    ⟨⟨e.symm y, by change e (e.symm _) ∈ U; simp⟩, Subtype.ext (e.apply_symm_apply _)⟩
  have h := Admissibility.open_range (ho.preimage e.continuous) (e.symm ∘ p ∘ d)
    (e.symm.continuous.comp (hc.comp hd)) (e.symm.injective.comp (hi.comp di))
  rw [range_comp, range_comp, ds.range_eq, image_univ] at h
  simpa using e.isOpenMap _ h

/-- In coordinates on a stratum the image is open. Along a path its preimage
is also closed by compactness of the entire source. -/
lemma stratum (ha : IsEmbedding (a.dom.domRestrict a.coord))
    (hf : IsEmbedding ((space K).domRestrict f)) (hs : SurjOn f (space K) univ)
    {h : E → X} (hh : IsEmbedding ((space K).domRestrict h))
    {U : Set G} (ho : IsOpen U) {r : G → F} (hr : IsEmbedding r)
    (hi : r '' U ⊆ a.coord '' a.dom)
    (hp : ∀ x ∈ space K, f x ∈ region a (r '' U) ↔ h x ∈ region a (r '' U))
    {b : unitInterval → X} (hc : Continuous b)
    (hb : ∀ t, b t ∈ region a (r '' U)) (he : b 1 ∈ h '' space K) :
    b 0 ∈ h '' space K := by
  have ext : ∀ u : U, ∃ x ∈ space K, f x ∈ a.dom ∧ a.coord (f x) = r u := by
    intro u
    obtain ⟨y,hy,eq⟩ := hi (mem_image_of_mem r u.property)
    obtain ⟨x,hx,rfl⟩ := hs (mem_univ y)
    exact ⟨x,hx,hy,eq⟩
  choose x hx hd eq using ext
  have xc : Continuous x := lift_cont hf hx (lift_cont ha hd
    ((hr.continuous.comp continuous_subtype_val).congr (fun u => (eq u).symm)))
  have m (u : U) := (hp _ (hx u)).mp ⟨hd u,u,u.property,(eq u).symm⟩
  choose p pm pe using fun u => (show ∃ v ∈ U, r v = a.coord (h (x u)) from (m u).2)
  have pc : Continuous p := hr.isInducing.continuous_iff.mpr (by
    have ch : Continuous (h ∘ x) := hh.continuous.comp (xc.subtype_mk hx)
    have ca : Continuous (a.coord ∘ h ∘ x) :=
      ha.continuous.comp (ch.subtype_mk (fun u => (m u).1))
    exact ca.congr fun u => (pe u).symm)
  have pi : Function.Injective p := by
    intro u v e
    have ex := inj hh (hx u) (hx v) (inj ha (m u).1 (m v).1
      ((pe u).symm.trans ((congrArg r e).trans (pe v))))
    exact Subtype.ext (hr.injective ((eq u).symm.trans
      ((congrArg (a.coord ∘ f) ex).trans (eq v))))
  choose q qm qe using fun t => (show ∃ v ∈ U, r v = a.coord (b t) from (hb t).2)
  have qc : Continuous q := hr.isInducing.continuous_iff.mpr (by
    have ca : Continuous (a.coord ∘ b) := ha.continuous.comp (hc.subtype_mk (fun t => (hb t).1))
    exact ca.congr fun t => (qe t).symm)
  have e : b ⁻¹' (h '' space K) = q ⁻¹' range p := by
    ext t
    constructor
    · rintro ⟨y,hy,ey⟩
      have em := hb t
      rw [← ey] at em
      obtain ⟨dy,u,hu,eu⟩ := (hp y hy).mpr em
      let z : U := ⟨u,hu⟩
      have ez := inj hf (hx z) hy (inj ha (hd z) dy ((eq z).trans eu))
      refine ⟨z,hr.injective ?_⟩
      rw [pe,qe,ez,ey]
    · rintro ⟨u,eu⟩
      refine ⟨x u,hx u,inj ha (m u).1 (hb t).1 ?_⟩
      rw [← pe,eu,qe]
  have cl : IsClopen (b ⁻¹' (h '' space K)) := by
    constructor
    · exact ((poly_space K).compact.image_of_continuousOn
        (continuousOn_iff_continuous_domRestrict.mpr hh.continuous)).isClosed.preimage hc
    · rw [e]; exact (open_image ho p pc pi).preimage qc
  change (0 : unitInterval) ∈ b ⁻¹' (h '' space K)
  rw [cl.eq_univ ⟨1,he⟩]; trivial

lemma strata_onto (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    (hf : IsEmbedding ((space K).domRestrict f)) (hs : SurjOn f (space K) univ)
    {h : E → X} (hh : IsEmbedding ((space K).domRestrict h))
    (path : ∀ x ∈ space K, f x ∈ a.dom → ∃ b : unitInterval → X, Continuous b ∧
      b 0 = f x ∧ b 1 = h x ∧ ∀ t, b t ∈ a.dom ∧
        (l (a.coord (b t)) = 0 ↔ l (a.coord (f x)) = 0))
    (fixed : ∀ x ∈ space K, f x ∉ a.dom → h x = f x) :
    SurjOn h (space K) univ := by
  intro y _
  obtain ⟨x,hx,rfl⟩ := hs (mem_univ y)
  by_cases d : f x ∈ a.dom
  swap
  · exact ⟨x,hx,fixed x hx d⟩
  obtain ⟨b,hb,b0,b1,bm⟩ := path x hx d
  rw [← b0]
  have aux : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      (r : G → F) (U : Set G), IsOpen U → IsEmbedding r → r '' U ⊆ a.coord '' a.dom →
      (∀ z ∈ a.dom, a.coord z ∈ r '' U ↔ (l (a.coord z) = 0 ↔ l (a.coord (f x)) = 0)) →
      b 0 ∈ h '' space K := by
    intro G _ _ _ r U ho hr hi iff'
    refine stratum (hA.2.1 a ha).2 hf hs hh ho hr hi ?_ hb
      (fun t => ⟨(bm t).1,(iff' _ (bm t).1).mpr (bm t).2⟩) ⟨x,hx,b1.symm⟩
    intro z hz
    by_cases dz : f z ∈ a.dom
    · obtain ⟨c,_,_,ce,cm⟩ := path z hz dz
      have m := cm 1
      rw [ce] at m
      simp only [region,mem_inter_iff,mem_preimage,dz,m.1,true_and,iff' _ dz,iff' _ m.1,m.2]
    rw [fixed z hz dz]
  have mem (z) (hz : z ∈ a.dom) : a.coord z ∈ V ∩ {y | 0 ≤ l y} :=
    w.image ▸ mem_image_of_mem a.coord hz
  by_cases eq : l (a.coord (f x)) = 0
  · let T := LinearMap.ker l.toLinearMap
    apply aux T Subtype.val (Subtype.val ⁻¹' V) (w.opened.preimage continuous_subtype_val)
      IsEmbedding.subtypeVal
    · rw [w.image]
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨hu,le_of_eq (show l u = 0 from u.property).symm⟩
    intro z hz
    simp only [eq,iff_true]
    exact ⟨by rintro ⟨u,_,e⟩; rw [← e]; exact u.property,
      fun h => ⟨⟨_,h⟩,(mem z hz).1,rfl⟩⟩
  apply aux F id (V ∩ {y | 0 < l y}) (w.opened.inter (isOpen_lt continuous_const l.continuous))
    IsEmbedding.id
  · rw [image_id,w.image]; exact fun z hy => ⟨hy.1,show 0 ≤ l z from le_of_lt hy.2⟩
  intro z hz
  rw [image_id]
  simp only [mem_inter_iff,(mem z hz).1,true_and,mem_ofPred_eq,eq,iff_false]
  exact ⟨ne_of_gt,fun h => lt_of_le_of_ne (mem z hz).2 (Ne.symm h)⟩

lemma domain_poly (hj : Piecewise P j) : Poly P := by
  obtain ⟨t,ht,e,_⟩ := hj
  exact ⟨t,ht,e⟩

lemma union_pl {S : Set E} (h : Piecewise P j) (g : Piecewise S j) : Piecewise (P ∪ S) j := by
  obtain ⟨t,ht,rfl,a⟩ := h
  obtain ⟨u,hu,rfl,b⟩ := g
  exact ⟨_,ht.union hu,by rw [biUnion_union],fun s hs => hs.elim (a s) (b s)⟩

lemma on_subdivision (K : Mesh E) (hj : Piecewise (space K) j) :
    ∃ L, Subdivision K L ∧ OnFaces L j := by
  obtain ⟨t,ht,e,a⟩ := hj
  let T := insert ∅ t
  have et : (⋃ s ∈ T, hull s) = space K := by simp [T,hull] at *; assumption
  have fam := family_hulls (ht.insert ∅)
  rw [et] at fam
  obtain ⟨L,el,hL⟩ := common E _ _ ((family_hulls K.fin).union fam)
  refine ⟨L,sub_of_respects el (fun s hs => (hL _ (.inl ⟨s,hs,rfl⟩)).1),?_⟩
  intro s hs
  obtain ⟨u,hu,sub⟩ := cover_face (T := T) (g := hull) hs
    (fun u hu => (hL _ (.inr ⟨u,hu,rfl⟩)).1) (et.trans el.symm) ⟨∅,mem_insert _ _⟩
  rcases hu with rfl|hu
  · exact ⟨0,fun x hx => by simpa [hull] using sub hx⟩
  obtain ⟨b,hb⟩ := a u hu
  exact ⟨b,hb.mono sub⟩

lemma inverse_pl (hj : Piecewise P j) (hb : BijOn j P R) :
    Piecewise R (Function.invFunOn j P) := by
  obtain ⟨K,e,_⟩ := common E P ∅ ⟨domain_poly hj,finite_empty,by simp⟩
  subst P
  obtain ⟨L,sub,a⟩ := on_subdivision K hj
  rw [← sub.1] at hb ⊢
  let i := Function.invFunOn j (space L)
  obtain ⟨p,ap,hp⟩ := interpolate (pushMesh a hb.injOn) i
  have er := (space_push a hb.injOn).trans hb.image_eq
  refine ⟨_,(pushMesh a hb.injOn).fin,er,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨b,hb'⟩ := ap _ (show s.image j ∈ (pushMesh a hb.injOn).faces from ⟨s,hs,rfl⟩)
  obtain ⟨c,hc⟩ := a s hs
  have inv : EqOn (b.comp c) (AffineMap.id ℝ E) (s : Set E) := by
    intro v hv
    have hm : j v ∈ s.image j := Finset.mem_image_of_mem j hv
    have hx := subset_convexHull ℝ (s : Set E) hv
    change b (c v) = v
    rw [← hc hx,← hb' (subset_convexHull ℝ _ hm), hp _ ⟨s,hs,rfl⟩ _ hm]
    exact hb.injOn.leftInvOn_invFunOn (in_space hs hx)
  refine ⟨b,?_⟩
  rw [← OnFaces.image a hs]
  rintro _ ⟨x,hx,rfl⟩
  rw [hb.injOn.leftInvOn_invFunOn (in_space hs hx),hc hx]
  exact (AffineMap.eqOn_affineSpan inv (convexHull_subset_affineSpan _ hx)).symm

lemma pull_mesh (K : Mesh E) (J : Mesh G) (hj : Piecewise (space K) j)
    (into : MapsTo j (space K) (space J)) :
    ∃ L, Subdivision K L ∧ ∀ s ∈ L.faces, ∃ t ∈ J.faces, MapsTo j (hull s) (hull t) := by
  let D := fun t => space K ∩ j ⁻¹' hull t
  have fam : Family (space K) (D '' J.faces) := by
    refine ⟨poly_space K,J.fin.image _,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨inverseImage E G _ _ _ hj (poly_hull t),inter_subset_left⟩
  obtain ⟨L,el,hL⟩ := common E _ _ ((family_hulls K.fin).union fam)
  have e : (⋃ t ∈ J.faces, D t) = space L := by
    rw [el]
    refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨t,ht,hm⟩ := mem_iUnion₂.mp (into hx)
    exact mem_iUnion₂.mpr ⟨t,ht,hx,hm⟩
  refine ⟨L,sub_of_respects el (fun s hs => (hL _ (.inl ⟨s,hs,rfl⟩)).1),?_⟩
  intro s hs
  obtain ⟨t,ht,hm⟩ := cover_face hs (fun t ht => (hL _ (.inr ⟨t,ht,rfl⟩)).1) e ⟨∅,J.empty⟩
  exact ⟨t,ht,fun _ hx => (hm hx).2⟩

lemma compose_pl {p : G → F} (hj : Piecewise P j) (hp : Piecewise R p)
    (into : MapsTo j P R) : Piecewise P (p ∘ j) := by
  obtain ⟨K,e,_⟩ := common E P ∅ ⟨domain_poly hj,finite_empty,by simp⟩
  obtain ⟨J,d,_⟩ := common G R ∅ ⟨domain_poly hp,finite_empty,by simp⟩
  subst P R
  obtain ⟨L,sub,aj⟩ := on_subdivision K hj
  obtain ⟨N,sn,ap⟩ := on_subdivision J hp
  rw [← sub.1,← sn.1] at into
  rw [← sub.1] at hj
  obtain ⟨M,sm,hm⟩ := pull_mesh L N hj into
  refine ⟨_,M.fin,sm.1.trans sub.1,?_⟩
  intro s hs
  obtain ⟨u,hu,h⟩ := sm.2.1 s hs
  obtain ⟨t,ht,k⟩ := hm s hs
  obtain ⟨b,hb⟩ := aj u hu
  obtain ⟨c,hc⟩ := ap t ht
  exact ⟨c.comp b,fun x hx => (hc (k hx)).trans (congrArg c (hb (h hx)))⟩

lemma pl_eq {i : E → G} (h : Piecewise P j) (e : EqOn i j P) : Piecewise P i := by
  obtain ⟨t,ht,rfl,a⟩ := h
  refine ⟨_,ht,rfl,?_⟩
  intro s hs
  obtain ⟨b,hb⟩ := a s hs
  exact ⟨b,fun x hx => (e (mem_iUnion₂.mpr ⟨s,hs,hx⟩)).trans (hb hx)⟩

lemma join_union {S : Set E} {T : Set G} {i : E → G}
    (old : Joined P R f g j) (new : Joined S T f g i) (hfinj : InjOn f (P ∪ S)) (hg : InjOn g (R ∪ T)) :
    ∃ k, EqOn k j P ∧ Joined (P ∪ S) (R ∪ T) f g k := by
  let k := P.piecewise j i
  have e : EqOn k j P := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have d : EqOn k i S := by
    intro x hx
    by_cases h : x ∈ P
    · rw [e h]
      exact hg (.inl (old.2.1.mapsTo h)) (.inr (new.2.1.mapsTo hx))
        ((old.2.2 h).symm.trans (new.2.2 hx))
    exact piecewise_eq_of_notMem _ _ _ h
  have h1 : BijOn k P R := old.2.1.congr e.symm
  have h2 : BijOn k S T := new.2.1.congr d.symm
  have eq : EqOn f (g ∘ k) (P ∪ S) := by
    rintro x (hx|hx)
    · simp only [Function.comp_apply,e hx]; exact old.2.2 hx
    · simp only [Function.comp_apply,d hx]; exact new.2.2 hx
  -- Injectivity on the union uses injectivity of the first parametrization.
  refine ⟨k,e,union_pl (pl_eq old.1 e) (pl_eq new.1 d),
    ⟨fun x hx => hx.elim (fun h => .inl (h1.mapsTo h)) (fun h => .inr (h2.mapsTo h)),?_,?_⟩,eq⟩
  · intro x hx y hy he
    exact hfinj hx hy ((eq hx).trans ((congrArg g he).trans (eq hy).symm))
  · rw [SurjOn,image_union,h1.image_eq,h2.image_eq]

lemma admissible_sub (h : Admissible A K f) (s : Subdivision K L) : Admissible A L f := by
  refine ⟨by rw [s.1]; exact h.1, fun a ha => ⟨by rw [s.1]; exact (h.2 a ha).1,?_⟩⟩
  intro t ht x hx d
  obtain ⟨u,hu,sub⟩ := s.2.1 t ht
  exact RegularAt.restrict ((h.2 a ha).2 u hu x (sub hx) d) sub EventuallyEq.rfl

lemma step_sub {H : ℝ → E → X} {M : Mesh E} (h : Step A a B Q K L f H ε)
    (s : Subdivision L M) : Step A a B Q K M f H ε := by
  refine ⟨subdiv_trans h.sub s,h.start,h.cont,fun t ht =>
    ⟨admissible_sub (h.slices t ht).1 s,(h.slices t ht).2⟩,?_,
    Full.refine h.boundary s,h.affine,h.onto⟩
  obtain ⟨D,hc,hd,hD⟩ := h.small
  refine ⟨D,hc,hd,?_⟩
  intro t ht
  obtain ⟨u,⟨c,v,d⟩,e⟩ := hD t ht
  refine ⟨u,⟨by rw [s.1]; exact c,by rw [s.1]; exact v,?_⟩,e⟩
  intro b hb x hx
  obtain ⟨r,hr,sub⟩ := s.2.1 b hb
  obtain ⟨p,⟨cp,ep⟩,bp⟩ := d r hr x (sub hx)
  exact ⟨p,⟨cp,ep.filter_mono (nhdsWithin_mono x sub)⟩,fun y hy => bp y (directions_mono sub hy)⟩

lemma finish {N : Mesh G} {H : ℝ → E → X} {I : ℝ → G → X}
    (hA : ChartFamily A) (ha : a ∈ A) (p : P ⊆ space K) (r : R ⊆ space J)
    (hj : Piecewise P j) (bj : BijOn j P R)
    (h : Step A a B Q K L f H ε) (i : Step A a B Q J N g I ε)
    (eq : EqOn (H 1) (I 1 ∘ j) P) :
    ∃ L' N' k, Step A a B Q K L' f H ε ∧ Step A a B Q J N' g I ε ∧ EqOn k j P ∧
      let P' := P ∪ tiles K (H 1) a Q
      let R' := R ∪ tiles J (I 1) a Q
      Joined P' R' (H 1) (I 1) k ∧ Full L' P' ∧ Full N' R' ∧ Matched L' N' P' R' k := by
  let S := tiles K (H 1) a Q
  let T := tiles J (I 1) a Q
  let d := Function.invFunOn (a.coord ∘ I 1) T
  have bd : BijOn d Q T := ⟨i.onto.surjOn.mapsTo_invFunOn,
    i.onto.invOn_invFunOn.2.injOn,i.onto.invOn_invFunOn.1.surjOn i.onto.mapsTo⟩
  have new : Joined S T (H 1) (I 1) (d ∘ (a.coord ∘ H 1)) := by
    refine ⟨compose_pl h.affine (inverse_pl i.affine i.onto) h.onto.mapsTo,bd.comp h.onto,?_⟩
    intro x hx
    exact inj (hA.2.1 a ha).2 hx.2.1 (bd.mapsTo (h.onto.mapsTo hx)).2.1
      (i.onto.invOn_invFunOn.2 (h.onto.mapsTo hx)).symm
  have s : P ∪ S ⊆ space L := by rw [h.sub.1]; exact union_subset p inter_subset_left
  have t : R ∪ T ⊆ space N := by rw [i.sub.1]; exact union_subset r inter_subset_left
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨k,ek,hk⟩ := join_union ⟨hj,bj,eq⟩ new ((inj (h.slices 1 one).1.1).mono s)
    ((inj (i.slices 1 one).1.1).mono t)
  obtain ⟨L',N',el,en,fl,fn,ul,un,m⟩ := simultaneous E G _ _ _ _ _ _ _
    (family_hulls L.fin) (family_hulls N.fin) s t hk.1 hk.2.1
  exact ⟨L',N',k,step_sub h (sub_of_respects el fun b hb => (fl _ ⟨b,hb,rfl⟩).1),
    step_sub i (sub_of_respects en fun b hb => (fn _ ⟨b,hb,rfl⟩).1),ek,hk,ul,un,m⟩

lemma extend_affine (h : Full K P) (a : ∀ s ∈ part K P, ∃ b : E →ᵃ[ℝ] G, EqOn j b (hull s)) :
    ∃ i, OnFaces K i ∧ EqOn i j P := by
  obtain ⟨i,hi,ei⟩ := interpolate K j
  refine ⟨i,hi,?_⟩
  intro x hx
  obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp (h.1.symm ▸ hx : x ∈ ⋃ s ∈ part K P, hull s)
  obtain ⟨b,hb⟩ := a s hs
  obtain ⟨c,hc⟩ := hi s hs.1
  rw [hc hm,hb hm]
  apply AffineMap.eqOn_affineSpan (s := (s : Set E)) _ (convexHull_subset_affineSpan _ hm)
  intro v hv
  have hv' := subset_convexHull ℝ (s : Set E) hv
  rw [← hc hv',← hb hv',ei s hs.1 v hv]

lemma lift_data (K : Mesh E) (D : Set E) (hd : Poly D) (ds : D ⊆ space K)
    (h : Piecewise P j) (p : P ⊆ space K) :
    ∃ (L : Mesh E) (i : E → G) (u : E → ℝ), Subdivision K L ∧ Full L D ∧
      OnFaces L i ∧ EqOn i j P ∧ OnFaces L u ∧ ∀ x ∈ space L, u x = 0 ↔ x ∈ P := by
  obtain ⟨T,ht,et,at'⟩ := h
  have fam : Family (space K) (hull '' T) := by
    refine ⟨poly_space K,ht.image _,?_⟩
    rintro _ ⟨t,hT,rfl⟩
    exact ⟨poly_hull t,fun x hx => p (et ▸ mem_iUnion₂.mpr ⟨t,hT,hx⟩)⟩
  obtain ⟨L,el,hL⟩ := common E _ _ ((((family_hulls K.fin).union fam).insert hd ds).insert
    ⟨T,ht,et⟩ p)
  have sub := sub_of_respects (K := K) el fun s hs =>
    (hL _ (.inr (.inr (.inl ⟨s,hs,rfl⟩)))).1
  have full := hL P (.inl rfl)
  have ext : ∀ s ∈ part L P, ∃ b : E →ᵃ[ℝ] G, EqOn j b (hull s) := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact ⟨0,by simp [hull]⟩
    have hm := hs.2 (s.centroid_mem_convexHull hn)
    rw [← et] at hm
    obtain ⟨t,ht',hm⟩ := mem_iUnion₂.mp hm
    obtain ⟨b,hb⟩ := at' t ht'
    exact ⟨b,hb.mono (hull_of_centroid_mem
      (hL _ (.inr (.inr (.inr ⟨t,ht',rfl⟩)))).1 hs.1 hn hm)⟩
  obtain ⟨i,hi,ei⟩ := extend_affine full ext
  obtain ⟨u,hu,eu⟩ := interpolate L (fun x => if x ∈ P then (0 : ℝ) else 1)
  refine ⟨L,i,u,sub,hL _ (.inr (.inl rfl)),hi,ei,hu,?_⟩
  intro x hx
  obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp hx
  apply (vertex_height (height := ContinuousLinearMap.id ℝ ℝ) hs full hu _ hm).2
  intro v hv
  simp only [ContinuousLinearMap.id_apply,eu s hs v hv]
  split <;> simp_all only [le_refl,iff_self,zero_le_one,one_ne_zero,and_self]

lemma poly_union {D : Set E} (p : Poly P) (d : Poly D) : Poly (P ∪ D) := by
  obtain ⟨t,ht,rfl⟩ := p
  obtain ⟨u,hu,rfl⟩ := d
  exact ⟨_,ht.union hu,by rw [biUnion_union]⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
structure Side (K : Mesh E) (f : E → X) (B : Set X) (e : E → Z) (d : Z →L[ℝ] E) : Prop where
  aff : OnFaces K e
  left : LeftInvOn d e (space K)
  edge : Full K (space K ∩ f ⁻¹' B)

lemma Side.pl {e : E → Z} {d : Z →L[ℝ] E} (s : Side K f B e d) :
    Piecewise (space K) e := ⟨_,K.fin,rfl,s.aff⟩

lemma Side.bd {e : E → Z} {d : Z →L[ℝ] E} (s : Side K f B e d) :
    Poly (e '' (space K ∩ f ⁻¹' B)) :=
  Poly.image ⟨_,K.fin.subset (show part K (space K ∩ f ⁻¹' B) ⊆ K.faces from fun _ h => h.1),
    s.edge.1,fun t ht => s.aff t ht.1⟩

/-- Extend the two directions of the PL match over the vertices. Embed the
sources as graphs in a product, using one extra coordinate to separate the
first graph from the second away from the prescribed part. -/
lemma glue_lifts (b : Poly (space K ∩ f ⁻¹' B)) (c : Poly (space J ∩ g ⁻¹' B))
    (p : P ⊆ space K) (r : R ⊆ space J) (h : Joined P R f g j) :
    ∃ (L : Mesh E) (N : Mesh G) (e : E → E × G × ℝ) (i : G → E × G × ℝ),
      Subdivision K L ∧ Subdivision J N ∧
      Side L f B e (ContinuousLinearMap.fst ℝ E (G × ℝ)) ∧
      Side N g B i ((ContinuousLinearMap.fst ℝ G ℝ).comp (ContinuousLinearMap.snd ℝ E (G × ℝ))) ∧
      EqOn e (i ∘ j) P ∧ ∀ x ∈ space L, ∀ y ∈ space N, e x = i y → f x = g y := by
  obtain ⟨L,m,u,sl,bl,am,em,au,eu⟩ := lift_data K _ b inter_subset_left h.1 p
  obtain ⟨N,n,_,sn,bn,an,en,_⟩ := lift_data J _ c inter_subset_left (inverse_pl h.1 h.2.1) r
  refine ⟨L,N,fun x => (x,m x,u x),fun y => (n y,y,0),sl,sn,
    ⟨?_,fun _ _ => rfl,by rw [← sl.1] at bl; exact bl⟩,
    ⟨?_,fun _ _ => rfl,by rw [← sn.1] at bn; exact bn⟩,?_,?_⟩
  · intro s hs
    obtain ⟨a,ha⟩ := am s hs
    obtain ⟨b,hb⟩ := au s hs
    exact ⟨(AffineMap.id ℝ E).prod (a.prod b),fun x hx => by simp [ha hx,hb hx]⟩
  · intro s hs
    obtain ⟨a,ha⟩ := an s hs
    exact ⟨a.prod ((AffineMap.id ℝ G).prod (0 : G →ᵃ[ℝ] ℝ)),fun x hx => by simp [ha hx]⟩
  · intro x hx
    simp only [Function.comp_apply,en (h.2.1.mapsTo hx),h.2.1.invOn_invFunOn.1 hx,em hx,
      (eu x (sl.1.symm ▸ p hx)).mpr hx]
  intro x hx y _ he
  have hp := (eu x hx).mp (congrArg (fun z : E × G × ℝ => z.2.2) he)
  have ey : j x = y := (em hp).symm.trans (congrArg (fun z : E × G × ℝ => z.2.1) he)
  rw [← ey]; exact h.2.2 hp

variable {e : E → Z} {i : G → Z} {d : Z →L[ℝ] E} {c : Z →L[ℝ] G}
  {m : Z → X} {M : Mesh Z} {U C D : Set Z}

lemma Side.cont (s : Side K f B e d) (hf : Admissible A K f)
    (eq : EqOn (m ∘ e) f (space K)) : ContinuousOn m (e '' space K) := by
  apply ContinuousOn.congr ((continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous).comp
    d.continuous.continuousOn (s.left.mapsTo (show SurjOn e (space K) (e '' space K) from Subset.rfl)))
  rintro _ ⟨x,hx,rfl⟩
  simpa only [Function.comp_apply,s.left hx] using eq hx

lemma Side.smooth (s : Side K f B e d) (hf : Admissible A K f) (ha : a ∈ A)
    (eq : EqOn (m ∘ e) f (space K)) {t : Finset E} (ht : t ∈ K.faces)
    {S : Set Z} (sub : S ⊆ e '' hull t) {z : Z} (hz : z ∈ S) (hd : m z ∈ a.dom) :
    ∃ p, ExtensionAt S (a.coord ∘ m) z p := by
  have mp : MapsTo d S (hull t) := (s.left.mono (in_space ht)).mapsTo sub
  have er : EqOn m (f ∘ d) S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := sub hx
    rw [Function.comp_apply,s.left (in_space ht hy)]
    exact eq (in_space ht hy)
  rw [er hz] at hd
  obtain ⟨p,⟨cp,ep⟩,_⟩ := (hf.2 a ha).2 t ht _ (mp hz) hd
  refine ⟨p ∘ d,?_,?_⟩
  · filter_upwards [d.continuous.continuousAt.eventually cp] with y hy
    exact hy.comp y d.contDiff.contDiffAt
  filter_upwards [self_mem_nhdsWithin,(d.continuous.continuousWithinAt.tendsto_nhdsWithin mp).eventually ep]
    with y hy hy'
  exact (congrArg a.coord (er hy)).trans hy'

lemma region_compact (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q) :
    IsCompact (region a Q) := by
  have hq := (hA.2.1 a ha).2.isInducing.isCompact_preimage' w.poly.compact (by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := w.inside hy
    exact ⟨⟨x,hx⟩,rfl⟩)
  convert hq.image continuous_subtype_val using 1
  ext x
  exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩

lemma glue_chart (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    (hf : Admissible A K f) (hg : Admissible A J g)
    (s : Side K f B e d) (t : Side J g B i c)
    (agree : ∀ x ∈ space K, ∀ y ∈ space J, e x = i y → f x = g y) :
    ∃ (M : Mesh Z) (m : Z → X) (U D : Set Z),
      space M = e '' space K ∪ i '' space J ∧ EqOn (m ∘ e) f (space K) ∧
      EqOn (m ∘ i) g (space J) ∧ (∀ z ∈ space M, z ∈ U ↔ m z ∈ a.dom) ∧
      LocalData M (a.coord ∘ m) U (space M ∩ m ⁻¹' region a Q) D V l := by
  let m := (e '' space K).piecewise (f ∘ d) (g ∘ c)
  have ef : EqOn (m ∘ e) f (space K) := by
    intro x hx
    simp [m,mem_image_of_mem e hx,s.left hx]
  have eg : EqOn (m ∘ i) g (space J) := by
    intro y hy
    by_cases h : i y ∈ e '' space K
    · obtain ⟨x,hx,ex⟩ := h
      rw [Function.comp_apply,← ex]
      exact (ef hx).trans (agree x hx y hy ex)
    simp [m,h,t.left hy]
  let W := e '' space K ∪ i '' space J
  have pw : Poly W := poly_union (Poly.image s.pl) (Poly.image t.pl)
  have cm : ContinuousOn m W := (s.cont hf ef).union_of_isClosed (t.cont hg eg)
    (Poly.image s.pl).compact.isClosed (Poly.image t.pl).compact.isClosed
  obtain ⟨U,ho,hu⟩ := continuousOn_iff'.mp cm _ (hA.2.1 a ha).1
  have dom : ∀ z ∈ W, z ∈ U ↔ m z ∈ a.dom := by
    intro z hz
    exact ⟨fun h => (show z ∈ m ⁻¹' a.dom ∩ W from hu.symm ▸ ⟨h,hz⟩).1,
      fun h => (show z ∈ U ∩ W from hu ▸ ⟨h,hz⟩).1⟩
  let D := if l = 0 then W else W ∩ m ⁻¹' B
  have pd : Poly D := by
    unfold D
    split
    · exact pw
    have eq : W ∩ m ⁻¹' B = e '' (space K ∩ f ⁻¹' B) ∪ i '' (space J ∩ g ⁻¹' B) := by
      ext z
      constructor
      · rintro ⟨(⟨x,hx,rfl⟩|⟨y,hy,rfl⟩),hz⟩
        · exact .inl ⟨x,⟨hx,show f x ∈ B by rw [← ef hx]; exact hz⟩,rfl⟩
        · exact .inr ⟨y,⟨hy,show g y ∈ B by rw [← eg hy]; exact hz⟩,rfl⟩
      rintro (⟨x,⟨hx,hb⟩,rfl⟩|⟨y,⟨hy,hb⟩,rfl⟩)
      · exact ⟨.inl ⟨x,hx,rfl⟩,show (m ∘ e) x ∈ B by rw [ef hx]; exact hb⟩
      · exact ⟨.inr ⟨y,hy,rfl⟩,show (m ∘ i) y ∈ B by rw [eg hy]; exact hb⟩
    rw [eq]; exact poly_union s.bd t.bd
  let R := pushMesh s.aff s.left.injOn
  let T := pushMesh t.aff t.left.injOn
  have er : space R = e '' space K := space_push _ _
  have et : space T = i '' space J := space_push _ _
  have ew : (⋃ u ∈ R.faces ∪ T.faces, hull u) = W := by
    rw [biUnion_union]; exact congrArg₂ (· ∪ ·) er et
  have fam := family_hulls (R.fin.union T.fin)
  rw [ew] at fam
  obtain ⟨M,em,hm⟩ := common Z _ _ (fam.insert pd (by unfold D; split; exact Subset.rfl; exact inter_subset_left))
  have dM : ∀ z ∈ space M, z ∈ U ↔ m z ∈ a.dom := em.symm ▸ dom
  refine ⟨M,m,U,D,em,ef,eg,dM,ho,w.opened,?_,?_,hm _ (.inl rfl),?_,?_,?_,?_,?_⟩
  · rw [em]; exact (pw.compact.inter_right (cm.preimage_isClosed_of_isClosed pw.compact.isClosed
      (region_compact hA ha w).isClosed)) |>.of_isClosed_subset
        (cm.preimage_isClosed_of_isClosed pw.compact.isClosed (region_compact hA ha w).isClosed)
        (fun _ h => ⟨h.1,h⟩)
  · exact fun z hz => ⟨hz.1,(dM z hz.1).mpr hz.2.1⟩
  · rw [em]
    exact (continuousOn_iff_continuous_domRestrict.mpr (hA.2.1 a ha).2.continuous).comp
      (cm.mono inter_subset_left) (fun z hz => (dom z hz.1).mp hz.2)
  · intro z hz
    exact (show a.coord (m z) ∈ V ∩ {y | 0 ≤ l y} from
      w.image ▸ mem_image_of_mem a.coord ((dM z hz.1).mp hz.2)).1
  · intro z hz
    exact (show a.coord (m z) ∈ V ∩ {y | 0 ≤ l y} from
      w.image ▸ mem_image_of_mem a.coord ((dM z hz.1).mp hz.2)).2
  · intro z hz
    have zw : z ∈ W := em ▸ hz.1
    by_cases hl : l = 0
    · simp [D,hl,zw]
    simp [D,hl,zw,w.edge _ ((dM z hz.1).mp hz.2)]
  intro u hu z hz
  obtain ⟨v,hv,sub⟩ := cover_face (g := hull) (T := R.faces ∪ T.faces) hu
    (fun v hv => (hm _ (.inr ⟨v,hv,rfl⟩)).1) (ew.trans em.symm) ⟨∅,.inl R.empty⟩
  have hd := (dM z (in_space hu hz.1)).mp hz.2
  rcases hv with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
  · rw [← OnFaces.image s.aff hb] at sub
    obtain ⟨p,cp,ep⟩ := s.smooth hf ha ef hb sub hz.1 hd
    exact ⟨p,cp,ep.symm⟩
  rw [← OnFaces.image t.aff hb] at sub
  obtain ⟨p,cp,ep⟩ := t.smooth hg ha eg hb sub hz.1 hd
  exact ⟨p,cp,ep.symm⟩

lemma restrict_pl {S : Set E} (h : Piecewise P j) (hp : Poly S) (hs : S ⊆ P) :
    Piecewise S j := by
  obtain ⟨K,ek,_⟩ := common E _ ∅ ⟨domain_poly h,finite_empty,by simp⟩
  subst P
  obtain ⟨L,sl,al⟩ := on_subdivision K h
  obtain ⟨M,em,hm⟩ := common E _ _ ((family_hulls L.fin).insert hp (show S ⊆ space L from sl.1.symm ▸ hs))
  have sub := sub_of_respects (K := L) em fun t ht => (hm _ (.inr ⟨t,ht,rfl⟩)).1
  refine ⟨part M S,M.fin.subset fun _ h => h.1,(hm _ (.inl rfl)).1,?_⟩
  intro s h
  obtain ⟨t,ht,st⟩ := sub.2.1 s h.1
  obtain ⟨a,ha⟩ := al t ht
  exact ⟨a,ha.mono st⟩

def update (a : Patch X F) (m : Z → X) (v : ℝ → Z → F) (t : ℝ) (z : Z) : X :=
  if m z ∈ a.dom then
    if h : ∃ y ∈ a.dom, a.coord y = a.coord (m z) + v t z then h.choose else m z
  else m z

structure Motion (M N : Mesh Z) (m : Z → X) (a : Patch X F) (l : F →L[ℝ] ℝ)
    (Q : Set F) (S : Set Z) (v : ℝ → Z → F) (δ : ℝ) : Prop where
  sub : Subdivision M N
  zero : ∀ z ∈ space M, v 0 z = 0
  cont : ContinuousOn (fun z : ℝ × Z => v z.1 z.2) (Icc 0 1 ×ˢ space M)
  sm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ N.faces, Small (hull s) (v t) δ
  change : ∀ t ∈ Icc (0 : ℝ) 1, Changed (space M) S a m (update a m v t) (v t)
  strata : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S,
    l (a.coord (update a m v t z)) = 0 ↔ l (a.coord (m z)) = 0
  pl : Piecewise (tiles M (update a m v 1) a Q) (a.coord ∘ update a m v 1)

/-- The cutoff is independent of the tolerance. Fix its support first so that
both stability thresholds can be chosen before the final interpolation. -/
lemma shared (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    (dom : ∀ z ∈ space M, z ∈ U ↔ m z ∈ a.dom)
    (h : LocalData M (a.coord ∘ m) U (space M ∩ m ⁻¹' region a Q) D V l) :
    ∃ S : Set Z, IsCompact S ∧ S ⊆ space M ∩ m ⁻¹' a.dom ∧
      ∀ ε : ℝ, 0 < ε → ∃ N v, Motion M N m a l Q S v ε := by
  obtain ⟨_,χ,_,hχ⟩ := localInterpolation Z F _ _ _ _ _ _ _ h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨W,ho,hw,ew⟩,⟨S,hc,hs,es⟩,_⟩ := hχ 1 zero_lt_one
  have sd : S ⊆ space M ∩ m ⁻¹' a.dom :=
    fun z hz => ⟨(hs hz).1,(dom z (hs hz).1).mp (hs hz).2⟩
  refine ⟨S,hc,sd,?_⟩
  intro ε he
  have dis : Q ⊆ ((a.coord ∘ m) '' (S \ W))ᶜ := by
    rintro _ hy ⟨z,⟨hz,hn⟩,rfl⟩
    exact hn (hw ⟨(sd hz).1,(sd hz).2,hy⟩)
  obtain ⟨ρ,hρ,sep⟩ := w.poly.compact.exists_thickening_subset_open
    ((hc.diff ho).image_of_continuousOn (h.cont.mono (sdiff_subset.trans hs))).isClosed.isOpen_compl dis
  obtain ⟨N,p,_,_,_,_,sub,_,ac,_,_,_,_,ap,_,ct,sm⟩ := hχ (min ε ρ) (lt_min he hρ)
  let v := move (a.coord ∘ m) p χ
  let H := update a m v
  have inside (t) (ht : t ∈ Icc (0 : ℝ) 1) (z) (hz : z ∈ S) :
      H t z ∈ a.dom ∧ a.coord (H t z) = a.coord (m z) + v t z := by
    have mem : ∃ y ∈ a.dom, a.coord y = a.coord (m z) + v t z := by
      change _ ∈ a.coord '' a.dom
      rw [w.image]
      exact ⟨((sm t ht).2 z (hs hz)).1,((sm t ht).2 z (hs hz)).2.1⟩
    simp only [H,update,ite_eq_left (show m z ∈ a.dom from (sd hz).2),dite_eq_left mem]
    exact mem.choose_spec
  have ch (t) (ht : t ∈ Icc (0 : ℝ) 1) : Changed (space M) S a m (H t) (v t) := by
    refine ⟨?_,inside t ht⟩
    intro z hz
    have ez : v t z = 0 := by simp [v,move,es hz]
    refine ⟨ez,?_⟩
    by_cases hd : m z ∈ a.dom
    · have mem : ∃ y ∈ a.dom, a.coord y = a.coord (m z) + v t z :=
        ⟨m z,hd,by rw [ez,add_zero]⟩
      simp only [H,update,ite_eq_left hd,dite_eq_left mem]
      exact inj (hA.2.1 a ha).2 mem.choose_spec.1 hd (by rw [mem.choose_spec.2,ez,add_zero])
    -- Outside the chart coordinates need not be injective.
    simp [H,update,hd]
  refine ⟨N,v,sub,fun z _ => by simp [v,move],ct,?_,ch,?_,?_⟩
  · intro t ht s hs' z hz
    obtain ⟨val,b,cb,eb,db⟩ := (sm t ht).1 s hs' z hz
    exact ⟨lt_of_lt_of_le val (min_le_left _ _),b,cb,eb,lt_of_lt_of_le db (min_le_left _ _)⟩
  · intro t ht z hz
    rw [(inside t ht z hz).2]
    exact ((sm t ht).2 z (hs hz)).2.2.trans (h.boundary z (hs hz)).symm
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have plateau (z) (hz : z ∈ space M) (eq : χ z = 1) :
      H 1 z ∈ a.dom ∧ a.coord (H 1 z) = p z := by
    have mem : z ∈ S := by
      by_contra hn
      exact one_ne_zero (eq.symm.trans (es ⟨hz,hn⟩))
    obtain ⟨hd,ee⟩ := inside 1 one z mem
    exact ⟨hd,by rw [ee]; simp [v,move,eq]⟩
  have hit (z) (hz : z ∈ tiles M (H 1) a Q) : χ z = 1 := by
    by_cases hm : z ∈ S
    · apply ew
      refine ⟨hz.1,?_⟩
      by_contra hn
      obtain ⟨s,ht,hx⟩ := mem_iUnion₂.mp (show z ∈ space N from sub.1.symm ▸ hz.1)
      have bd := ((sm 1 one).1 s ht z hx).1
      apply sep (a := a.coord (m z)) _ ⟨z,⟨hm,hn⟩,rfl⟩
      apply Metric.mem_thickening_iff.mpr
      refine ⟨a.coord (H 1 z),hz.2.2,?_⟩
      rw [dist_comm,(inside 1 one z hm).2,dist_eq_norm,add_sub_cancel_left]
      exact lt_of_lt_of_le bd (min_le_right _ _)
    have eq := ((ch 1 one).1 z ⟨hz.1,hm⟩).2
    exact ew ⟨hz.1,hw ⟨hz.1,show m z ∈ region a Q by rw [← eq]; exact hz.2⟩⟩
  have pc : Piecewise (space M) χ := ⟨_,N.fin,sub.1,ac⟩
  have pp : Piecewise (space M) p := ⟨_,N.fin,sub.1,ap⟩
  have pol := inverseImage Z ℝ _ {1} _ pc
    ⟨{({1} : Finset ℝ)},finite_singleton _,by simp [hull]⟩
  have eq : tiles M (H 1) a Q = (space M ∩ χ ⁻¹' {1}) ∩ p ⁻¹' Q := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨hz.1,hit z hz⟩,show p z ∈ Q by rw [← (plateau z hz.1 (hit z hz)).2]; exact hz.2.2⟩
    rintro ⟨⟨hm,he⟩,hq⟩
    exact ⟨hm,(plateau z hm he).1,show a.coord (H 1 z) ∈ Q by rw [(plateau z hm he).2]; exact hq⟩
  have pt : Poly (tiles M (H 1) a Q) := eq.symm ▸
    inverseImage Z F _ _ _ (restrict_pl pp pol inter_subset_left) w.poly
  exact pl_eq (restrict_pl pp pt inter_subset_left) (fun z hz => (plateau z hz.1 (hit z hz)).2)

variable {N : Mesh Z} {v : ℝ → Z → F} {S : Set Z} {δ : ℝ}

/-- Bound the differentials of the finitely many affine lifts once, before
pulling the fine interpolation mesh back by the lift. -/
lemma small_pull (s : Side K f B e d) (into : MapsTo e (space K) (space M)) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : Mesh Z) (v : ℝ → Z → F),
      Motion M N m a l Q S v δ → ∃ L, Subdivision K L ∧
        ∀ t ∈ Icc (0 : ℝ) 1, SmallChange L (v t ∘ e) ε := by
  choose! b eb using s.aff
  let T := fun r => (b r).linear.toContinuousLinearMap
  obtain ⟨c,hc⟩ := (K.fin.image (fun r => ‖T r‖)).bddAbove
  let C := max c 1
  have c1 : 1 ≤ C := le_max_right _ _
  have cp := zero_lt_one.trans_le c1
  let δ := ε / C
  have dp : 0 < δ := div_pos he cp
  have de : δ ≤ ε := div_le_self he.le c1
  refine ⟨δ,dp,?_⟩
  intro N v h
  have ei : MapsTo e (space K) (space N) := by rw [h.sub.1]; exact into
  obtain ⟨L,sl,hl⟩ := pull_mesh K N s.pl ei
  refine ⟨L,sl,?_⟩
  intro t ht
  have ce : ContinuousOn e (space K) := AffinePieces.continuous s.aff
  have ct : ContinuousOn (v t ∘ e) (space K) := h.cont.comp
    (continuousOn_const.prodMk ce) (fun x hx => ⟨ht,into hx⟩)
  refine ⟨sl.1.symm ▸ ct,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,hx'⟩ := mem_iUnion₂.mp (ei (sl.1 ▸ hx))
    exact ((h.sm t ht r hr _ hx').1).trans_le de
  intro r hr x hx
  obtain ⟨u,hu,su⟩ := sl.2.1 r hr
  obtain ⟨w,hw,sw⟩ := hl r hr
  let p := fun y => T u y + b u 0
  have ep : EqOn p e (hull r) := by
    intro y hy
    rw [eb u hu (su hy)]
    exact (congrFun (b u).decomp y).symm
  have dp' : ∀ y, ContDiffAt ℝ ∞ p y := fun y => (T u).contDiff.contDiffAt.add contDiffAt_const
  have mp : MapsTo p (hull r) (hull w) := fun y hy => by rw [ep hy]; exact sw hy
  obtain ⟨_,k,ck,ek,dk⟩ := h.sm t ht w hw _ (mp hx)
  refine ⟨k ∘ p,⟨?_,?_⟩,?_⟩
  · filter_upwards [(dp' x).continuousAt.eventually ck] with y hy
    exact hy.comp y (dp' y)
  · filter_upwards [self_mem_nhdsWithin,
      ((dp' x).continuousAt.continuousWithinAt.tendsto_nhdsWithin mp).eventually ek] with y hy hy'
    exact (congrArg (v t) (ep hy).symm).trans hy'.symm
  intro y _
  rw [fderiv_comp x (ck.self_of_nhds.differentiableAt (by simp))
    ((dp' x).differentiableAt (by simp)),show fderiv ℝ p x = T u from
      ((T u).hasFDerivAt.add_const (b u 0)).fderiv,ContinuousLinearMap.comp_apply]
  have bd : ‖T u‖ ≤ C := (hc (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  calc
    _ ≤ ‖fderiv ℝ k (p x)‖ * ‖T u y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ δ * (C * ‖y‖) := mul_le_mul dk.le
      (((T u).le_opNorm y).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _)))
      (norm_nonneg _) dp.le
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ cp.ne']

lemma path_onto (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    (hf : IsEmbedding ((space K).domRestrict f)) (hs : SurjOn f (space K) univ)
    {H : ℝ → E → X} (start : EqOn (H 0) f (space K))
    (cont : ContinuousOn (fun z : ℝ × E => H z.1 z.2) (Icc 0 1 ×ˢ space K))
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ space K, f x ∈ a.dom →
      H t x ∈ a.dom ∧ (l (a.coord (H t x)) = 0 ↔ l (a.coord (f x)) = 0))
    (fixed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ space K, f x ∉ a.dom → H t x = f x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (emb : IsEmbedding ((space K).domRestrict (H t))) :
    SurjOn (H t) (space K) univ := by
  apply strata_onto hA ha w hf hs emb _ (fixed t ht)
  intro x hx hd
  have mem (u : unitInterval) : (u : ℝ) * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg u.property.1 ht.1,(mul_le_of_le_one_left ht.1 u.property.2).trans ht.2⟩
  refine ⟨fun u => H (u.val * t) x,cont.comp_continuous
    ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
      (fun u => ⟨mem u,hx⟩),?_,?_,fun u => inside _ (mem u) x hx hd⟩
  · simpa using start hx
  simp

lemma side_step (hA : ChartFamily A) (ha : a ∈ A) (w : Window a B l V Q)
    (hf : Admissible A K f) (hs : SurjOn f (space K) univ)
    (s : Side K f B e d) (into : MapsTo e (space K) (space M))
    (eq : EqOn (m ∘ e) f (space K)) (hc : IsCompact S) (sd : S ⊆ space M ∩ m ⁻¹' a.dom)
    (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : Mesh Z) (v : ℝ → Z → F) (δ : ℝ), δ ≤ r →
      Motion M N m a l Q S v δ →
      ∃ L, Step A a B Q K L f (fun t => update a m v t ∘ e) ε := by
  let D := space K ∩ e ⁻¹' S
  have ce : ContinuousOn e (space K) := AffinePieces.continuous s.aff
  have cd : IsCompact D := (poly_space K).compact.of_isClosed_subset
    (ce.preimage_isClosed_of_isClosed (poly_space K).compact.isClosed hc.isClosed) inter_subset_left
  have dd : D ⊆ space K ∩ f ⁻¹' a.dom := by
    intro x hx
    refine ⟨hx.1,show f x ∈ a.dom from ?_⟩
    rw [← eq hx.1]
    exact (sd hx.2).2
  obtain ⟨η,hη,stable⟩ := stability E F X A hA K f hf a ha D cd dd
  obtain ⟨r,hr,pull⟩ := small_pull (m := m) (a := a) (l := l) (Q := Q) (S := S)
    s into (lt_min he hη)
  refine ⟨r,hr,?_⟩
  intro N v δ dr h
  have h' : Motion M N m a l Q S v r := by
    refine { h with sm := ?_ }
    intro t ht b hb z hz
    obtain ⟨val,k,ck,ek,dk⟩ := h.sm t ht b hb z hz
    exact ⟨val.trans_le dr,k,ck,ek,dk.trans_le dr⟩
  obtain ⟨L,sl,small⟩ := pull N v h'
  let H := fun t => update a m v t ∘ e
  let u := fun t => v t ∘ e
  have ch (t) (ht : t ∈ Icc (0 : ℝ) 1) : Changed (space K) D a f (H t) (u t) := by
    constructor
    · intro x hx
      obtain ⟨hv,hh⟩ := (h.change t ht).1 _ ⟨into hx.1,fun hm => hx.2 ⟨hx.1,hm⟩⟩
      exact ⟨hv,hh.trans (eq hx.1)⟩
    intro x hx
    rw [← eq hx.1]
    exact (h.change t ht).2 _ hx.2
  have start : EqOn (H 0) f (space K) := by
    intro x hx
    have z := ch 0 ⟨le_rfl,zero_le_one⟩
    by_cases xm : x ∈ D
    · obtain ⟨hd,ee⟩ := z.2 x xm
      exact inj (hA.2.1 a ha).2 hd (dd xm).2 (by
        rw [ee,show u 0 x = 0 from h.zero _ (into hx),add_zero])
    exact (z.1 x ⟨hx,xm⟩).2
  have cont : ContinuousOn (fun z : ℝ × E => H z.1 z.2) (Icc 0 1 ×ˢ space K) := by
    have cc : Changed (Icc 0 1 ×ˢ space K) (Icc 0 1 ×ˢ D) a (f ∘ Prod.snd)
        (fun z : ℝ × E => H z.1 z.2) (fun z => u z.1 z.2) := by
      exact ⟨fun z hz => (ch z.1 hz.1.1).1 _ ⟨hz.1.2,fun hm => hz.2 ⟨hz.1.1,hm⟩⟩,
        fun z hz => (ch z.1 hz.1).2 _ hz.2⟩
    exact cc.cont ((continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous).comp
      continuous_snd.continuousOn fun _ hz => hz.2) hA ha (isCompact_Icc.prod cd)
      (fun _ hz => ⟨⟨hz.1,(dd hz.2).1⟩,(dd hz.2).2⟩)
      (h.cont.comp (continuous_fst.continuousOn.prodMk (ce.comp continuous_snd.continuousOn
        (fun _ hz => hz.2))) (fun _ hz => ⟨hz.1,into hz.2⟩))
  have ins (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ space K) (hd : f x ∈ a.dom) :
      H t x ∈ a.dom ∧ (l (a.coord (H t x)) = 0 ↔ l (a.coord (f x)) = 0) := by
    by_cases xm : x ∈ D
    · rw [← eq hx]
      exact ⟨((ch t ht).2 x xm).1,h.strata t ht _ xm.2⟩
    rw [((ch t ht).1 _ ⟨hx,xm⟩).2]
    exact ⟨hd,Iff.rfl⟩
  have fix (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ space K) (hd : f x ∉ a.dom) :
      H t x = f x := ((ch t ht).1 _ ⟨hx,fun xm => hd (dd xm).2⟩).2
  have bound (t) (ht : t ∈ Icc (0 : ℝ) 1) (b : ℝ) (hb : min ε η ≤ b) :
      SmallChange L (u t) b := by
    obtain ⟨c,val,der⟩ := small t ht
    refine ⟨c,fun x hx => (val x hx).trans_le hb,?_⟩
    intro r hr x hx
    obtain ⟨k,ek,bk⟩ := der r hr x hx
    exact ⟨k,ek,fun y hy => (bk y hy).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩
  have slices (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      Admissible A L (H t) ∧ SurjOn (H t) (space K) univ ∧
      (∀ x ∈ space K, H t x ∈ B ↔ f x ∈ B) := by
    have ad := stable L sl _ _ (bound t ht η (min_le_right _ _)) (ch t ht)
    refine ⟨ad,path_onto hA ha w hf.1 hs start cont ins fix t ht (sl.1 ▸ ad.1),?_⟩
    intro x hx
    by_cases hd : f x ∈ a.dom
    · obtain ⟨hd',e'⟩ := ins t ht x hx hd
      rw [w.edge _ hd',w.edge _ hd,e']
    rw [fix t ht x hx hd]
  refine ⟨L,sl,start,cont,slices,⟨D,cd,dd,fun t ht =>
    ⟨u t,bound t ht ε (min_le_left _ _),ch t ht⟩⟩,Full.refine s.edge sl,?_,?_⟩
  · let T := tiles M (update a m v 1) a Q
    have et : tiles K (H 1) a Q = space K ∩ e ⁻¹' T :=
      Subset.antisymm (fun _ hx => ⟨hx.1,into hx.1,hx.2⟩) (fun _ hx => ⟨hx.1,hx.2.2⟩)
    have pt : Poly (tiles K (H 1) a Q) := by
      rw [et]; exact inverseImage E Z _ _ _ s.pl (domain_poly h.pl)
    exact compose_pl (G := Z) (j := e) (p := a.coord ∘ update a m v 1) (restrict_pl s.pl pt inter_subset_left) h.pl (fun _ hx => ⟨into hx.1,hx.2⟩)
  have endp := slices 1 ⟨zero_le_one,le_rfl⟩
  have hi : InjOn (H 1) (space K) := sl.1 ▸ inj endp.1.1
  refine ⟨fun _ hx => hx.2.2,fun _ hx _ hy ee =>
    hi hx.1 hy.1 (inj (hA.2.1 a ha).2 hx.2.1 hy.2.1 ee),?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := w.inside hy
  obtain ⟨x,hx,rfl⟩ := endp.2.1 (mem_univ z)
  exact ⟨x,⟨hx,hz,hy⟩,rfl⟩

lemma step_pre {H : ℝ → E → X} {M : Mesh E} (s : Subdivision K L)
    (h : Step A a B Q L M f H ε) : Step A a B Q K M f H ε := by
  refine ⟨subdiv_trans s h.sub,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← s.1]; exact h.start
  · rw [← s.1]; exact h.cont
  · rw [← s.1]; exact h.slices
  · rw [← s.1]; exact h.small
  · rw [← s.1]; exact h.boundary
  · unfold tiles; rw [← s.1]; exact h.affine
  · unfold tiles; rw [← s.1]; exact h.onto

theorem pairInterpolation : Specs.IndexGeometry.TOP08.PairInterpolation.pairInterpolation := by
  intro E _ _ _ G _ _ _ F _ _ _ X _ _ A hA a ha B l V Q w K J f g hf hg sf sg bf bg
    P R j p r old ε he
  obtain ⟨L,N,e,i,sl,sn,s,t,eq,agree⟩ := glue_lifts bf bg p r old
  have af := admissible_sub hf sl
  have ag := admissible_sub hg sn
  obtain ⟨M,m,U,D,em,ef,eg,dom,h⟩ := glue_chart hA ha w af ag s t agree
  obtain ⟨S,hc,sd,moveBoth⟩ := shared hA ha w dom h
  have ei : MapsTo e (space L) (space M) := by
    rw [em]; exact fun _ hx => .inl (mem_image_of_mem e hx)
  have ii : MapsTo i (space N) (space M) := by
    rw [em]; exact fun _ hx => .inr (mem_image_of_mem i hx)
  obtain ⟨u,hu,pu⟩ := side_step hA ha w af (by rw [sl.1]; exact sf) s ei ef hc sd he
  obtain ⟨b,hb,pb⟩ := side_step hA ha w ag (by rw [sn.1]; exact sg) t ii eg hc sd he
  obtain ⟨W,v,hv⟩ := moveBoth _ (lt_min hu hb)
  obtain ⟨_,h1⟩ := pu W v _ (min_le_left _ _) hv
  obtain ⟨_,h2⟩ := pb W v _ (min_le_right _ _) hv
  have et (z : ℝ) : EqOn (update a m v z ∘ e) ((update a m v z ∘ i) ∘ j) P :=
    fun x hx => congrArg (update a m v z) (eq hx)
  obtain ⟨L',N',k,hL,hN,ek,hk⟩ := finish hA ha p r old.1 old.2.1
    (step_pre sl h1) (step_pre sn h2) (et 1)
  exact ⟨L',N',_,_,k,hL,hN,fun z _ => et z,ek,hk⟩

end IndexGeometry.TOP08.Comparison
