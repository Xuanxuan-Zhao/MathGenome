import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CubeExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PolyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalInterpolation

noncomputable section
open Classical Filter Topology
open scoped ContDiff
namespace IndexGeometry.TOP08.CubeExtension
open Refinement Interpolation Structures PolyMetric
variable {E F G X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [TopologicalSpace X] [T2Space X]
  {A : Set (Patch X F)} {a : Patch X F} {K L : Mesh E} {f h : E → X}
  {V Q R : Set F} {i : F → X}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

lemma prepare (hA : ChartFamily A) (hf : Admissible A K f) (ha : a ∈ A)
    (hv : IsOpen V) (ci : ContinuousOn i V) (ma : Set.MapsTo a.coord a.dom V)
    (mi : Set.MapsTo i V a.dom) (inv : Set.InvOn i a.coord a.dom V)
    (pq : Poly Q) (cr : IsCompact R) (qr : Q ⊆ interior R) (rv : R ⊆ V)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (L : Mesh E) (h : E → X) (u : E → F) (S : Set E),
      Subdivision K L ∧ IsCompact S ∧ S ⊆ space K ∩ f ⁻¹' a.dom ∧
      SmallChange L u ε ∧ Changed (space K) S a f h u ∧ Admissible A L h ∧
      ∃ (p : E → F) (χ : E → ℝ), OnFaces L p ∧ OnFaces L χ ∧
        (∀ x ∈ space L, χ x = 1 → h x ∈ a.dom ∧ a.coord (h x) = p x) ∧
        ∀ x ∈ space L, h x ∈ i '' Q → ∀ᶠ y in 𝓝[space L] x, χ y = 1 := by
  have cf := continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous
  obtain ⟨O,ho,eo⟩ := continuousOn_iff'.mp cf _ (hA.2.1 a ha).1
  have iffO : ∀ x ∈ space K, f x ∈ a.dom ↔ x ∈ O := by
    intro x hx
    simpa [hx] using Set.ext_iff.mp eo x
  let C := space K ∩ f ⁻¹' (i '' R)
  have cc : IsCompact C := by
    obtain ⟨W,hw,ew⟩ := continuousOn_iff'.mp cf _ (cr.image_of_continuousOn (ci.mono rv)).isClosed.isOpen_compl
    have eq : C = space K ∩ Wᶜ := by
      ext x
      by_cases hx : x ∈ space K
      · simpa [C,hx] using not_congr (Set.ext_iff.mp ew x)
      · simp [C,hx]
    rw [eq]
    exact (poly_space K).compact.inter_right hw.isClosed_compl
  have co : C ⊆ O := by
    rintro x ⟨hx,y,hy,e⟩
    exact (iffO x hx).mp (e ▸ mi (rv hy))
  obtain ⟨U,hu,cu,uo,cl⟩ := exists_open_between_and_isCompact_closure cc ho co
  let S := space K ∩ closure U
  have cs := (poly_space K).compact.inter cl
  have ds : S ⊆ space K ∩ f ⁻¹' a.dom :=
    fun x hx => ⟨hx.1,(iffO x hx.1).mpr (uo hx.2)⟩
  have du : space K ∩ U ⊆ S := Set.inter_subset_inter_right _ subset_closure
  let w := a.coord ∘ f
  have ld : LocalData K w U C (space K) V 0 := by
    have m : Set.MapsTo f (space K ∩ U) a.dom := fun _ hx => (ds (du hx)).2
    refine ⟨hu,hv,cc,fun x hx => ⟨hx.1,cu hx⟩,⟨?_,fun _ hs _ => in_space hs⟩,
      (continuousOn_iff_continuous_domRestrict.mpr (hA.2.1 a ha).2.continuous).comp
        (cf.mono Set.inter_subset_left) m,ma.comp m,by simp,?_,?_⟩
    · have e : part K (space K) = K.faces := Set.ext fun s => ⟨fun h => h.1,fun h => ⟨h,in_space h⟩⟩
      unfold Respects
      rw [e]; rfl
    · exact fun x hx => iff_of_true (by simp) hx.1
    · intro s hs x hx
      obtain ⟨g,⟨hg,eg⟩,_⟩ := (hf.2 a ha).2 s hs x hx.1 (m ⟨in_space hs hx.1,hx.2⟩)
      exact ⟨g,hg,eg.symm⟩
  obtain ⟨δ,hd,stab⟩ := stability E F X A hA K f hf a ha S cs ds
  obtain ⟨r,hr,th⟩ := pq.compact.exists_thickening_subset_open isOpen_interior qr
  obtain ⟨_,χ,_,app⟩ := localInterpolation E F K w U C (space K) V 0 ld
  let b := min ε (min δ r)
  obtain ⟨L,p,_,_,_,_,sub,_,ach,_,_,⟨W,hw,cw,ew⟩,⟨T,_,tu,et⟩,ap,_,cm,sm⟩ :=
    app b (lt_min he (lt_min hd hr))
  let u := move w p χ 1
  have ht : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have small := (sm 1 ht).1
  have ub : ∀ x ∈ space K, ‖u x‖ < b := by
    intro x hx
    rw [← sub.1] at hx
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    exact (small s hs x hx).1
  have sc : ∀ d, b ≤ d → SmallChange L u d := by
    intro d hd'
    refine ⟨?_,fun x hx => (ub x (sub.1 ▸ hx)).trans_le hd',?_⟩
    · rw [sub.1]
      exact cm.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht,hx⟩)
    · intro s hs x hx
      obtain ⟨g,hg,eg,dg⟩ := (small s hs x hx).2
      exact ⟨g,⟨hg,eg.symm⟩,fun v _ => (fderiv ℝ g x).le_of_opNorm_le (dg.le.trans hd') v⟩
  let h := fun x => if x ∈ S then i (w x + u x) else f x
  have zero : ∀ x ∈ space K, x ∉ space K ∩ U → χ x = 0 :=
    fun x hx hn => et ⟨hx,fun he => hn (tu he)⟩
  have ch : Changed (space K) S a f h u := by
    constructor
    · rintro x ⟨hx,hn⟩
      simp [u,move,zero x hx (fun hu => hn (du hu)),h,hn]
    · intro x hx
      have hvx : w x + u x ∈ V := by
        by_cases hu : x ∈ space K ∩ U
        · exact ((sm 1 ht).2 x hu).1
        · simpa [u,move,zero x hx.1 hu,w] using ma (ds hx).2
      rw [show h x = i (w x + u x) from if_pos hx]
      exact ⟨mi hvx,inv.2 hvx⟩
  refine ⟨L,h,u,S,sub,cs,ds,sc ε (min_le_left ..),ch,
    stab L sub u h (sc δ ((min_le_right ..).trans (min_le_left ..))) ch,p,χ,ap,ach,?_,?_⟩
  · rw [sub.1]
    intro x hx ex
    have hu : x ∈ space K ∩ U := by
      by_contra hn
      exact zero_ne_one ((zero x hx hn).symm.trans ex)
    obtain ⟨hd,ed⟩ := ch.2 x (du hu)
    exact ⟨hd,by rw [ed]; simp [u,move,ex,w]⟩
  · rw [sub.1]
    rintro x hx ⟨y,hy,ey⟩
    have xc : x ∈ C := by
      refine ⟨hx,?_⟩
      by_cases xs : x ∈ S
      · refine ⟨w x,interior_subset (th (Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩)),inv.1 (ds xs).2⟩
        have eq : y = w x + u x := (inv.2 (rv (interior_subset (qr hy)))).symm.trans
          ((congrArg a.coord ey).trans (ch.2 x xs).2)
        rw [eq,dist_comm,dist_eq_norm,add_sub_cancel_left]
        exact (ub x hx).trans_le ((min_le_right ..).trans (min_le_right ..))
      · exact ⟨y,interior_subset (qr hy),ey.trans (ch.1 x ⟨hx,xs⟩).2⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hw.mem_nhds (cw xc))]
      with y hy hy' using ew ⟨hy,hy'⟩


lemma polyUnion {P T : Set E} (hp : Poly P) (ht : Poly T) : Poly (P ∪ T) := by
  obtain ⟨s,hs,rfl⟩ := hp
  obtain ⟨t,ht,rfl⟩ := ht
  exact ⟨s ∪ t,hs.union ht,Set.biUnion_union ..⟩

lemma restrictPL {P : Set E} (hp : Poly P) (hs : P ⊆ space K)
    {p : E → F} (ap : OnFaces K p) : Piecewise P p := by
  have fam : Family (space K) (hull '' K.faces) := family_hulls K.fin
  obtain ⟨M,hm,hr⟩ := common E _ _ (fam.insert hp hs)
  have sub := sub_of_respects (K := K) hm (fun s h => (hr _ (Or.inr ⟨s,h,rfl⟩)).1)
  refine ⟨part M P,M.fin.subset (fun _ h => h.1),(hr P (Set.mem_insert ..)).1,?_⟩
  intro s h
  obtain ⟨t,ht,st⟩ := sub.2.1 s h.1
  obtain ⟨b,hb⟩ := ap t ht
  exact ⟨b,hb.mono st⟩

lemma inverseExtension {P : Set E} {p : E → F} (hp : Piecewise P p)
    (hi : Set.InjOn p P) (pq : Poly Q) :
    ∃ q : F → E, Piecewise (p '' P ∪ Q) q ∧ Piecewise Q q ∧ Set.LeftInvOn q p P := by
  have pp := Poly.image hp
  have pP : Poly P := by obtain ⟨T,ht,he,_⟩ := hp; exact ⟨_,ht,he⟩
  have fam : Family (p '' P ∪ Q) {Q} :=
    ⟨polyUnion pp pq, Set.finite_singleton _,by rintro _ rfl; exact ⟨pq,Set.subset_union_right⟩⟩
  obtain ⟨M,N,hm,hn,_,hq,full,_,matched,af⟩ :=
    simultaneous E F P P _ (p '' P) ∅ _ p ⟨pP,Set.finite_empty,by simp⟩ fam
      Set.Subset.rfl Set.subset_union_left hp (hi.bijOn_image)
  obtain ⟨q,aq,vq⟩ := interpolate N (Function.invFunOn p P)
  refine ⟨q,⟨N.faces,N.fin,hn,aq⟩,⟨part N Q,N.fin.subset (fun _ h => h.1),
    (hq Q rfl).1,fun s h => aq s h.1⟩,?_⟩
  intro x hx
  obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp (show x ∈ space M from hm.symm ▸ hx)
  have sp : hull s ⊆ P := (in_space hs).trans hm.subset
  have sm : s ∈ part M P := ⟨hs,sp⟩
  have sn : s.image p ∈ N.faces := by
    have h : s.image p ∈ part N (p '' P) := by
      rw [← matched]
      exact ⟨s,sm,rfl⟩
    exact h.1
  obtain ⟨b,hb⟩ := af s sm
  obtain ⟨c,hc⟩ := aq _ sn
  have eq : ∀ z ∈ hull s, q (p z) = (c.comp b) z := by
    intro z hz
    have hz' : p z ∈ hull (s.image p) := by
      have e : p '' hull s = hull (s.image p) := by
        rw [hb.image_eq,hull,b.image_convexHull,hull,Finset.coe_image,
          (hb.mono (subset_convexHull ℝ _)).image_eq]
      rw [← e]; exact ⟨z,hz,rfl⟩
    exact (hc hz').trans (congrArg c (hb hz))
  rw [eq x hxs]
  apply AffineMap.eqOn_affineSpan (f := c.comp b) (g := AffineMap.id ℝ E)
    (s := (s : Set E)) _ (convexHull_subset_affineSpan _ hxs)
  intro v hv
  have hv' := subset_convexHull ℝ (s : Set E) hv
  exact (eq v hv').symm.trans ((vq _ sn _ (Finset.mem_image_of_mem p hv)).trans
    (hi.leftInvOn_invFunOn (sp hv')))


lemma rankGraph {T : Set E} {j : E → G} {w : E → F} {v : G → F}
    (π : G →L[ℝ] E) (left : ∀ x ∈ T, π (j x) = x)
    (af : ∃ b : E →ᵃ[ℝ] G, Set.EqOn j b T)
    (eq : ∀ x ∈ T, v (j x) = w x) {x : E} (hx : x ∈ T)
    (hr : RegularAt T w x) : RegularAt (j '' T) v (j x) := by
  obtain ⟨b,hb⟩ := af
  obtain ⟨g,⟨hg,eg⟩,hi⟩ := hr
  have mt : Set.MapsTo π (j '' T) T := by rintro _ ⟨y,hy,rfl⟩; rwa [left y hy]
  have td : Tendsto π (𝓝[j '' T] (j x)) (𝓝[T] x) := by
    simpa only [left x hx] using (π.continuous.continuousWithinAt (x := j x)).tendsto_nhdsWithin mt
  refine ⟨g ∘ π,⟨?_,?_⟩,?_⟩
  · have hg' : ∀ᶠ y in 𝓝 (π (j x)), ContDiffAt ℝ ∞ g y := by rwa [left x hx]
    filter_upwards [π.continuous.continuousAt.eventually hg'] with y hy using
      hy.comp y π.contDiff.contDiffAt
  · filter_upwards [td.eventually eg,self_mem_nhdsWithin] with y hy hy'
    obtain ⟨z,hz,rfl⟩ := hy'
    simp only [Function.comp_apply,left z hz] at *
    exact (eq z hz).trans hy
  · have dg : DifferentiableAt ℝ g (π (j x)) := by
      rw [left x hx]; exact hg.self_of_nhds.differentiableAt (by simp)
    rw [fderiv_comp _ dg π.differentiableAt,π.fderiv,left x hx]
    have aux : ∀ z ∈ directions (j '' T), π z ∈ directions T ∧ b.linear (π z) = z := by
      simp only [directions,direction_affineSpan,vectorSpan_def]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨_,⟨y,hy,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩ := hz
        rw [show π (j y -ᵥ j t) = π (j y) -ᵥ π (j t) from map_sub π _ _,left y hy,left t ht,b.linearMap_vsub,← hb hy,← hb ht]
        exact ⟨Submodule.subset_span ⟨y,hy,t,ht,rfl⟩,rfl⟩
      | zero => simp
      | add y z _ _ h l => rw [map_add,map_add,h.2,l.2]; exact ⟨Submodule.add_mem _ h.1 l.1,rfl⟩
      | smul r y _ h => rw [map_smul,map_smul,h.2]; exact ⟨Submodule.smul_mem _ _ h.1,rfl⟩
    intro y hy z hz e
    exact (aux y hy).2.symm.trans ((congrArg b.linear (hi (aux y hy).1 (aux z hz).1 e)).trans
      (aux z hz).2)

lemma biGraph {P : Set G} {T : Set E} {j : E → G} {w : E → F} {v : G → F}
    (π : G →L[ℝ] E) (left : ∀ x ∈ T, π (j x) = x)
    (af : Piecewise T j) {z : G}
    (loc : ∀ᶠ y in 𝓝[P] z, y ∈ j '' T ∧ v y = w (π y))
    (hz : z ∈ j '' T) (bi : BiAt T w (π z)) : BiAt P v z := by
  have mt : Set.MapsTo π (j '' T) T := by rintro _ ⟨y,hy,rfl⟩; rwa [left y hy]
  obtain ⟨s,hs,es⟩ := Poly.image af
  have ap : Piecewise (j '' T) π := ⟨s,hs,es,fun _ _ => ⟨π.toLinearMap.toAffineMap,fun _ _ => rfl⟩⟩
  obtain ⟨U,hu,c,B,hc,hB,h⟩ := affine_bi ap af mt
    (by rintro _ ⟨y,hy,rfl⟩; rw [left y hy]) z hz
  obtain ⟨W,hw,d,D,hd,hD,l⟩ := bi
  obtain ⟨V,hv,hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp loc
  refine ⟨V ∩ U ∩ π ⁻¹' W,inter_mem (inter_mem hv hu) (π.continuous.continuousAt hw),
    d*c,D*B,mul_pos hd hc,mul_pos hD hB,?_⟩
  rintro x ⟨hx,⟨xv,xu⟩,xw⟩ y ⟨hy,⟨yv,yu⟩,yw⟩
  obtain ⟨xj,ex⟩ := hv' ⟨xv,hx⟩
  obtain ⟨yj,ey⟩ := hv' ⟨yv,hy⟩
  obtain ⟨h1,h2⟩ := h x ⟨xj,xu⟩ y ⟨yj,yu⟩
  obtain ⟨l1,l2⟩ := l _ ⟨mt xj,xw⟩ _ ⟨mt yj,yw⟩
  rw [ex,ey,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h1 hd.le).trans l1,l2.trans (mul_le_mul_of_nonneg_left h2 hD.le)⟩


lemma meshUnion {j : E → G} {k : F → G} (aj : OnFaces L j) (ak : Piecewise Q k)
    {D : Set (Set E)} (fam : Family (space L) D) :
    ∃ M : Mesh G, space M = j '' space L ∪ k '' Q ∧ Full M (j '' space L) ∧
      Full M (k '' Q) ∧ (∀ B ∈ D, Full M (j '' B)) ∧
      ∀ s ∈ M.faces, s.Nonempty →
        (∃ t ∈ L.faces, hull s ⊆ j '' hull t) ∨
        (∃ T ⊆ Q, hull s ⊆ k '' T ∧ ∃ b : F →ᵃ[ℝ] G, Set.EqOn k b T) := by
  have pj : Piecewise (space L) j := ⟨_,L.fin,rfl,aj⟩
  have p1 := Poly.image pj
  have p2 := Poly.image ak
  let P := j '' space L ∪ k '' Q
  have pp : Poly P := polyUnion p1 p2
  obtain ⟨T,ht,et,af⟩ := ak
  let J := fun s : Finset E => j '' hull s
  let H := fun s : Finset F => k '' hull s
  have fj : Family P (J '' L.faces) := by
    refine ⟨pp,L.fin.image _,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨by unfold J; rw [aj.image hs]; exact poly_hull _,
      (Set.image_mono (in_space hs)).trans Set.subset_union_left⟩
  have incl : ∀ t ∈ T, hull t ⊆ Q := fun t h => (Set.subset_iUnion₂_of_subset t h Set.Subset.rfl).trans et.subset
  have fk : Family P (H '' T) := by
    refine ⟨pp,ht.image _,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have pl : Piecewise (hull s) k := ⟨{s},Set.finite_singleton _,by simp,by rintro _ rfl; exact af _ hs⟩
    exact ⟨Poly.image pl,(Set.image_mono (incl s hs)).trans Set.subset_union_right⟩
  have fd : Family P (Set.image j '' D) := by
    refine ⟨pp,fam.2.1.image _,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨pb,sb⟩ := fam.2.2 B hB
    exact ⟨Poly.image (restrictPL pb sb aj),(Set.image_mono sb).trans Set.subset_union_left⟩
  obtain ⟨M,hm,hr⟩ := common G _ _ ((((fj.union fk).union fd).insert p1
    Set.subset_union_left).insert p2 Set.subset_union_right)
  refine ⟨M,hm,hr _ (Or.inr (Or.inl rfl)),hr _ (Or.inl rfl),
    fun B h => hr _ (Or.inr (Or.inr (Or.inr ⟨B,h,rfl⟩))),?_⟩
  intro s hs hn
  have hc : s.centroid ℝ id ∈ P := hm ▸ in_space hs (s.centroid_mem_convexHull hn)
  rcases hc with ⟨x,hx,e⟩|⟨y,hy,e⟩
  · obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp hx
    have r := hr (J t) (Or.inr (Or.inr (Or.inl (Or.inl ⟨t,ht,rfl⟩))))
    exact Or.inl ⟨t,ht,hull_of_centroid_mem r.1 hs hn ⟨x,hxt,e⟩⟩
  · rw [← et] at hy
    obtain ⟨t,ht,hyt⟩ := Set.mem_iUnion₂.mp hy
    have r := hr (H t) (Or.inr (Or.inr (Or.inl (Or.inr ⟨t,ht,rfl⟩))))
    exact Or.inr ⟨hull t,incl t ht,hull_of_centroid_mem r.1 hs hn ⟨y,hyt,e⟩,af t ht⟩

lemma graphPL {q : F → E} (h : Piecewise Q q) :
    Piecewise Q (fun y => (q y,y,(1:ℝ))) := by
  obtain ⟨T,ht,e,af⟩ := h
  refine ⟨T,ht,e,?_⟩
  intro t h
  obtain ⟨b,hb⟩ := af t h
  exact ⟨b.prod ((AffineMap.id ℝ F).prod (AffineMap.const ℝ F 1)),
    fun y hy => Prod.ext (hb hy) rfl⟩


lemma glueEmbedding {j : E → G} {k : F → G} {M : Mesh G}
    (π : G →L[ℝ] E) (σ : G →L[ℝ] F)
    (lj : ∀ x ∈ space L, π (j x) = x) (lk : ∀ y ∈ Q, σ (k y) = y)
    (pj : Piecewise (space L) j) (pk : Piecewise Q k)
    (em : space M = j '' space L ∪ k '' Q)
    (hh : Admissible A L h) (ci : ContinuousOn i Q) (ii : Set.InjOn i Q)
    (cross : ∀ x ∈ space L, ∀ y ∈ Q, j x = k y ↔ h x = i y) :
    ∃ g : G → X, IsEmbedding ((space M).domRestrict g) ∧
      (∀ x ∈ space L, g (j x) = h x) ∧ (∀ y ∈ Q, g (k y) = i y) := by
  let g := fun z => if z ∈ j '' space L then h (π z) else i (σ z)
  have ej : ∀ x ∈ space L, g (j x) = h x := by
    intro x hx
    simp only [g,if_true,Set.mem_image_of_mem j hx,lj x hx]
  have ek : ∀ y ∈ Q, g (k y) = i y := by
    intro y hy
    by_cases e : k y ∈ j '' space L
    · obtain ⟨x,hx,e⟩ := e
      rw [← e,ej x hx]
      exact (cross x hx y hy).mp e
    · simp only [g,if_neg e,lk y hy]
  refine ⟨g,?_,ej,ek⟩
  have cg : ContinuousOn g (space M) := by
    rw [em]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (Poly.image pj).compact.isClosed
      (Poly.image pk).compact.isClosed
    · have ch := continuousOn_iff_continuous_domRestrict.mpr hh.1.continuous
      apply (ch.comp π.continuous.continuousOn ?_).congr
      · rintro _ ⟨x,hx,rfl⟩
        rw [Function.comp_apply,ej x hx,lj x hx]
      · rintro _ ⟨x,hx,rfl⟩
        rwa [lj x hx]
    · apply (ci.comp σ.continuous.continuousOn ?_).congr
      · rintro _ ⟨y,hy,rfl⟩
        rw [Function.comp_apply,ek y hy,lk y hy]
      · rintro _ ⟨y,hy,rfl⟩
        rwa [lk y hy]
  have inj : Set.InjOn g (space M) := by
    rw [em]
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) e
    · rw [ej x hx,ej y hy] at e
      exact congrArg j (congrArg Subtype.val (hh.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) e))
    · rw [ej x hx,ek y hy] at e
      exact (cross x hx y hy).mpr e
    · rw [ek x hx,ej y hy] at e
      exact ((cross y hy x hx).mpr e.symm).symm
    · rw [ek x hx,ek y hy] at e
      exact congrArg k (ii hx hy e)
  let := isCompact_iff_compactSpace.mp (poly_space M).compact
  exact ((continuousOn_iff_continuous_domRestrict.mp cg).isClosedEmbedding
    (fun x y e => Subtype.ext (inj x.property y.property e))).isEmbedding

lemma identityBi (T : Set F) (x : F) : BiAt T id x :=
  ⟨Set.univ,univ_mem,1,1,one_pos,one_pos,by simp⟩

lemma identityRank (T : Set F) (x : F) : RegularAt T id x :=
  ⟨id,⟨Eventually.of_forall (fun _ => contDiffAt_id),EventuallyEq.rfl⟩,
    by rw [fderiv_id]; exact fun _ _ _ _ h => h⟩


lemma nearUnion {P J H : Set G} (e : P = J ∪ H) (cj : IsClosed J)
    {z : G} {r : G → Prop} (hj : z ∈ J → ∀ᶠ y in 𝓝[J] z, r y)
    (hh : ∀ y ∈ H, r y) : ∀ᶠ y in 𝓝[P] z, r y := by
  rw [e,nhdsWithin_union,eventually_sup]
  refine ⟨?_,by filter_upwards [self_mem_nhdsWithin] with y hy using hh y hy⟩
  by_cases hz : z ∈ J
  · exact hj hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (cj.isOpen_compl.mem_nhds hz)] with y hy hn using False.elim (hn hy)

set_option maxHeartbeats 2400000 in
theorem extend : Specs.IndexGeometry.TOP08.CubeExtension.extend := by
  intro E _ _ _ F _ _ _ X _ _ A hA K f hf a ha V i hv ci ma mi inv Q R pq cr qr rv D fam ε he
  obtain ⟨L,h,u,S,sub,cs,ds,sc,ch,hh,p,χ,ap,ac,one,near⟩ :=
    prepare hA hf ha hv ci ma mi inv pq cr qr rv he
  refine ⟨L,h,u,S,sub,cs,ds,sc,ch,hh,fun x hx hn =>
    (ch.1 x ⟨hx,fun xs => hn (ds xs).2⟩).2,?_⟩
  rw [← sub.1] at fam ⊢
  have qv : Q ⊆ V := qr.trans (interior_subset.trans rv)
  let P := space L ∩ χ ⁻¹' {(1 : ℝ)}
  have pp : Poly P := by
    have ps : Poly ({1} : Set ℝ) := by simpa [hull] using poly_hull ({1} : Finset ℝ)
    exact inverseImage E ℝ _ _ χ ⟨_,L.fin,rfl,ac⟩ ps
  have ip : Set.InjOn p P := by
    intro x hx y hy e
    obtain ⟨dx,ex⟩ := one x hx.1 hx.2
    obtain ⟨dy,ey⟩ := one y hy.1 hy.2
    have eq := inv.1.injOn dx dy (ex.trans (e.trans ey.symm))
    exact congrArg Subtype.val (hh.1.injective (a₁ := ⟨x,hx.1⟩) (a₂ := ⟨y,hy.1⟩) eq)
  obtain ⟨q,aq,aq',left⟩ := inverseExtension (restrictPL pp Set.inter_subset_left ap) ip pq
  let j := fun x => (x,p x,χ x)
  let k := fun y => (q y,y,(1 : ℝ))
  let π : E × F × ℝ →L[ℝ] E := ContinuousLinearMap.fst ℝ E (F × ℝ)
  let σ : E × F × ℝ →L[ℝ] F :=
    (ContinuousLinearMap.fst ℝ F ℝ).comp (ContinuousLinearMap.snd ℝ E (F × ℝ))
  have lj : ∀ x ∈ space L, π (j x) = x := fun _ _ => rfl
  have lk : ∀ y ∈ Q, σ (k y) = y := fun _ _ => rfl
  have aj : OnFaces L j := by
    intro s hs
    obtain ⟨b,hb⟩ := ap s hs
    obtain ⟨c,hc⟩ := ac s hs
    exact ⟨(AffineMap.id ℝ E).prod (b.prod c),fun y hy => Prod.ext rfl (Prod.ext (hb hy) (hc hy))⟩
  have pj : Piecewise (space L) j := ⟨_,L.fin,rfl,aj⟩
  have pk : Piecewise Q k := graphPL aq'
  have matchP : ∀ x ∈ P, j x = k (p x) := by
    intro x hx
    exact Prod.ext (left hx).symm (Prod.ext rfl hx.2)
  have cross : ∀ x ∈ space L, ∀ y ∈ Q, j x = k y ↔ h x = i y := by
    intro x hx y hy
    constructor
    · intro e
      have c : χ x = 1 := congrArg (fun z : E × F × ℝ => z.2.2) e
      obtain ⟨dx,ex⟩ := one x hx c
      exact (inv.1 dx).symm.trans (congrArg i (ex.trans (congrArg σ e)))
    · intro e
      have c := (near x hx ⟨y,hy,e.symm⟩).self_of_nhdsWithin hx
      have eq := (one x hx c).2.symm.trans ((congrArg a.coord e).trans (inv.2 (qv hy)))
      exact (matchP x ⟨hx,c⟩).trans (congrArg k eq)
  obtain ⟨M,em,fj,fk,fd,faces⟩ := meshUnion aj pk fam
  obtain ⟨g,eg,ej,ek⟩ := glueEmbedding π σ lj lk pj pk em hh (ci.mono qv)
    (inv.2.injOn.mono qv) cross
  refine ⟨M,g,j,k,pj,pk,fun x hx => ⟨rfl,ej x hx⟩,fun y hy => ⟨rfl,ek y hy⟩,
    em,fj,fk,fd,eg,?_⟩
  have cg := continuousOn_iff_continuous_domRestrict.mpr eg.continuous
  intro b hb
  constructor
  · intro z hz bz
    by_cases zk : z ∈ k '' Q
    · have az : g z ∈ a.dom := by
        obtain ⟨y,hy,rfl⟩ := zk
        rw [ek y hy]; exact mi (qv hy)
      apply transfer_bi hA ha hb hz cg ⟨az,bz⟩
      let T := p '' P ∪ Q
      have loc : ∀ᶠ w in 𝓝[space M] z, w ∈ k '' T ∧ (a.coord ∘ g) w = id (σ w) := by
        apply nearUnion em (Poly.image pj).compact.isClosed
        · rintro ⟨x,hx,rfl⟩
          obtain ⟨y,hy,e⟩ := zk
          have n := near x hx ⟨y,hy,((cross x hx y hy).mp e.symm).symm⟩
          have mt : Set.MapsTo π (j '' space L) (space L) := by
            rintro _ ⟨v,hv,rfl⟩; exact hv
          have td : Tendsto π (𝓝[j '' space L] (j x)) (𝓝[space L] x) :=
            π.continuous.continuousWithinAt.tendsto_nhdsWithin mt
          filter_upwards [td.eventually n,self_mem_nhdsWithin] with w hw hw'
          obtain ⟨v,hv,rfl⟩ := hw'
          have vp : v ∈ P := ⟨hv,hw⟩
          exact ⟨⟨p v,Or.inl ⟨v,vp,rfl⟩,(matchP v vp).symm⟩,
            (congrArg a.coord (ej v hv)).trans (one v hv hw).2⟩
        · rintro _ ⟨y,hy,rfl⟩
          exact ⟨⟨y,Or.inr hy,rfl⟩,(congrArg a.coord (ek y hy)).trans (inv.2 (qv hy))⟩
      exact biGraph σ (fun _ _ => rfl) (graphPL aq) loc
        (Set.image_mono Set.subset_union_right zk) (identityBi T _)
    · have zj : z ∈ j '' space L := (em.subset hz).resolve_right zk
      obtain ⟨x,hx,rfl⟩ := zj
      rw [ej x hx] at bz
      refine biGraph π lj pj ?_ ⟨x,hx,rfl⟩ ((hh.2 b hb).1 x hx bz)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((Poly.image pk).compact.isClosed.isOpen_compl.mem_nhds zk)] with w hw hn
      obtain ⟨v,hv,rfl⟩ := (em.subset hw).resolve_right hn
      exact ⟨⟨v,hv,rfl⟩,congrArg b.coord (ej v hv)⟩
  · intro s hs z hz bz
    have hn : s.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨z,hz⟩)
    rcases faces s hs hn with ⟨t,ht,st⟩|⟨T,tq,st,af⟩
    · obtain ⟨x,hx,rfl⟩ := st hz
      rw [ej x (in_space ht hx)] at bz
      have hr : RegularAt (hull t) (b.coord ∘ h) x := (hh.2 b hb).2 t ht x hx bz
      exact (rankGraph π (fun v hv => lj v (in_space ht hv)) (aj t ht)
        (v := b.coord ∘ g) (fun v hv => congrArg b.coord (ej v (in_space ht hv))) hx hr).restrict
          st EventuallyEq.rfl
    · obtain ⟨y,hy,rfl⟩ := st hz
      have ay : g (k y) ∈ a.dom := by rw [ek y (tq hy)]; exact mi (qv (tq hy))
      apply transfer_rank hA ha hb hz (cg.mono (in_space hs)) ⟨ay,bz⟩
      exact (rankGraph σ (fun v hv => lk v (tq hv)) af (v := a.coord ∘ g)
        (fun v hv => (congrArg a.coord (ek v (tq hv))).trans (inv.2 (qv (tq hv))))
        hy (identityRank T y)).restrict st EventuallyEq.rfl


/-- The geometric premises of extend in any linear coordinates, including
the zero-dimensional case. -/
lemma cubeData {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] F) :
    let cube := fun r : ℝ => Set.univ.pi (fun _ : Fin n => Set.Icc (-r) r)
    Poly (e '' cube 2) ∧ IsCompact (e '' cube 3) ∧
      e '' cube 2 ⊆ interior (e '' cube 3) := by
  intro cube
  have box : ∀ r : ℝ, 0 ≤ r → Poly (e '' cube r) := by
    intro r hr
    let T := Set.univ.pi (fun _ : Fin n => ({-r,r} : Set ℝ))
    have fin : T.Finite := Set.Finite.pi (fun _ => (Set.finite_singleton r).insert (-r))
    have eq : hull fin.toFinset = cube r := by
      rw [hull,Set.Finite.coe_toFinset]
      unfold T cube
      simp only [convexHull_pi,convexHull_pair,segment_eq_Icc (neg_le_self hr)]
    apply Poly.image
    rw [← eq]
    exact ⟨{fin.toFinset},Set.finite_singleton _,by simp,
      fun _ _ => ⟨e.toLinearEquiv.toLinearMap.toAffineMap,fun _ _ => rfl⟩⟩
  refine ⟨box 2 (by norm_num),(box 3 (by norm_num)).compact,?_⟩
  refine Set.Subset.trans (b := e '' interior (cube 3)) ?_ (interior_maximal (Set.image_mono interior_subset) (e.isOpenMap _ isOpen_interior))
  apply Set.image_mono
  unfold cube
  rw [interior_pi_set Set.finite_univ]
  intro x hx j hj
  rw [interior_Icc]
  obtain ⟨h1,h2⟩ := hx j hj
  constructor <;> linarith

end IndexGeometry.TOP08.CubeExtension
