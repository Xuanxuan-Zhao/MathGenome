import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderMixedSides
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.Handles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare

noncomputable section
/-! Gluing local isotopies on the two sides of the attaching wall. -/
namespace JointTopology.Reorder.Mixed.Extension
open Set Topology Filter CollarComparison
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma nice_congr {f g : E → E} {x : E} (h : Nice f x) (e : f =ᶠ[𝓝 x] g) :
    Nice g x := by
  obtain ⟨U,o,u,c⟩ := h
  obtain ⟨V,v,o',w⟩ := mem_nhds_iff.mp e
  exact ⟨_,o.inter o',⟨u,w⟩,(c.mono inter_subset_left).congr fun _ h => (v h.2).symm⟩

lemma localInverse {f : E → E} {x : E} (h : Nice f x)
    (hi : Function.Injective (fderiv ℝ f x)) :
    (∃ V ∈ 𝓝 x, InjOn f V) ∧ map f (𝓝 x) = 𝓝 (f x) ∧
    ∃ g : E → E, g (f x) = x ∧ Nice g (f x) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  obtain ⟨U,o,u,c⟩ := h
  obtain ⟨j,hx,rfl,cj⟩ := Surgery.Radial.smoothInverse o c u hi
  exact ⟨⟨_,j.open_source.mem_nhds hx,j.injOn⟩, j.map_nhds_eq hx,
    j.symm,j.left_inv hx,⟨_,j.open_target,j.map_source hx,cj⟩,
    (j.open_target.eventually_mem (j.map_source hx)).mono fun _ h => j.right_inv h⟩

/-- Moving a compactly supported map a small amount in a smooth family
gives a global diffeomorphism, provided the central map is the identity. -/
lemma smallMotion {K : Set E} (hc : IsCompact K) {a : ℝ} {f : ℝ → E → E}
    (hid : ∀ x, f a x = x) (out : ∀ t x, x ∉ K → f t x = x)
    (smooth : ∀ x ∈ K, Nice (fun z : ℝ × E => f z.1 z.2) (a,x)) :
    ∀ᶠ t in 𝓝 a, Function.Bijective (f t) ∧ ContDiff ℝ ∞ (f t) ∧
      ∀ x, Function.Injective (fderiv ℝ (f t) x) := by
  classical
  let T : ℝ × E → ℝ × E := fun z => (z.1,f z.1 z.2)
  have patch (x) (hx : x ∈ K) :
      (∃ V ∈ 𝓝 (a,x), InjOn T V) ∧ ContinuousAt T (a,x) ∧
        ∀ᶠ z in 𝓝 (a,x), Nice T z ∧ Function.Injective (fderiv ℝ T z) ∧
          ∃ y, T y = z := by
    obtain ⟨U,o,u,c⟩ := smooth x hx
    obtain ⟨j,hj,ej,cj⟩ := Surgery.Radial.sliceInverse
      (fun z : ℝ × E => f z.1 z.2) o c u (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := x))
      (mem_univ x) (Eventually.of_forall hid)
    change (j : ℝ × E → ℝ × E) = T at ej
    have ha : (a,x) ∈ j.target := by
      have h := j.map_source hj
      rw [ej] at h
      simpa [T,hid] using h
    refine ⟨⟨_,j.open_source.mem_nhds hj,ej ▸ j.injOn⟩,ej ▸ j.continuousAt hj,?_⟩
    filter_upwards [j.open_source.eventually_mem hj,j.open_target.eventually_mem ha,
      o.eventually_mem u] with z hs ht hz
    have hn : Nice T z := ⟨U,o,hz,contDiffOn_fst.prodMk c⟩
    refine ⟨hn,?_,j.symm z,by rw [← ej,j.right_inv ht]⟩
    have hd := (cj.contDiffAt (j.open_target.mem_nhds (j.map_source hs))).differentiableAt
      (by simp)
    have dj : DifferentiableAt ℝ j z := ej.symm ▸ hn.diff
    have ee : j.symm ∘ j =ᶠ[𝓝 z] id :=
      (j.open_source.eventually_mem hs).mono fun _ h => j.left_inv h
    rw [← ej]
    intro v w he
    have eq := (hd.hasFDerivAt.comp z dj.hasFDerivAt).congr_of_eventuallyEq ee.symm
    have l := eq.unique (hasFDerivAt_id (𝕜 := ℝ) z)
    simpa using (show (ContinuousLinearMap.id ℝ (ℝ × E)) v =
        (ContinuousLinearMap.id ℝ (ℝ × E)) w by rw [← l]; simp [he])
  have inj : InjOn T ({a} ×ˢ K) := by
    rintro ⟨s,x⟩ ⟨hs,_⟩ ⟨t,y⟩ ⟨ht,_⟩
    change s = a at hs
    change t = a at ht
    subst s t
    simp [T,hid]
  obtain ⟨V,o,sub,iv⟩ := inj.exists_isOpen_superset (isCompact_singleton.prod hc)
    (by rintro ⟨t,x⟩ ⟨ht,hx⟩; change t = a at ht; subst t; exact (patch x hx).2.1)
    (by rintro ⟨t,x⟩ ⟨ht,hx⟩; change t = a at ht; subst t; exact (patch x hx).1)
  have step : ∀ᶠ t in 𝓝 a, ∀ x ∈ K, (t,x) ∈ V ∧ T (t,x) ∈ V ∧
      Nice T (t,x) ∧ Function.Injective (fderiv ℝ T (t,x)) ∧ ∃ y, T y = (t,x) := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have hv := o.mem_nhds (sub (show (a,x) ∈ {a} ×ˢ K from ⟨rfl,hx⟩))
    have ht : V ∈ 𝓝 (T (a,x)) := by simpa [T,hid] using hv
    filter_upwards [hv,(patch x hx).2.1.preimage_mem_nhds ht,(patch x hx).2.2] with z h1 h2 h3
    exact ⟨h1,h2,h3⟩
  filter_upwards [step] with t ht
  have reg (x : E) : Nice (f t) x ∧ Function.Injective (fderiv ℝ (f t) x) := by
    by_cases hx : x ∈ K
    · obtain ⟨_,_,h,i,_⟩ := ht x hx
      have ins : Nice (fun u : E => (t,u)) x :=
        Nice.of_global (contDiff_const.prodMk contDiff_id)
      have g : Nice (f t) x := (Nice.of_global contDiff_snd).comp (h.comp ins)
      refine ⟨g,?_⟩
      have d := h.diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
      have eq := d.unique ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk g.diff.hasFDerivAt)
      intro u v e
      apply_fun (fun w : E => ((0:ℝ),w)) using (fun _ _ h => congrArg Prod.snd h)
      apply i
      simpa using (show (fderiv ℝ T (t,x)) (0,u) = (fderiv ℝ T (t,x)) (0,v) by
        have h1 := DFunLike.congr_fun eq u
        have h2 := DFunLike.congr_fun eq v
        simpa [e] using h1.trans (by simpa [e] using h2.symm))
    · have e : f t =ᶠ[𝓝 x] id := (hc.isClosed.isOpen_compl.eventually_mem hx).mono
        fun y hy => out _ _ hy
      rw [e.fderiv_eq,fderiv_id]
      exact ⟨nice_congr (Nice.of_global contDiff_id) e.symm,fun _ _ h => h⟩
  refine ⟨⟨?_,?_⟩,contDiff_iff_contDiffAt.mpr ?_,fun x => (reg x).2⟩
  · intro x y e
    by_cases hx : x ∈ K
    · have hy : (t,y) ∈ V := by
        by_cases hy : y ∈ K
        · exact (ht y hy).1
        rw [← out t y hy,← e]
        exact (ht x hx).2.1
      exact congrArg Prod.snd (iv (ht x hx).1 hy (Prod.ext rfl e))
    by_cases hy : y ∈ K
    · have hv : (t,x) ∈ V := by rw [← out t x hx,e]; exact (ht y hy).2.1
      exact congrArg Prod.snd (iv hv (ht y hy).1 (Prod.ext rfl e))
    rwa [out t x hx,out t y hy] at e
  · intro x
    by_cases hx : x ∈ K
    · obtain ⟨⟨s,y⟩,h⟩ := (ht x hx).2.2.2.2
      obtain ⟨rfl,e⟩ : s = t ∧ f s y = x := Prod.mk.inj h
      exact ⟨y,e⟩
    exact ⟨x,out t x hx⟩
  · intro x
    obtain ⟨U,o,u,h⟩ := (reg x).1
    exact h.contDiffAt (o.mem_nhds u)


lemma invNice (f : E ≃ E) (c : ContDiff ℝ ∞ f)
    (i : ∀ x, Function.Injective (fderiv ℝ f x)) : ContDiff ℝ ∞ f.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨_,_,g,_,hg,eg⟩ := localInverse (Nice.of_global c) (i (f.symm y))
  rw [f.apply_symm_apply] at hg eg
  obtain ⟨U,o,u,h⟩ := hg
  exact (h.contDiffAt (o.mem_nhds u)).congr_of_eventuallyEq
    (eg.mono fun z hz => f.injective ((f.apply_symm_apply z).trans hz.symm))

/-- Two changes of coordinates share a prescribed trace. The family of
subsets records the sides and faces that each change must preserve. -/
structure Pair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Bool → Set (Set E)) (T U : Set E) where
  f : Bool → E ≃ E
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  back : ∀ i, ContDiff ℝ ∞ (f i).symm
  keep : ∀ i D, D ∈ A i → ∀ x, f i x ∈ D ↔ x ∈ D
  trace : ∀ i x, f i x ∈ T ↔ x ∈ T
  agree : EqOn (f false) (f true) T
  out : ∀ i x, x ∉ U → f i x = x

variable {A : Bool → Set (Set E)} {T U K : Set E}
def Pair.refl : Pair E A T U where
  f _ := Equiv.refl _
  smooth _ := contDiff_id
  back _ := contDiff_id
  keep _ _ _ _ := Iff.rfl
  trace _ _ := Iff.rfl
  agree _ _ := rfl
  out _ _ _ := rfl

def Pair.trans (p q : Pair E A T U) : Pair E A T U where
  f i := (p.f i).trans (q.f i)
  smooth i := (q.smooth i).comp (p.smooth i)
  back i := (p.back i).comp (q.back i)
  keep i D h x := (q.keep i D h _).trans (p.keep i D h x)
  trace i x := (q.trace i _).trans (p.trace i x)
  agree x hx := (q.agree ((p.trace false x).mpr hx)).trans
    (congrArg (q.f true) (p.agree hx))
  out i x hx := (congrArg (q.f i) (p.out i x hx)).trans (q.out i x hx)

def Pair.symm (p : Pair E A T U) : Pair E A T U where
  f i := (p.f i).symm
  smooth := p.back
  back := p.smooth
  keep i D h x := by simpa using (p.keep i D h ((p.f i).symm x)).symm
  trace i x := by simpa using (p.trace i ((p.f i).symm x)).symm
  agree x hx := by
    have h : (p.f false).symm x ∈ T := (p.trace false _).mp (by simpa using hx)
    exact (p.f true).injective ((p.agree h).symm.trans
      (((p.f false).apply_symm_apply x).trans ((p.f true).apply_symm_apply x).symm))
  out i x hx := (p.f i).injective (((p.f i).apply_symm_apply x).trans (p.out i x hx).symm)

lemma cutoff {V : Set E} (hk : IsCompact K) (o : IsOpen V) (sub : K ⊆ V) :
    ∃ (B : Set E) (χ : E → ℝ), IsCompact B ∧ B ⊆ V ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∉ B, χ x = 0) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨B,c,hB,bv⟩ := exists_compact_between hk o sub
  obtain ⟨D,d,hD,db⟩ := exists_compact_between hk isOpen_interior hB
  obtain ⟨χ,hχ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior d.isClosed db
  refine ⟨B,χ,c,bv,hχ,fun x h => ?_,fun x h => ?_⟩
  · by_contra hn
    exact h (interior_subset (hs ▸ (show x ∈ Function.support χ from hn)))
  exact (isOpen_interior.eventually_mem (hD h)).mono fun y hy => (he y).mp (interior_subset hy)


/-- Invert a local diffeomorphism simultaneously along a compact set
on which it fixes every point. -/
lemma invertAlong (hk : IsCompact K) (g : E → E) (fix : ∀ x ∈ K, g x = x)
    (reg : ∀ x ∈ K, Nice g x ∧ Function.Injective (fderiv ℝ g x)) :
    ∃ r : E → E, ∀ x ∈ K, r x = x ∧ Nice r x ∧
      (∀ᶠ y in 𝓝 x, r (g y) = y) ∧ (∀ᶠ y in 𝓝 x, g (r y) = y) := by
  have inj : InjOn g K := fun x hx y hy h => (fix x hx).symm.trans (h.trans (fix y hy))
  have h := fun x hx => localInverse (reg x hx).1 (reg x hx).2
  obtain ⟨V,o,sub,iv⟩ := inj.exists_isOpen_superset hk
    (fun x hx => (reg x hx).1.diff.continuousAt) (fun x hx => (h x hx).1)
  let r := Function.invFunOn g V
  refine ⟨r,?_⟩
  intro x hx
  have l : ∀ᶠ y in 𝓝 x, r (g y) = y :=
    (o.eventually_mem (sub hx)).mono fun _ hy => iv.leftInvOn_invFunOn hy
  have fx := fix x hx
  obtain ⟨u,ux,hu,eu⟩ := (h x hx).2.2
  rw [fx] at hu eu ux
  have e : u =ᶠ[𝓝 x] r := by
    filter_upwards [hu.diff.continuousAt.eventually (show ∀ᶠ z in 𝓝 (u x), r (g z) = z by
      rwa [ux]),eu] with y hy ey
    rw [ey] at hy
    exact hy.symm
  exact ⟨e.eq_of_nhds.symm.trans ux,nice_congr hu e,l,(e.fun_comp g).symm.trans eu⟩

def Compatible (A : Bool → Set (Set E)) (T : Set E) (F : Bool → E → E) (x : E) : Prop :=
  (∀ i D, D ∈ A i → (F i x ∈ D ↔ x ∈ D)) ∧
    (∀ i, F i x ∈ T ↔ x ∈ T) ∧ (x ∈ T → F false x = F true x)

def Related (A : Bool → Set (Set E)) (T U K : Set E) (F G : Bool → E → E) :=
  ∃ p : Pair E A T U, ∀ i x, x ∈ K → p.f i ∘ F i =ᶠ[𝓝 x] G i

omit [FiniteDimensional ℝ E] in
lemma Related.symm {F G : Bool → E → E} (h : Related A T U K F G) :
    Related A T U K G F := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.symm,fun i x hx => ?_⟩
  filter_upwards [hp i x hx] with y hy
  exact (congrArg (p.f i).symm hy.symm).trans ((p.f i).symm_apply_apply _)

omit [FiniteDimensional ℝ E] in
lemma Related.trans {F G H : Bool → E → E} (h : Related A T U K F G)
    (h' : Related A T U K G H) : Related A T U K F H := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.trans q,fun i x hx => ((hp i x hx).fun_comp (q.f i)).trans (hq i x hx)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma inverseCompatible {g r : Bool → E → E} {x : E}
    (gc : ∀ᶠ y in 𝓝 x, Compatible A T g y)
    (rc : ∀ i, Tendsto (r i) (𝓝 x) (𝓝 x))
    (left : ∀ i, ∀ᶠ y in 𝓝 x, r i (g i y) = y)
    (right : ∀ i, ∀ᶠ y in 𝓝 x, g i (r i y) = y) :
    ∀ᶠ y in 𝓝 x, Compatible A T r y := by
  filter_upwards [eventually_all.mpr fun i => (rc i).eventually gc,
    eventually_all.mpr right, (rc false).eventually (left true)] with y hc he hl
  have tr (i) : r i y ∈ T ↔ y ∈ T := by
    have h := (hc i).2.1 i
    rw [he] at h
    exact h.symm
  refine ⟨fun i D h => ?_,tr,?_⟩
  · have e := (hc i).1 i D h
    rw [he] at e
    exact e.symm
  · intro hy
    rw [← (hc false).2.2 ((tr false).mpr hy),he] at hl
    exact hl.symm


variable {a : ℝ} {H : ℝ → Bool → E → E}

lemma timeStep (hk : IsCompact K) (o : IsOpen U) (sub : K ⊆ U)
    (fix : ∀ i x, x ∈ K → H a i x = x)
    (reg : ∀ i x, x ∈ K → Nice (fun z : ℝ × E => H z.1 i z.2) (a,x) ∧
      Function.Injective (fderiv ℝ (H a i) x))
    (pres : ∀ x ∈ K, ∀ᶠ z : ℝ × E in 𝓝 (a,x), Compatible A T (H z.1) z.2) :
    ∀ᶠ t in 𝓝 a, Related A T U K (H a) (H t) := by
  classical
  have ns (i x) (hx : x ∈ K) : Nice (H a i) x :=
    (reg i x hx).1.comp (Nice.of_global (contDiff_const.prodMk contDiff_id))
  choose r hr using fun i =>
    invertAlong hk (H a i) (fix i) (fun x hx => ⟨ns i x hx,(reg i x hx).2⟩)
  let good := fun y : E => Compatible A T r y ∧ ∀ i,
    H a i (r i y) = y ∧ Nice (r i) y ∧
      Nice (fun z : ℝ × E => H z.1 i z.2) (a,r i y) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (a,r i y), Compatible A T (H z.1) z.2
  let V := U ∩ interior {y | good y}
  have vo : IsOpen V := o.inter isOpen_interior
  have vk : K ⊆ V := by
    intro x hx
    refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    have rc (i) : Tendsto (r i) (𝓝 x) (𝓝 x) := by
      simpa only [(hr i x hx).1] using (hr i x hx).2.1.diff.continuousAt.tendsto
    have hc : ∀ᶠ y in 𝓝 x, Compatible A T (H a) y :=
      (continuousAt_const.prodMk continuousAt_id).eventually (pres x hx)
    apply Filter.Eventually.and (inverseCompatible hc rc
      (fun i => (hr i x hx).2.2.1) (fun i => (hr i x hx).2.2.2))
    apply eventually_all.mpr
    intro i
    have c : Tendsto (fun y => (a,r i y)) (𝓝 x) (𝓝 (a,x)) :=
      tendsto_const_nhds.prodMk_nhds (rc i)
    exact (hr i x hx).2.2.2.and ((hr i x hx).2.1.near.and
      ((c.eventually (reg i x hx).1.near).and
        (c.eventually (eventually_eventually_nhds.mpr (pres x hx)))))
  have vg : ∀ y ∈ V, good y := fun _ h => (show interior {y | good y} ⊆ {y | good y} from interior_subset) h.2
  obtain ⟨B,χ,bc,bv,cχ,zχ,eχ⟩ := cutoff hk vo vk
  let τ := fun (z : ℝ × E) => a + χ z.2 * (z.1-a)
  have ct : ContDiff ℝ ∞ τ := contDiff_const.add
    ((cχ.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
  let f := fun i t y => if y ∈ V then H (τ (t,y)) i (r i y) else y
  have eq (i t y) (hy : y ∈ V) : f i t y = H (τ (t,y)) i (r i y) := ite_eq_left hy
  have out (i t y) (hy : y ∉ B) : f i t y = y := by
    by_cases h : y ∈ V
    · rw [eq i t y h]; simpa [τ,zχ y hy] using ((vg y h).2 i).1
    exact ite_eq_right h
  have central (i y) : f i a y = y := by
    by_cases h : y ∈ V
    · rw [eq i a y h]
      simpa [τ] using ((vg y h).2 i).1
    exact ite_eq_right h
  have near (i) (y) (hy : y ∈ B) :
      Nice (fun z : ℝ × E => f i z.1 z.2) (a,y) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (a,y), Compatible A T (H (τ z)) (r i z.2) := by
    obtain ⟨_,nr,nh,hp⟩ := (vg y (bv hy)).2 i
    let w := fun z : ℝ × E => (τ z,r i z.2)
    have nw : Nice w (a,y) :=
      (Nice.of_global ct).pair (nr.comp (Nice.of_global contDiff_snd))
    have we : w (a,y) = (a,r i y) := by simp [w,τ]
    rw [← we] at nh hp
    refine ⟨?_,nw.diff.continuousAt.eventually hp⟩
    obtain ⟨D,d,hd,h⟩ := nh.comp nw
    refine ⟨D ∩ Prod.snd ⁻¹' V,d.inter (vo.preimage continuous_snd),⟨hd,bv hy⟩,
      (h.mono inter_subset_left).congr fun z hz => eq _ _ _ hz.2⟩
  have pc : ∀ᶠ t in 𝓝 a, ∀ y ∈ B, ∀ i, Compatible A T (H (τ (t,y))) (r i y) := by
    apply bc.eventually_forall_of_forall_eventually
    exact fun y hy => eventually_all.mpr fun i => (near i y hy).2
  filter_upwards [eventually_all.mpr fun i =>
    smallMotion bc (central i) (out i) (fun y hy => (near i y hy).1),pc] with t ht pt
  have co (y) : Compatible A T (fun i => f i t) y := by
    by_cases hy : y ∈ B
    · have c := (vg y (bv hy)).1
      unfold Compatible; simp only [eq _ _ y (bv hy)]
      refine ⟨fun i D h => ((pt y hy i).1 i D h).trans (c.1 i D h),
        fun i => ((pt y hy i).2.1 i).trans (c.2.1 i),fun h => ?_⟩
      exact ((pt y hy false).2.2 ((c.2.1 false).mpr h)).trans
        (congrArg (H _ true) (c.2.2 h))
    · unfold Compatible; simp [out _ _ y hy]
  let P : Pair E A T U := {
    f := fun i => Equiv.ofBijective (f i t) (ht i).1
    smooth := fun i => (ht i).2.1
    back := fun i => invNice (Equiv.ofBijective (f i t) (ht i).1)
      (ht i).2.1 (ht i).2.2
    keep := fun i D h x => (co x).1 i D h
    trace := fun i x => (co x).2.1 i
    agree := fun x h => (co x).2.2 h
    out := fun i x h => out i t x (fun b => h (bv b).1) }
  refine ⟨P,?_⟩
  intro i x hx
  have c : Tendsto (H a i) (𝓝 x) (𝓝 x) := by
    simpa only [fix i x hx] using (ns i x hx).diff.continuousAt.tendsto
  filter_upwards [c.eventually (vo.eventually_mem (vk hx)),c.eventually (eχ x hx),
    (hr i x hx).2.2.1] with y hv he hl
  change f i t (H a i y) = _
  rw [eq _ _ _ hv,hl,show τ (t,H a i y) = t by unfold τ; simp [he]]


/-- Simultaneous extension of two families of germs, preserving their
shared restriction and all the designated strata. -/
theorem extendPair (hk : IsCompact K) (o : IsOpen U) (sub : K ⊆ U)
    (fix : ∀ a : unitInterval, ∀ i x, x ∈ K → H a i x = x)
    (reg : ∀ a : unitInterval, ∀ i x, x ∈ K →
      Nice (fun z : ℝ × E => H z.1 i z.2) (a.val,x) ∧
      Function.Injective (fderiv ℝ (H a i) x))
    (pres : ∀ a : unitInterval, ∀ x ∈ K,
      ∀ᶠ z : ℝ × E in 𝓝 (a.val,x), Compatible A T (H z.1) z.2) :
    Related A T U K (H 0) (H 1) := by
  let D := {t : unitInterval | Related A T U K (H 0) (H t)}
  have step (a : unitInterval) : ∀ᶠ t : unitInterval in 𝓝 a,
      Related A T U K (H a) (H t) :=
    continuous_subtype_val.continuousAt.eventually (timeStep hk o sub (fix a) (reg a) (pres a))
  have hc : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      exact (step a).mono fun t ht h => ha (Related.trans h ht.symm)
    · refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      exact (step a).mono fun t ht => Related.trans ha ht
  have h0 : (0 : unitInterval) ∈ D := ⟨Pair.refl,fun _ _ _ => .rfl⟩
  have h1 : (1 : unitInterval) ∈ D := hc.eq_univ ⟨_,h0⟩ ▸ mem_univ _
  exact h1
end JointTopology.Reorder.Mixed.Extension


namespace JointTopology.Reorder.Mixed.Corner
open HandleData Set Filter Topology CollarComparison
open scoped ContDiff

/-- The old side and the handle side without width restrictions. -/
def cone (i : Bool) : Set Plane :=
  if i then Iic 0 ×ˢ Ici 0 else Ici 0 ×ˢ univ

lemma coneUnique (i : Bool) : UniqueDiffWithinAt ℝ (cone i) (0,0) := by
  cases i
  · exact (uniqueDiffWithinAt_Ici 0).prod uniqueDiffWithinAt_univ
  · exact (uniqueDiffWithinAt_Iic 0).prod (uniqueDiffWithinAt_Ici 0)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
abbrev Space (B : Type) := B × Plane
abbrev origin (b : B) : Space B := (b,0,0)
def uAxis (B : Type) [Zero B] : Space B := (0,1,0)
def vAxis (B : Type) [Zero B] : Space B := (0,0,1)

lemma inverseDerivative {b : B} {F G : Space B → Space B} {i : Bool}
    (hf : DifferentiableAt ℝ F (origin b)) (hg : DifferentiableAt ℝ G (F (origin b)))
    (inv : ∀ᶠ x in 𝓝 (origin b), x.2 ∈ cone i → G (F x) = x) :
    Function.Injective (fderiv ℝ F (origin b)) := by
  have hu : UniqueDiffWithinAt ℝ (univ ×ˢ cone i) (origin b) :=
    uniqueDiffWithinAt_univ.prod (coneUnique i)
  have e : G ∘ F =ᶠ[𝓝[univ ×ˢ cone i] (origin b)] id := by
    filter_upwards [self_mem_nhdsWithin,inv.filter_mono nhdsWithin_le_nhds] with x hx h
    exact h hx.2
  have hz : origin b ∈ univ ×ˢ cone i := by cases i <;> simp [origin,cone]
  have hd := hu.eq (hg.hasFDerivAt.comp _ hf.hasFDerivAt).hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) (origin b)).hasFDerivWithinAt.congr_of_eventuallyEq
      e (e.eq_of_nhdsWithin hz))
  intro x y h
  change ContinuousLinearMap.id ℝ (Space B) x = ContinuousLinearMap.id ℝ (Space B) y
  rw [← hd]
  simp [h]

lemma baseDerivative {b : B} {F : Space B → Space B}
    (hf : DifferentiableAt ℝ F (origin b))
    (fix : ∀ᶠ y in 𝓝 b, F (origin y) = origin y) (v : B) :
    fderiv ℝ F (origin b) (origin v) = origin v := by
  let j : B →L[ℝ] Space B := (ContinuousLinearMap.id ℝ B).prod 0
  have d : HasFDerivAt origin j b := j.hasFDerivAt
  have eq := (hf.hasFDerivAt.comp b d).congr_of_eventuallyEq
    (show origin =ᶠ[𝓝 b] F ∘ origin from fix.mono fun _ h => h.symm)
  exact DFunLike.congr_fun (eq.unique d) v

lemma decompose (x : Space B) :
    x = origin x.1 + x.2.1 • uAxis B + x.2.2 • vAxis B := by
  ext <;> simp [origin,uAxis,vAxis]

lemma upperInjective {L : Space B →L[ℝ] Space B}
    (base : ∀ v, L (origin v) = origin v)
    (tri : (L (vAxis B)).2.1 = 0)
    (u : (L (uAxis B)).2.1 ≠ 0) (v : (L (vAxis B)).2.2 ≠ 0) :
    Function.Injective L := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨z,x,y⟩ e
  rw [decompose (z,x,y),map_add,map_add,base,map_smul,map_smul] at e
  have hx := congrArg (fun p : Space B => p.2.1) e
  simp [origin,tri,u] at hx
  subst x
  have hy := congrArg (fun p : Space B => p.2.2) e
  simp [origin,v] at hy
  subst y
  simpa [origin] using e

lemma diagonalNe {L : Space B →L[ℝ] Space B}
    (base : ∀ v, L (origin v) = origin v)
    (tri : (L (vAxis B)).2.1 = 0) (inj : Function.Injective L) :
    (L (uAxis B)).2.1 ≠ 0 ∧ (L (vAxis B)).2.2 ≠ 0 := by
  have nv : (L (vAxis B)).2.2 ≠ 0 := by
    intro h
    have eq : vAxis B = origin (L (vAxis B)).1 := inj
      ((show L (vAxis B) = origin (L (vAxis B)).1 from Prod.ext rfl (Prod.ext tri h)).trans (base _).symm)
    exact one_ne_zero (congrArg (fun p : Space B => p.2.2) eq)
  refine ⟨?_,nv⟩
  intro h
  let c := (L (uAxis B)).2.2 / (L (vAxis B)).2.2
  let x := uAxis B - c • vAxis B
  have e : L x = origin (L x).1 := by
    refine Prod.ext rfl ?_
    apply Prod.ext
    · simp [x,h,tri]
    · simp [x,c,div_mul_cancel₀ _ nv]
  have eq := inj (e.trans (base _).symm)
  have := congrArg (fun p : Space B => p.2.1) eq
  simp [x,uAxis,vAxis] at this


lemma diagPositive {F : Space B → Space B} {b : B} {i : Bool}
    (d : DifferentiableAt ℝ F (origin b))
    (fix : ∀ᶠ y in 𝓝 b, F (origin y) = origin y)
    (inj : Function.Injective (fderiv ℝ F (origin b)))
    (wall : ∀ᶠ v in 𝓝 (0:ℝ), 0 ≤ v → (F (b,0,v)).2.1 = 0 ∧ 0 ≤ (F (b,0,v)).2.2)
    (side : ∀ᶠ u in 𝓝 (0:ℝ), (u,0) ∈ cone i → (F (b,u,0)).2 ∈ cone i) :
    let L := fderiv ℝ F (origin b)
    (L (vAxis B)).2.1 = 0 ∧ 0 < (L (uAxis B)).2.1 ∧ 0 < (L (vAxis B)).2.2 := by
  let L := fderiv ℝ F (origin b)
  have hz : (F (b,0,0)).2 = (0,0) := congrArg Prod.snd fix.self_of_nhds
  have dv : HasDerivAt (fun v : ℝ => (b,(0:ℝ),v)) (vAxis B) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have du : HasDerivAt (fun u : ℝ => (b,u,(0:ℝ))) (uAxis B) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have v1 : HasDerivAt (fun v => (F (b,0,v)).2.1) (L (vAxis B)).2.1 0 :=
    by have h := d.hasFDerivAt.snd.fst.comp_hasDerivAt_of_eq 0 dv rfl; exact h
  have v2 : HasDerivAt (fun v => (F (b,0,v)).2.2) (L (vAxis B)).2.2 0 :=
    by have h := d.hasFDerivAt.snd.snd.comp_hasDerivAt_of_eq 0 dv rfl; exact h
  have u1 : HasDerivAt (fun u => (F (b,u,0)).2.1) (L (uAxis B)).2.1 0 :=
    by have h := d.hasFDerivAt.snd.fst.comp_hasDerivAt_of_eq 0 du rfl; exact h
  have tri : (L (vAxis B)).2.1 = 0 := by
    apply tendsto_nhds_unique v1.tendsto_slope_zero_right
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,wall.filter_mono nhdsWithin_le_nhds] with v hv hw
    simp [hz,(hw (le_of_lt hv)).1]
  have ne := diagonalNe (baseDerivative d fix) tri inj
  refine ⟨tri,lt_of_le_of_ne ?_ ne.1.symm,lt_of_le_of_ne ?_ ne.2.symm⟩
  · cases i
    · apply ge_of_tendsto u1.tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin,side.filter_mono nhdsWithin_le_nhds] with u hu h
      have hu' : 0 ≤ u := le_of_lt hu
      have he : 0 ≤ (F (b,u,0)).2.1 := (h ⟨hu',trivial⟩).1
      simpa [hz] using mul_nonneg (inv_nonneg.mpr hu') he
    · apply ge_of_tendsto u1.tendsto_slope_zero_left
      filter_upwards [self_mem_nhdsWithin,side.filter_mono nhdsWithin_le_nhds] with u hu h
      have hu' : u ≤ 0 := le_of_lt hu
      have he : (F (b,u,0)).2.1 ≤ 0 := (h ⟨hu',show (0:ℝ) ≤ 0 from le_rfl⟩).1
      simpa [hz] using mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu') he
  · apply ge_of_tendsto v2.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,wall.filter_mono nhdsWithin_le_nhds] with v hv h
    have hv' : 0 ≤ v := le_of_lt hv
    simpa [hz] using mul_nonneg (inv_nonneg.mpr hv') (h hv').2

/-- A strictly positive transverse derivative controls the sign even as
the other coordinates (including isotopy time) vary. -/
lemma signNear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x v : X} (c : ContDiffAt ℝ ∞ f x)
    (h : 0 < fderiv ℝ f x v) :
    ∀ᶠ p : X × X in 𝓝 (x,x), ∀ r : ℝ, p.1 - p.2 = r • v → f p.2 = 0 →
      (0 ≤ f p.1 ↔ 0 ≤ r) ∧ (f p.1 ≤ 0 ↔ r ≤ 0) := by
  let a := fderiv ℝ f x v
  have hv : v ≠ 0 := fun e => by simp [e] at h
  have n := norm_pos_iff.mpr hv
  have pos : 0 < a / 2 / ‖v‖ := div_pos (half_pos h) n
  filter_upwards [(c.hasStrictFDerivAt (by simp)).isLittleO.def pos] with p hp
  intro r e he
  rw [e,he,sub_zero,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    ← mul_assoc,mul_right_comm,div_mul_cancel₀ _ n.ne'] at hp
  change |f p.1 - r * a| ≤ a / 2 * |r| at hp
  have ha : 0 < a := h
  rcases lt_trichotomy r 0 with hr|hr|hr
  · rw [abs_of_neg hr] at hp
    have hn : f p.1 < 0 := by nlinarith [(abs_le.mp hp).2]
    simp [hn.not_ge,hn.le,hr.not_ge,hr.le]
  · subst r
    simp at hp
    simp [hp]
  · rw [abs_of_pos hr] at hp
    have hn : 0 < f p.1 := by nlinarith [(abs_le.mp hp).1]
    simp [hn.not_ge,hn.le,hr.not_ge,hr.le]


lemma mixedNormal {F G : Space B → Space B} {b : B} {t : ℝ}
    (d : DifferentiableAt ℝ F (origin b)) (dg : DifferentiableAt ℝ G (origin b))
    (mix : ∀ y, (G y).2 = (1-t) • y.2 + t • (F y).2) (v : Space B) :
    (fderiv ℝ G (origin b) v).2 = (1-t) • v.2 + t • (fderiv ℝ F (origin b) v).2 := by
  have e : (fun y => (G y).2) =
      fun y => (1-t) • y.2 + t • (F y).2 := funext mix
  have h := dg.hasFDerivAt.snd
  rw [e] at h
  have h' := (hasFDerivAt_snd (𝕜 := ℝ) (p := origin b)).const_smul (1-t)
  exact DFunLike.congr_fun (h.unique (h'.add (d.hasFDerivAt.snd.const_smul t))) v

lemma mixPos {t a : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    0 < (1-t) + t * a := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h ha)

def Positive (F : Space B → Space B) (b : B) :=
  let L := fderiv ℝ F (origin b)
  (L (vAxis B)).2.1 = 0 ∧ 0 < (L (uAxis B)).2.1 ∧ 0 < (L (vAxis B)).2.2

lemma mixedPositive {F G : Space B → Space B} {b : B} {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (d : DifferentiableAt ℝ F (origin b))
    (dg : DifferentiableAt ℝ G (origin b))
    (mix : ∀ y, (G y).2 = (1-t) • y.2 + t • (F y).2)
    (h : Positive F b) : Positive G b := by
  obtain ⟨h1,h2,h3⟩ := h
  dsimp [Positive]
  rw [mixedNormal d dg mix (vAxis B),mixedNormal d dg mix (uAxis B)]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h1]
  exact ⟨by simp [vAxis],by simpa [uAxis] using mixPos ht h2,
    by simpa [vAxis] using mixPos ht h3⟩

lemma positiveInjective {G : Space B → Space B} {b : B}
    (dg : DifferentiableAt ℝ G (origin b)) (fix : ∀ᶠ y in 𝓝 b, G (origin y) = origin y)
    (h : Positive G b) : Function.Injective (fderiv ℝ G (origin b)) :=
  upperInjective (baseDerivative dg fix) h.1 h.2.1.ne' h.2.2.ne'


/-- The second defining function is needed on the whole quadrant but
only on the boundary hyperplane for the old piece. -/
def Faces (i : Bool) (F : Space B → Space B) (x : Space B) :=
  ((F x).2.1 = 0 ↔ x.2.1 = 0) ∧
  (0 ≤ (F x).2.1 ↔ 0 ≤ x.2.1) ∧ ((F x).2.1 ≤ 0 ↔ x.2.1 ≤ 0) ∧
  ((i = true ∨ x.2.1 = 0) → (0 ≤ (F x).2.2 ↔ 0 ≤ x.2.2))

lemma signs {i : Bool} {H : ℝ → Space B → Space B} {b : B} {a : ℝ}
    (n : Nice (fun z : ℝ × Space B => H z.1 z.2) (a,origin b))
    (p : Positive (H a) b)
    (zero : ∀ᶠ z : ℝ × Space B in 𝓝 (a,origin b),
      (H z.1 (z.2.1,0,z.2.2.2)).2.1 = 0 ∧
      ((i = true ∨ z.2.2.1 = 0) → (H z.1 (z.2.1,z.2.2.1,0)).2.2 = 0)) :
    ∀ᶠ z : ℝ × Space B in 𝓝 (a,origin b), Faces i (H z.1) z.2 := by
  let g : ℝ × Space B → Space B := fun z => H z.1 z.2
  have d : DifferentiableAt ℝ g (a,origin b) := n.diff
  obtain ⟨U,o,h,c⟩ := n
  have cd : ContDiffAt ℝ ∞ g (a,origin b) := c.contDiffAt (o.mem_nhds h)
  have de : ∀ v, fderiv ℝ (H a) (origin b) v = fderiv ℝ g (a,origin b) (0,v) := by
    intro v
    exact DFunLike.congr_fun (d.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right a (origin b))).fderiv v
  have u := p.2.1
  have v := p.2.2
  rw [de] at u v
  have du : 0 < fderiv ℝ (fun z => (g z).2.1) (a,origin b) (0,uAxis B) := by
    rw [d.hasFDerivAt.snd.fst.fderiv]
    exact u
  have dv : 0 < fderiv ℝ (fun z => (g z).2.2) (a,origin b) (0,vAxis B) := by
    rw [d.hasFDerivAt.snd.snd.fderiv]
    exact v
  let dropU := fun z : ℝ × Space B => (z.1,z.2.1,(0:ℝ),z.2.2.2)
  let dropV := fun z : ℝ × Space B => (z.1,z.2.1,z.2.2.1,(0:ℝ))
  have cu : Tendsto (fun z => (z,dropU z)) (𝓝 (a,origin b)) (𝓝 ((a,origin b),(a,origin b))) :=
    continuousAt_id.prodMk (show Continuous dropU by unfold dropU; fun_prop).continuousAt
  have cv : Tendsto (fun z => (z,dropV z)) (𝓝 (a,origin b)) (𝓝 ((a,origin b),(a,origin b))) :=
    continuousAt_id.prodMk (show Continuous dropV by unfold dropV; fun_prop).continuousAt
  filter_upwards [cu.eventually (signNear cd.snd.fst du),
    cv.eventually (signNear cd.snd.snd dv),zero] with z hu hv hz
  obtain ⟨l,r⟩ := hu z.2.2.1 (by ext <;> simp [dropU,uAxis]) hz.1
  refine ⟨le_antisymm_iff.trans ((r.and l).trans le_antisymm_iff.symm),l,r,fun e => ?_⟩
  exact (hv z.2.2.2 (by ext <;> simp [dropV,vAxis]) (hz.2 e)).1

def region (D : Set B) (i : Bool) := D ×ˢ cone i
def trace (D : Set B) := D ×ˢ {p : Plane | p.1 = 0 ∧ 0 ≤ p.2}

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
lemma compatible {D : Set B} {F : Bool → Space B → Space B} {x : Space B}
    (base : ∀ i, (F i x).1 ∈ D ↔ x.1 ∈ D)
    (faces : ∀ i, Faces i (F i) x)
    (agree : x ∈ trace D → F false x = F true x) :
    Extension.Compatible (fun i => {region D i}) (trace D) F x := by
  refine ⟨?_,?_,agree⟩
  · rintro i _ rfl
    cases i
    · exact (base false).and ((faces false).2.1.and (iff_of_true trivial trivial))
    · exact (base true).and ((faces true).2.2.1.and ((faces true).2.2.2 (Or.inl rfl)))
  · intro i
    have h := faces i
    exact (base i).and ⟨fun e =>
      ⟨h.1.mp e.1,(h.2.2.2 (Or.inr (h.1.mp e.1))).mp e.2⟩,
      fun e => ⟨h.1.mpr e.1,(h.2.2.2 (Or.inr e.1)).mpr e.2⟩⟩


section Rim
open Surgery.Radial
variable {k q : ℕ}
abbrev Base (k q : ℕ) := V k × V q
abbrev Ambient (k q : ℕ) := Space (Base k q)
def units (k q : ℕ) : Set (Base k q) := {b | ‖b.1‖ = 1 ∧ ‖b.2‖ = 1}
def regular (k q : ℕ) : Set (Base k q) := {b | b.1 ≠ 0 ∧ b.2 ≠ 0}

lemma regularOpen : IsOpen (regular k q) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

lemma unitRegular : units k q ⊆ regular k q :=
  fun _ h => ⟨norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero),
    norm_ne_zero_iff.mp (h.2.trans_ne one_ne_zero)⟩

def unit (b : Base k q) : Base k q := (normalizeV b.1,normalizeV b.2)
def scale (b y : Base k q) : Base k q := (‖b.1‖ • y.1,‖b.2‖ • y.2)

lemma unitOn {b : Base k q} (h : b ∈ units k q) : unit b = b :=
  Prod.ext (normalizeV_unit h.1) (normalizeV_unit h.2)
lemma scaleOn {b : Base k q} (h : b ∈ units k q) (y) : scale b y = y := by
  simp [scale,h.1,h.2]
lemma unitMem {b : Base k q} (h : b ∈ regular k q) : unit b ∈ units k q :=
  ⟨normalizeV_norm h.1,normalizeV_norm h.2⟩
lemma scaleUnit {b : Base k q} (h : b ∈ regular k q) : scale b (unit b) = b := by
  simp [unit,scale,normalizeV,smul_smul,norm_ne_zero_iff.mpr h.1,norm_ne_zero_iff.mpr h.2]
lemma scaleNorms (b : Base k q) {y} (h : y ∈ units k q) :
    ‖(scale b y).1‖ = ‖b.1‖ ∧ ‖(scale b y).2‖ = ‖b.2‖ := by
  simp [scale,norm_smul,h.1,h.2]
lemma recover {b y : Base k q} (h : b ∈ regular k q) (hy : y ∈ units k q) :
    unit (scale b y) = y := by
  obtain ⟨e,f⟩ := scaleNorms b hy
  unfold unit normalizeV
  rw [e,f]
  simp [scale,smul_smul,norm_ne_zero_iff.mpr h.1,norm_ne_zero_iff.mpr h.2]

lemma niceUnit {b : Base k q} (h : b ∈ regular k q) : Nice unit b := by
  have a : ContDiffOn ℝ ∞ (fun z : Base k q => z.1) (regular k q) := contDiffOn_fst
  have c : ContDiffOn ℝ ∞ (fun z : Base k q => z.2) (regular k q) := contDiffOn_snd
  refine ⟨_,regularOpen,h,?_⟩
  exact (((a.norm ℝ (fun _ hz => hz.1)).inv
    (fun _ hz => norm_ne_zero_iff.mpr hz.1)).smul a).prodMk
    (((c.norm ℝ (fun _ hz => hz.2)).inv (fun _ hz => norm_ne_zero_iff.mpr hz.2)).smul c)

lemma niceScale {b : Base k q} (h : b ∈ regular k q) (y : Base k q) :
    Nice (Function.uncurry scale) (b,y) := by
  let D : Set (Base k q × Base k q) := Prod.fst ⁻¹' regular k q
  have a : ContDiffOn ℝ ∞ (fun z : Base k q × Base k q => z.1.1) D := by fun_prop
  have c : ContDiffOn ℝ ∞ (fun z : Base k q × Base k q => z.1.2) D := by fun_prop
  refine ⟨_,regularOpen.preimage continuous_fst,h,?_⟩
  exact ((a.norm ℝ (fun _ hz => hz.1)).smul contDiffOn_snd.fst).prodMk
    ((c.norm ℝ (fun _ hz => hz.2)).smul contDiffOn_snd.snd)

def project (x : Ambient k q) : Ambient k q := (unit x.1,x.2)
def inflate (F : Ambient k q → Ambient k q) (x : Ambient k q) : Ambient k q :=
  (scale x.1 (F (project x)).1,(F (project x)).2)

lemma inflateInverse {F G : Ambient k q → Ambient k q} {x : Ambient k q}
    (hx : x.1 ∈ regular k q) (hF : (F (project x)).1 ∈ units k q)
    (h : G (F (project x)) = project x) : inflate G (inflate F x) = x := by
  have eq : project (inflate F x) = F (project x) := Prod.ext (recover hx hF) rfl
  rw [inflate,eq,h]
  obtain ⟨e,f⟩ := scaleNorms x.1 hF
  refine Prod.ext ?_ rfl
  change scale (scale x.1 (F (project x)).1) (unit x.1) = x.1
  unfold scale
  simpa only [scale] using (show scale (scale x.1 (F (project x)).1) (unit x.1) = x.1 by
    exact (show scale (scale x.1 (F (project x)).1) (unit x.1) = scale x.1 (unit x.1)
      from Prod.ext (congrArg (fun a : ℝ => a • (unit x.1).1) e)
        (congrArg (fun a : ℝ => a • (unit x.1).2) f)).trans (scaleUnit hx))

lemma projectAt {b : Base k q} (h : b ∈ units k q) :
    Nice project (origin b) ∧ project (origin b) = origin b := by
  exact ⟨(Nice.comp (x := origin b) (f := @Prod.fst (Base k q) Plane) (niceUnit (unitRegular h)) (Nice.of_global contDiff_fst)).pair
    (Nice.of_global contDiff_snd),Prod.ext (unitOn h) rfl⟩

lemma inflateNice {b : Base k q} (h : b ∈ units k q)
    {F : Ambient k q → Ambient k q} (c : ContDiff ℝ ∞ F) : Nice (inflate F) (origin b) := by
  have e := (Nice.of_global c).comp (projectAt h).1
  have l := (Nice.of_global contDiff_fst).comp e
  have r := (Nice.of_global contDiff_snd).comp e
  exact (Nice.comp (f := fun x : Ambient k q => (x.1,(F (project x)).1)) (niceScale (unitRegular h) _)
    ((Nice.of_global contDiff_fst).pair l)).pair r


/-- Information needed from the two products on the original pieces.
Only germs on the actual half and quadrant are prescribed. -/
structure Data (k q : ℕ) where
  F : Bool → Ambient k q → Ambient k q
  G : Bool → Ambient k q → Ambient k q
  cf : ∀ i, ContDiff ℝ ∞ (F i)
  cg : ∀ i, ContDiff ℝ ∞ (G i)
  fix : ∀ i b, b ∈ units k q → F i (origin b) = origin b
  side : ∀ i b, b ∈ units k q → ∀ᶠ x in 𝓝 (origin b), x ∈ region (units k q) i →
    F i x ∈ region (units k q) i ∧ G i (F i x) = x ∧
      (x.2.1 = 0 → (F i x).2.1 = 0) ∧
      (i = true → x.2.2 = 0 → (F i x).2.2 = 0)
  common : ∀ b, b ∈ units k q → ∀ᶠ x in 𝓝 (origin b), x ∈ trace (units k q) →
    F false x = F true x

namespace Data
variable (d : Data k q) {b : Base k q}

def adjust (i : Bool) (x : Ambient k q) : Ambient k q :=
  let f := inflate (d.F i)
  ((f x).1,(f x).2.1 - (f (x.1,0,x.2.2)).2.1,
    (f x).2.2 - (f (x.1,if i then x.2.1 else 0,0)).2.2)

lemma onUnits (i : Bool) {x : Ambient k q} (h : x.1 ∈ units k q) :
    inflate (d.F i) x = d.F i x := by
  have e : project x = x := Prod.ext (unitOn h) rfl
  rw [inflate,e,scaleOn h]

lemma adjustFix (i : Bool) (h : b ∈ regular k q) : d.adjust i (origin b) = origin b := by
  have e : inflate (d.F i) (origin b) = origin b := by
    unfold inflate
    rw [show project (origin b) = origin (unit b) from rfl,d.fix i _ (unitMem h)]
    exact Prod.ext (scaleUnit h) rfl
  cases i <;> simp [adjust,origin] at e ⊢ <;> simp [e]

lemma adjustEq (i : Bool) (h : b ∈ units k q) :
    ∀ᶠ x in 𝓝 (origin b), x.2 ∈ cone i → d.adjust i x = inflate (d.F i) x := by
  let a := fun x : Ambient k q => (x.1,(0:ℝ),x.2.2)
  let c := fun x : Ambient k q => (x.1,if i then x.2.1 else 0,(0:ℝ))
  have ca : Tendsto a (𝓝 (origin b)) (𝓝 (origin b)) :=
    (show Continuous a by unfold a; fun_prop).continuousAt
  have cc : Tendsto c (𝓝 (origin b)) (𝓝 (origin b)) := by
    cases i <;> exact (show Continuous c by unfold c; dsimp; fun_prop).continuousAt
  have cp : Tendsto project (𝓝 (origin b)) (𝓝 (origin b)) := by
    simpa only [(projectAt h).2] using (projectAt h).1.diff.continuousAt.tendsto
  filter_upwards [(cp.comp ca).eventually (d.side i b h),(cp.comp cc).eventually (d.side i b h),
    continuous_fst.continuousAt.eventually (regularOpen.eventually_mem (unitRegular h))]
    with x ha hc hr
  intro hx
  have r := unitMem hr
  have eu : (inflate (d.F i) (a x)).2.1 = 0 := by
    apply (ha ⟨r,?_⟩).2.2.1 rfl
    change (0,x.2.2) ∈ cone i
    cases i
    · simp [cone]
    · exact ⟨show (0:ℝ) ≤ 0 from le_rfl,hx.2⟩
  have ev : (inflate (d.F i) (c x)).2.2 = 0 := by
    cases i
    · change (d.F false (origin (unit x.1))).2.2 = 0
      rw [d.fix _ _ r]
    · exact (hc ⟨r,hx.1,show (0:ℝ) ≤ 0 from le_rfl⟩).2.2.2 rfl rfl
  unfold a at eu
  unfold c at ev
  simp [adjust,eu,ev]

lemma adjustNice (i : Bool) (h : b ∈ units k q) : Nice (d.adjust i) (origin b) := by
  let a := fun x : Ambient k q => (x.1,(0:ℝ),x.2.2)
  let c := fun x : Ambient k q => (x.1,if i then x.2.1 else 0,(0:ℝ))
  let f := inflate (d.F i)
  have hf : Nice f (origin b) := inflateNice h (d.cf i)
  have ha : Nice (f ∘ a) (origin b) := Nice.comp (f := a) hf
    (Nice.of_global (by unfold a; fun_prop))
  have hc : Nice (f ∘ c) (origin b) := by
    cases i <;> exact Nice.comp (f := c) hf (Nice.of_global (by unfold c; dsimp; fun_prop))
  obtain ⟨U,o,u,cf⟩ := hf
  obtain ⟨V,p,v,ca⟩ := ha
  obtain ⟨W,l,w,cb⟩ := hc
  refine ⟨_,o.inter (p.inter l),⟨u,v,w⟩,?_⟩
  exact (cf.fst.mono inter_subset_left).prodMk
    (((cf.snd.fst.mono inter_subset_left).sub
      (ca.snd.fst.mono (inter_subset_right.trans inter_subset_left))).prodMk
    ((cf.snd.snd.mono inter_subset_left).sub
      (cb.snd.snd.mono (inter_subset_right.trans inter_subset_right))))


set_option maxHeartbeats 600000 in
lemma adjustPositive (i : Bool) (h : b ∈ units k q) : Positive (d.adjust i) b := by
  have hp := d.adjustEq i h
  have hm := d.side i b h
  have c := (d.adjustNice i h).diff
  have r := unitRegular h
  refine diagPositive (i := i) c ((regularOpen.eventually_mem r).mono fun _ hy =>
    d.adjustFix i hy) ?_ ?_ ?_
  · refine inverseDerivative (i := i) (G := inflate (d.G i)) c ?_ ?_
    · rw [d.adjustFix i r]
      exact (inflateNice h (d.cg i)).diff
    have cp : Tendsto project (𝓝 (origin b)) (𝓝 (origin b)) := by
      simpa only [(projectAt h).2] using (projectAt h).1.diff.continuousAt.tendsto
    have hr : ∀ᶠ x in 𝓝 (origin b), x.1 ∈ regular k q :=
      continuousAt_fst.eventually (regularOpen.eventually_mem r)
    filter_upwards [hp,cp.eventually hm,hr] with x he hi hx
    intro hcone
    rw [he hcone]
    have t := hi ⟨unitMem hx,hcone⟩
    exact inflateInverse hx t.1.1 t.2.1
  · have cv : Tendsto (fun v : ℝ => (b,(0:ℝ),v)) (𝓝 0) (𝓝 (origin b)) :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    have hc : Tendsto (fun v : ℝ => (b,(0:ℝ),v)) (𝓝 0) (𝓝 (origin b)) := cv
    filter_upwards [cv.eventually hp,cv.eventually (d.side true b h),hc.eventually (d.common b h)]
      with v he hv eq
    intro hn
    have hh : (0,v) ∈ cone i := by cases i <;> simp [cone,hn]
    have hf := hv ⟨h,by simp [cone,hn]⟩
    rw [he hh,d.onUnits i (x := (b,0,v)) h]
    have e : d.F i (b,0,v) = d.F true (b,0,v) := by
      cases i
      · exact eq ⟨h,rfl,hn⟩
      rfl
    rw [e]
    exact ⟨hf.2.2.1 rfl,hf.1.2.2⟩
  · have cu : Tendsto (fun u : ℝ => (b,u,(0:ℝ))) (𝓝 0) (𝓝 (origin b)) :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [cu.eventually hp,cu.eventually hm] with u he hu
    intro hn
    rw [he hn,d.onUnits i (x := (b,u,0)) h]
    exact (hu ⟨h,hn⟩).1.2

def blend (t : ℝ) (i : Bool) (x : Ambient k q) : Base k q :=
  (1-t) • x.1 + t • (d.adjust i x).1

def path (t : ℝ) (i : Bool) (x : Ambient k q) : Ambient k q :=
  (scale x.1 (unit (d.blend t i x)),(1-t) • x.2 + t • (d.adjust i x).2)

lemma blendFix (t : ℝ) (i : Bool) (h : b ∈ regular k q) :
    d.blend t i (origin b) = b := by
  rw [blend,d.adjustFix i h,← add_smul,sub_add_cancel,one_smul]

lemma pathFix (t : ℝ) (i : Bool) (h : b ∈ regular k q) :
    d.path t i (origin b) = origin b := by
  rw [path,d.blendFix t i h,d.adjustFix i h,← add_smul,sub_add_cancel,one_smul]
  exact Prod.ext (scaleUnit h) rfl

lemma blendNice (a : ℝ) (i : Bool) (h : b ∈ units k q) :
    Nice (fun z : ℝ × Ambient k q => d.blend z.1 i z.2) (a,origin b) ∧
    Nice (fun z : ℝ × Ambient k q => (d.path z.1 i z.2).2) (a,origin b) := by
  have ad : Nice (fun z : ℝ × Ambient k q => d.adjust i z.2) (a,origin b) :=
    Nice.comp (f := Prod.snd) (x := (a,origin b)) (d.adjustNice i h) (Nice.of_global contDiff_snd)
  obtain ⟨U,o,u,c⟩ := ad
  constructor
  · exact ⟨U,o,u,((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_snd.fst).add
      (contDiffOn_fst.smul c.fst)⟩
  · exact ⟨U,o,u,((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_snd.snd).add
      (contDiffOn_fst.smul c.snd)⟩

lemma pathNice (a : ℝ) (i : Bool) (h : b ∈ units k q) :
    Nice (fun z : ℝ × Ambient k q => d.path z.1 i z.2) (a,origin b) := by
  obtain ⟨n,m⟩ := d.blendNice a i h
  have h' := unitRegular h
  have hu := niceUnit (show d.blend a i (origin b) ∈ regular k q by
    rw [d.blendFix a i h']; exact h')
  have f := ((Nice.of_global contDiff_snd.fst).pair (Nice.comp (x := (a,origin b)) (f := fun z : ℝ × Ambient k q => d.blend z.1 i z.2) hu n))
  exact (Nice.comp (f := fun z : ℝ × Ambient k q => (z.2.1,unit (d.blend z.1 i z.2)))
    (x := (a,origin b)) (niceScale h' _) f).pair m


lemma pathPos (a : unitInterval) (i : Bool) (h : b ∈ units k q) :
    Positive (d.path a i) b := by
  have n : Nice (d.path a i) (origin b) :=
    (d.pathNice a i h).comp (Nice.of_global (contDiff_const.prodMk contDiff_id))
  exact mixedPositive a.property (d.adjustNice i h).diff n.diff (fun _ => rfl)
    (d.adjustPositive i h)

lemma pathFaces (a : unitInterval) (i : Bool) (h : b ∈ units k q) :
    ∀ᶠ z : ℝ × Ambient k q in 𝓝 (a.val,origin b), Faces i (d.path z.1 i) z.2 := by
  apply signs (i := i) (H := fun t => d.path t i) (d.pathNice a i h) (d.pathPos a i h)
  apply Eventually.of_forall
  rintro ⟨t,x,u,v⟩
  cases i <;> simp [path,adjust]
  intro e; simp [e]

lemma pathUnits (a : ℝ) (i : Bool) (h : b ∈ units k q) :
    ∀ᶠ z : ℝ × Ambient k q in 𝓝 (a,origin b),
      (d.path z.1 i z.2).1 ∈ units k q ↔ z.2.1 ∈ units k q := by
  have n := (d.blendNice a i h).1.diff.continuousAt
  have r : d.blend a i (origin b) ∈ regular k q := by
    rw [d.blendFix a i (unitRegular h)]
    exact unitRegular h
  filter_upwards [n.eventually (regularOpen.eventually_mem r)] with z hz
  obtain ⟨e,f⟩ := scaleNorms z.2.1 (unitMem hz)
  unfold path units
  simp only [mem_ofPred_eq,e,f]

lemma pathCompatible (a : unitInterval) (h : b ∈ units k q) :
    ∀ᶠ z : ℝ × Ambient k q in 𝓝 (a.val,origin b),
      Extension.Compatible (fun i => {region (units k q) i}) (trace (units k q))
        (d.path z.1) z.2 := by
  filter_upwards [eventually_all.mpr fun i => d.pathUnits a i h,
    eventually_all.mpr fun i => d.pathFaces a i h,
    continuousAt_snd.eventually (d.common b h),
    continuousAt_snd.eventually (d.adjustEq false h),
    continuousAt_snd.eventually (d.adjustEq true h)] with z hu hf he hl hr
  apply compatible hu hf
  intro hz
  have eq : d.adjust false z.2 = d.adjust true z.2 := by
    rw [hl ⟨show 0 ≤ z.2.2.1 by rw [hz.2.1],trivial⟩,hr
      ⟨show z.2.2.1 ≤ 0 by rw [hz.2.1],hz.2.2⟩,d.onUnits false (x := z.2) hz.1,d.onUnits true (x := z.2) hz.1]
    exact he hz
  simp only [path,blend,eq]

lemma pathEnd (i : Bool) (h : b ∈ units k q) :
    ∀ᶠ x in 𝓝 (origin b), x ∈ region (units k q) i →
      d.path 0 i x = x ∧ d.path 1 i x = d.F i x := by
  filter_upwards [d.adjustEq i h,d.side i b h] with x e m
  intro hx
  have hu := hx.1
  have hv := (m hx).1.1
  rw [path,path,blend,blend,e hx.2,d.onUnits i (x := x) hu]
  simp [scaleOn hu,unitOn hu,unitOn hv]

def seam (k q : ℕ) := origin '' units k q

lemma compactSeam : IsCompact (seam k q) := by
  have e : units k q = Metric.sphere (0 : V k) 1 ×ˢ Metric.sphere (0 : V q) 1 := by
    ext; simp [units]
  have c : IsCompact (units k q) := e.symm ▸ (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  exact c.image (continuous_id.prodMk continuous_const)

theorem extend (d : Data k q) {U : Set (Ambient k q)} (o : IsOpen U) (sub : seam k q ⊆ U) :
    ∃ p : Extension.Pair (Ambient k q) (fun i => {region (units k q) i}) (trace (units k q)) U,
      ∀ i b, b ∈ units k q → ∀ᶠ x in 𝓝 (origin b), x ∈ region (units k q) i →
        p.f i x = d.F i x := by
  have e : Extension.Related (fun i => {region (units k q) i}) (trace (units k q))
      U (seam k q) (d.path 0) (d.path 1) := by
    refine Extension.extendPair (H := d.path) compactSeam o sub ?_ ?_ ?_
    · rintro t i _ ⟨b,h,rfl⟩
      exact d.pathFix t i (unitRegular h)
    · rintro t i _ ⟨b,h,rfl⟩
      have n : Nice (d.path t i) (origin b) :=
        (d.pathNice t i h).comp (Nice.of_global (contDiff_const.prodMk contDiff_id))
      exact ⟨d.pathNice t i h,positiveInjective n.diff
        ((regularOpen.eventually_mem (unitRegular h)).mono fun _ hy => d.pathFix t i hy)
        (d.pathPos t i h)⟩
    · rintro t _ ⟨b,h,rfl⟩
      exact d.pathCompatible t h
  obtain ⟨p,hp⟩ := e
  refine ⟨p,fun i b h => ?_⟩
  filter_upwards [hp i _ ⟨b,h,rfl⟩,d.pathEnd i h] with x he hx
  intro hr
  exact (congrArg (p.f i) (hx hr).1.symm).trans (he.trans (hx hr).2)

end Data
end Rim
end JointTopology.Reorder.Mixed.Corner


namespace JointTopology.Reorder.Mixed.Corner
open HandleData Set Filter Topology
open scoped ContDiff
variable {k q : ℕ} {D D' : Set Plane}

def coords (p : Rim k q × D) : Ambient k q :=
  ((p.1.1.val,p.1.2.val),p.2.val)

lemma coordsEmb : IsEmbedding (@coords k q D) :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal

def liftUnit {b : Base k q} (h : b ∈ units k q) : Rim k q :=
  (⟨b.1,h.1⟩,⟨b.2,h.2⟩)

lemma coordsAmbient {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    {p : s → Rim k q × D} {x : s} :
    ambient coords s p x ↔ seamPlots k q D s p x := by
  constructor
  · rintro ⟨U,o,h,F,c,e⟩
    exact ⟨U,o,h,fun z => ((F z).1.1,(F z).1.2,(F z).2),c.fst.fst.prodMk
      (c.fst.snd.prodMk c.snd),e.mono fun y hy =>
        congrArg (fun t : Ambient k q => (t.1.1,t.1.2,t.2)) hy⟩
  · rintro ⟨U,o,h,F,c,e⟩
    exact ⟨U,o,h,fun z => (((F z).1,(F z).2.1),(F z).2.2),
      (c.fst.prodMk c.snd.fst).prodMk c.snd.snd,e.mono fun y hy =>
        congrArg (fun t : V k × V q × Plane => ((t.1,t.2.1),t.2.2)) hy⟩

structure Shape (i : Bool) (D : Set Plane) : Prop where
  sub : D ⊆ cone i
  near : ∀ᶠ p in 𝓝 (0 : Plane), p ∈ cone i → p ∈ D

lemma Shape.zero {i : Bool} (s : Shape i D) : (0 : Plane) ∈ D :=
  s.near.self_of_nhds (by cases i <;> simp [cone])

lemma squareNear {r : ℝ} (hr : 0 < r) : ∀ᶠ p in 𝓝 (0 : Plane), p ∈ square r := by
  have o : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact o.eventually_mem (by simp [square,hr])

lemma leftShape {r : ℝ} (hr : 0 < r) : Shape false (leftHalf r) :=
  ⟨fun _ h => ⟨h.2,trivial⟩,(squareNear hr).mono fun _ h t => ⟨h,t.1⟩⟩

lemma rightShape {r : ℝ} (hr : 0 < r) : Shape true (quadrant r) :=
  ⟨fun _ h => h.2,(squareNear hr).mono fun _ h t => ⟨h,t⟩⟩

lemma coordsMem {i : Bool} (s : Shape i D) (p : Rim k q × D) :
    coords p ∈ region (units k q) i :=
  ⟨⟨p.1.1.property,p.1.2.property⟩,s.sub p.2.property⟩

lemma Shape.around {i : Bool} (s : Shape i D) {b : Base k q} (_hb : b ∈ units k q) :
    ∀ᶠ x in 𝓝 (origin b), x ∈ region (units k q) i → x ∈ range (@coords k q D) := by
  filter_upwards [continuousAt_snd.eventually s.near] with x hx
  exact fun h => ⟨(liftUnit h.1,⟨x.2,hx h.2⟩),rfl⟩


lemma closedRegion (i : Bool) : IsClosed (region (units k q) i) := by
  have c : IsClosed (units k q) := (isClosed_eq continuous_fst.norm continuous_const).inter
    (isClosed_eq continuous_snd.norm continuous_const)
  apply c.prod
  cases i
  · exact isClosed_Ici.prod isClosed_univ
  exact isClosed_Iic.prod isClosed_Ici

variable {X : Type*} [TopologicalSpace X] {J : Plots X}
  {i : Bool} {j : Rim k q × D → X} {l : Rim k q × D' → X}

/-- Ambient representative of the change from chart j to chart l. -/
def Represents (i : Bool) (j : Rim k q × D → X) (l : Rim k q × D' → X)
    (F : Ambient k q → Ambient k q) :=
  ∀ b ∈ units k q, ∀ᶠ x in 𝓝 (origin b), x ∈ region (units k q) i →
    ∃ p q, coords p = x ∧ coords q = F x ∧ j p = l q

lemma represent (s : Shape i D) (t : Shape i D')
    (hj : openProduct (seamPlots k q D) J j) (hl : openProduct (seamPlots k q D') J l)
    (center : ∀ z, j (z,⟨0,s.zero⟩) = l (z,⟨0,t.zero⟩)) :
    ∃ F, ContDiff ℝ ∞ F ∧ Represents i j l F := by
  obtain ⟨V,o,ev⟩ := (coordsEmb (k := k) (q := q) (D := D)).toIsInducing.isOpen_iff.mp
    (hl.1.isOpen_range.preimage hj.1.continuous)
  let good := {x : Ambient k q | x ∈ region (units k q) i → x ∈ range (@coords k q D)}
  have sub : Data.seam k q ⊆ V ∩ interior good := by
    rintro _ ⟨b,hb,rfl⟩
    refine ⟨?_,mem_interior_iff_mem_nhds.mpr (s.around hb)⟩
    change (liftUnit hb,⟨0,s.zero⟩) ∈ coords ⁻¹' V
    rw [ev]
    exact ⟨_,(center _).symm⟩
  obtain ⟨L,cL,hL,lv⟩ := exists_compact_between Data.compactSeam
    (o.inter isOpen_interior) sub
  let C := L ∩ region (units k q) i
  let : CompactSpace C := isCompact_iff_compactSpace.mp (cL.inter_right (closedRegion i))
  have data (x : C) : ∃ p q, coords p = x.val ∧ j p = l q := by
    have h : x.val ∈ good := (show interior good ⊆ good from interior_subset) (lv x.property.1).2
    obtain ⟨p,hp⟩ := h x.property.2
    have m : p ∈ coords ⁻¹' V := by
      rw [mem_preimage,hp]
      exact (lv x.property.1).1
    rw [ev] at m
    obtain ⟨q,hq⟩ := m
    exact ⟨p,q,hp,hq.symm⟩
  choose P Q hP hQ using data
  have plots : ∀ n (S : Set (SmoothManifolds.ModelData.Euclidean n)) (p : S → C) x,
      ambient Subtype.val S p x → ambient (coords ∘ Q) S p x := by
    intro n S p x h
    have a : ambient coords S (P ∘ p) x := by
      obtain ⟨Z,oz,hz,F,c,e⟩ := h
      exact ⟨Z,oz,hz,F,c,e.trans (Eventually.of_forall fun y => (hP (p y)).symm)⟩
    have g := (hj.2 _ n S (P ∘ p) x rfl).mp (coordsAmbient.mp a)
    rw [show j ∘ P ∘ p = l ∘ Q ∘ p from funext fun y => hQ (p y)] at g
    exact coordsAmbient.mpr ((hl.2 _ n S (Q ∘ p) x rfl).mpr g)
  obtain ⟨F,c,e⟩ := Surgery.Radial.extendPlot Subtype.val continuous_subtype_val
    Subtype.val_injective (coords ∘ Q) plots
  refine ⟨F,c,fun b h => ?_⟩
  filter_upwards [isOpen_interior.eventually_mem (hL ⟨b,h,rfl⟩)] with x hx
  intro hx'
  let w : C := ⟨x,interior_subset hx,hx'⟩
  exact ⟨P w,Q w,hP w,(e w).symm,hQ w⟩

lemma Represents.fix {F : Ambient k q → Ambient k q} (e : Represents i j l F)
    (s : Shape i D) (t : Shape i D') (hl : IsOpenEmbedding l)
    (center : ∀ z, j (z,⟨0,s.zero⟩) = l (z,⟨0,t.zero⟩)) (b) (h : b ∈ units k q) :
    F (origin b) = origin b := by
  let p : Rim k q × D := (liftUnit h,⟨0,s.zero⟩)
  obtain ⟨a,c,ha,hc,eq⟩ := (e b h).self_of_nhds (coordsMem s p)
  have ea : a = p := coordsEmb.injective ha
  subst a
  have ec : c = (liftUnit h,⟨0,t.zero⟩) := hl.injective (eq.symm.trans (center _))
  exact hc.symm.trans (congrArg coords ec)

lemma Represents.inverse {F G : Ambient k q → Ambient k q}
    (e : Represents i j l F) (e' : Represents i l j G) (t : Shape i D')
    (hj : IsOpenEmbedding j) (fix : ∀ b ∈ units k q, F (origin b) = origin b)
    (c : Continuous F) (b) (h : b ∈ units k q) :
    ∀ᶠ x in 𝓝 (origin b), x ∈ region (units k q) i →
      F x ∈ region (units k q) i ∧ G (F x) = x := by
  have cf : Tendsto F (𝓝 (origin b)) (𝓝 (origin b)) := by
    simpa only [fix b h] using c.continuousAt (x := origin b) |>.tendsto
  filter_upwards [e b h,cf.eventually (e' b h)] with x hx hx'
  intro hx0
  obtain ⟨p,r,hp,hr,eq⟩ := hx hx0
  have m : F x ∈ region (units k q) i := hr ▸ coordsMem t r
  obtain ⟨r',p',hr',hp',eq'⟩ := hx' m
  have er : r' = r := coordsEmb.injective (hr'.trans hr.symm)
  subst r'
  have ep : p = p' := hj.injective (eq.trans eq')
  exact ⟨m,hp'.symm.trans ((congrArg coords ep.symm).trans hp)⟩


section Actual
universe u
variable {n : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {P' : Pushout W Z a} (R : Rounding P) (S : Rounding P')

lemma overlap (p : Rim k q × leftHalf R.radius) (q' : Rim k q × quadrant R.radius) :
    P.old (R.left p) = P.block (R.right q') ↔ coords p = coords q' := by
  let u : Rim k q × angle R.radius :=
    (p.1,⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩)
  let v : Rim k q × angle R.radius :=
    (q'.1,⟨q'.2.val,q'.2.property.1,Or.inr q'.2.property.2.2⟩)
  rw [R.oldChart,R.blockChart]
  let j := R.chart ∘ (Homeomorph.refl (Rim k q) |>.prodCongr R.change)
  have hj : IsOpenEmbedding j := R.product.1.comp (Homeomorph.isOpenEmbedding _)
  change j u = j v ↔ coords u = coords v
  rw [hj.injective.eq_iff,coordsEmb.injective.eq_iff]

lemma leftCenter (z : Rim k q) (h : (0:Plane) ∈ leftHalf R.radius) :
    R.left (z,⟨0,h⟩) = a (rim z) := by
  let q' : Rim k q × quadrant R.radius :=
    (z,⟨0,(rightShape (R.pos.trans R.small)).zero⟩)
  have m := (overlap R (z,⟨0,h⟩) q').mpr rfl
  rw [R.center q' rfl] at m
  exact P.oldEmb.injective (m.trans ((P.meet _ _).mpr ⟨rim z,rfl,rfl⟩).symm)

lemma commonChange {F G : Ambient k q → Ambient k q}
    (hf : Represents false S.left R.left F) (hg : Represents true S.right R.right G)
    (b) (h : b ∈ units k q) :
    ∀ᶠ x in 𝓝 (origin b), x ∈ trace (units k q) → F x = G x := by
  filter_upwards [hf b h,hg b h] with x hx hy
  intro m
  obtain ⟨p,r,hp,hr,el⟩ := hx ⟨m.1, m.2.1.ge,trivial⟩
  obtain ⟨q',s,hq,hs,er⟩ := hy ⟨m.1,m.2.1.le,m.2.2⟩
  obtain ⟨z,hz,hw⟩ := (P'.meet _ _).mp ((overlap S p q').mpr (hp.trans hq.symm))
  exact hr.symm.trans (((overlap R r s).mp
    ((P.meet _ _).mpr ⟨z,hz.trans el,hw.trans er⟩)).trans hs)

theorem changes :
    ∃ d : Data k q, Represents false S.left R.left (d.F false) ∧
      Represents true S.right R.right (d.F true) := by
  let l := leftShape (R.pos.trans R.small)
  let r := rightShape (R.pos.trans R.small)
  let l' := leftShape (S.pos.trans S.small)
  let r' := rightShape (S.pos.trans S.small)
  have lc (z) : S.left (z,⟨0,l'.zero⟩) = R.left (z,⟨0,l.zero⟩) :=
    (leftCenter S _ _).trans (leftCenter R _ _).symm
  have rc (z) : S.right (z,⟨0,r'.zero⟩) = R.right (z,⟨0,r.zero⟩) :=
    (S.center _ rfl).trans (R.center (z,⟨0,r.zero⟩) rfl).symm
  obtain ⟨f,cf,hf⟩ := represent l' l S.leftProduct R.leftProduct lc
  obtain ⟨g,cg,hg⟩ := represent r' r S.rightProduct R.rightProduct rc
  obtain ⟨f',cf',hf'⟩ := represent l l' R.leftProduct S.leftProduct fun z => (lc z).symm
  obtain ⟨g',cg',hg'⟩ := represent r r' R.rightProduct S.rightProduct fun z => (rc z).symm
  have fl := hf.fix l' l R.leftProduct.1 lc
  have fr := hg.fix r' r R.rightProduct.1 rc
  refine ⟨⟨(fun i => if i then g else f),(fun i => if i then g' else f'),
    (by rintro (_|_); exact cf; exact cg),(by rintro (_|_); exact cf'; exact cg'),
    (by rintro (_|_); exact fl; exact fr),?_,commonChange R S hf hg⟩,hf,hg⟩
  rintro (_|_) b hb
  · filter_upwards [hf.inverse hf' l S.leftProduct.1 fl cf.continuous b hb,
      hf b hb] with x h e
    intro hx
    obtain ⟨p,y,hp,hy,eq⟩ := e hx
    refine ⟨(h hx).1,(h hx).2,?_,by simp⟩
    change x.2.1 = 0 → (f x).2.1 = 0
    rw [← hy,← hp]
    exact fun hu => (R.leftFace y).mp (eq ▸ (S.leftFace p).mpr hu)
  · filter_upwards [hg.inverse hg' r S.rightProduct.1 fr cg.continuous b hb,
      hg b hb] with x h e
    intro hx
    obtain ⟨p,y,hp,hy,eq⟩ := e hx
    refine ⟨(h hx).1,(h hx).2,?_,?_⟩
    · change x.2.1 = 0 → (g x).2.1 = 0
      rw [← hy,← hp]
      exact fun hu => (R.rightWall y).mp (eq ▸ (S.rightWall p).mpr hu)
    · change true = true → x.2.2 = 0 → (g x).2.2 = 0
      rw [← hy,← hp]
      exact fun _ hv => (R.rightFree y).mp (eq ▸ (S.rightFree p).mpr hv)

theorem extendChanges {U : Set (Ambient k q)} (o : IsOpen U) (sub : Data.seam k q ⊆ U) :
    ∃ p : Extension.Pair (Ambient k q) (fun i => {region (units k q) i}) (trace (units k q)) U,
      Represents false S.left R.left (p.f false) ∧
      Represents true S.right R.right (p.f true) := by
  obtain ⟨d,hf,hg⟩ := changes R S
  obtain ⟨p,hp⟩ := d.extend o sub
  refine ⟨p,fun b h => ?_,fun b h => ?_⟩
  · filter_upwards [hf b h,hp false b h] with x hx e
    intro m
    rw [e m]
    exact hx m
  · filter_upwards [hg b h,hp true b h] with x hx e
    intro m
    rw [e m]
    exact hx m

end Actual
end JointTopology.Reorder.Mixed.Corner


namespace JointTopology.Reorder.Mixed.Corner
open HandleData Set Filter Topology
open scoped ContDiff
variable {k q : ℕ} {i : Bool} {r : ℝ} {D : Set Plane}

def window (k q : ℕ) (r : ℝ) : Set (Ambient k q) := Prod.snd ⁻¹' square r

lemma windowOpen : IsOpen (window k q r) :=
  ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)).preimage continuous_snd

lemma seamWindow (h : 0 < r) : Data.seam k q ⊆ window k q r := by
  rintro _ ⟨b,_,rfl⟩
  exact (squareNear h).self_of_nhds

lemma coordRange (d : D = square r ∩ cone i) :
    range (@coords k q D) = region (units k q) i ∩ window k q r := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    have h : p.2.val ∈ square r ∩ cone i := (Set.ext_iff.mp d _).mp p.2.property
    exact ⟨⟨⟨p.1.1.property,p.1.2.property⟩,h.2⟩,h.1⟩
  · rintro ⟨⟨h,m⟩,u⟩
    exact ⟨(liftUnit h,⟨x.2,(Set.ext_iff.mp d _).mpr ⟨u,m⟩⟩),rfl⟩

lemma leftDomain : leftHalf r = square r ∩ cone false := by
  ext x
  simp [leftHalf,cone]
lemma rightDomain : quadrant r = square r ∩ cone true := by
  ext x
  simp [quadrant,cone]
  tauto

lemma restrictMap {U : Set (Ambient k q)} (sub : U ⊆ window k q r)
    (p : Extension.Pair (Ambient k q) (fun i => {region (units k q) i}) (trace (units k q)) U)
    (d : D = square r ∩ cone i) :
    ∃ e : (Rim k q × D) ≃ₜ (Rim k q × D),
      (∀ x, coords (e x) = p.f i (coords x)) ∧
      (∀ x, matchesAt (seamPlots k q D) (seamPlots k q D) e x) := by
  let C := @coords k q D
  have hC : IsEmbedding C := coordsEmb
  have inside (x) : p.f i x ∈ window k q r ↔ x ∈ window k q r := by
    by_cases h : x ∈ window k q r
    · refine iff_of_true ?_ h
      by_contra hn
      have e := (p.f i).injective (p.out i (p.f i x) (fun z => hn (sub z)))
      exact hn (e.symm ▸ h)
    rw [p.out i x (fun z => h (sub z))]
  have iff (x) : p.f i x ∈ range C ↔ x ∈ range C := by
    unfold C
    rw [coordRange d]
    exact (p.keep i _ (mem_singleton _) x).and (inside x)
  choose f hf using fun x => (iff (C x)).mpr (mem_range_self _)
  choose g hg using fun x => (iff ((p.f i).symm (C x))).mp
    (by rw [Equiv.apply_symm_apply]; exact mem_range_self _)
  have a : C ∘ f = p.f i ∘ C := funext hf
  have b : C ∘ g = (p.f i).symm ∘ C := funext hg
  have cf := hC.toIsInducing.continuous_iff (f := f) |>.mpr
    (by rw [a]; exact (p.smooth i).continuous.comp hC.continuous)
  have cg := hC.toIsInducing.continuous_iff (f := g) |>.mpr
    (by rw [b]; exact (p.back i).continuous.comp hC.continuous)
  have l : Function.LeftInverse g f := by
    intro x
    apply hC.injective
    rw [hg,hf,Equiv.symm_apply_apply]
  have m : Function.RightInverse g f := by
    intro x
    apply hC.injective
    rw [hf,hg,Equiv.apply_symm_apply]
  let e : (Rim k q × D) ≃ₜ (Rim k q × D) := ⟨⟨f,g,l,m⟩,cf,cg⟩
  refine ⟨e,hf,?_⟩
  intro x n S v z _
  change seamPlots k q D S v z ↔ seamPlots k q D S (e ∘ v) z
  rw [← coordsAmbient,← coordsAmbient]
  constructor
  · intro h
    obtain ⟨V,o,hz,F,c,eq⟩ := h
    refine ⟨V,o,hz,p.f i ∘ F,(p.smooth i).comp_contDiffOn c,?_⟩
    filter_upwards [eq] with y hy
    exact (congrArg (p.f i) hy).trans (hf _).symm
  · rintro ⟨V,o,hz,F,c,eq⟩
    refine ⟨V,o,hz,(p.f i).symm ∘ F,(p.back i).comp_contDiffOn c,?_⟩
    filter_upwards [eq] with y hy
    exact (congrArg (p.f i).symm (hy.trans (hf _))).trans (Equiv.symm_apply_apply _ _)

end JointTopology.Reorder.Mixed.Corner

namespace JointTopology.Reorder.Mixed.Corner
open HandleData SmoothManifolds Set Filter Topology
universe u

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- Replace an open parametrization by an injection into the same patch. -/
private lemma patchInjection {X : Type*} {T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [T2Space T] {i j : X → T} (hi : IsOpenEmbedding i)
    (cj : Continuous j) (ij : Function.Injective j) (sub : range j ⊆ range i)
    {K : Set X} (ck : IsCompact K) (fix : ∀ x ∉ K, j x = i x) :
    ∃ F : T → T, Continuous F ∧ Function.Injective F ∧ F ∘ i = j ∧
      EqOn F id (range i)ᶜ ∧ range F = (range i)ᶜ ∪ range j := by
  classical
  let F : T → T := fun y => if h : y ∈ range i then j h.choose else y
  have eq : F ∘ i = j := by
    ext x
    simp only [Function.comp_apply,F,dite_eq_left (mem_range_self x)]
    exact congrArg j (hi.injective (mem_range_self (f := i) x).choose_spec)
  have out : EqOn F id (range i)ᶜ := fun y hy => dite_eq_right hy
  have ev (a : X) : F (i a) = j a := congrFun eq a
  have inj : Function.Injective F := by
    intro x y h
    by_cases hx : x ∈ range i
    · obtain ⟨a,rfl⟩ := hx
      rw [ev a] at h
      by_cases hy : y ∈ range i
      · obtain ⟨b,rfl⟩ := hy
        rw [ev b] at h
        exact congrArg i (ij h)
      · rw [out hy,id_eq] at h
        exact (hy (sub ⟨a,h⟩)).elim
    · rw [out hx,id_eq] at h
      by_cases hy : y ∈ range i
      · obtain ⟨b,rfl⟩ := hy
        rw [ev b] at h
        exact (hx (sub ⟨b,h.symm⟩)).elim
      · exact h.trans (out hy)
  refine ⟨F,continuous_iff_continuousAt.mpr ?_,inj,eq,out,?_⟩
  · intro y
    by_cases hy : y ∈ range i
    · obtain ⟨a,rfl⟩ := hy
      have h : ContinuousAt (F ∘ i) a := eq.symm ▸ cj.continuousAt
      unfold ContinuousAt at *
      rw [Filter.tendsto_map'_iff.symm,hi.map_nhds_eq] at h
      exact h
    · apply continuousAt_id.congr
      filter_upwards [(ck.image hi.continuous).isClosed.isOpen_compl.eventually_mem
        (show y ∉ i '' K from fun h => hy (image_subset_range _ _ h))] with z hz
      by_cases h : z ∈ range i
      · obtain ⟨b,rfl⟩ := h
        exact ((congrFun eq b).trans (fix b (fun hb => hz ⟨b,hb,rfl⟩))).symm
      exact (out h).symm
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      by_cases h : z ∈ range i
      · obtain ⟨a,rfl⟩ := h
        exact Or.inr ⟨a,(congrFun eq a).symm⟩
      · exact Or.inl (show F z ∉ range i by rw [out h]; exact h)
    · rintro (h|⟨x,rfl⟩)
      · exact ⟨y,out h⟩
      exact ⟨i x,congrFun eq x⟩

variable {k q : ℕ} {D : Set Plane} {r : ℝ} {i : Bool}
  {K : Set (Ambient k q)}
abbrev Motion (k q : ℕ) (K : Set (Ambient k q)) :=
  Extension.Pair (Ambient k q) (fun i => {region (units k q) i}) (trace (units k q)) (interior K)

lemma globalSide {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {J : Plots T} {j : Rim k q × D → T}
    (hj : openProduct (seamPlots k q D) J j)
    (cont : ∀ {d : ℕ} {B : Set (ModelData.Euclidean d)} {f : B → T} {x : B},
      J B f x → ContinuousAt f x)
    (congr : ∀ {d : ℕ} {B : Set (ModelData.Euclidean d)} {f g : B → T} {x : B},
      J B f x → f =ᶠ[𝓝 x] g → J B g x)
    (c : IsCompact K) (sub : K ⊆ window k q r) (p : Motion k q K)
    (d : D = square r ∩ cone i) :
    ∃ F : T ≃ₜ T, (∀ x, matchesAt J J F x) ∧
      (∀ x, ∃ y, F (j x) = j y ∧ coords y = p.f i (coords x)) ∧
      ∀ t, F t ≠ t → ∃ x, j x = t ∧ coords x ∈ K := by
  obtain ⟨e,he,me⟩ := restrictMap (interior_subset.trans sub) p d
  have ck : IsCompact (@coords k q D ⁻¹' K) := by
    rw [coordsEmb.toIsInducing.isCompact_iff,image_preimage_eq_inter_range,coordRange d,
      ← inter_assoc,inter_eq_self_of_subset_left (inter_subset_left.trans sub)]
    exact c.inter_right (closedRegion i)
  have fix (x) (hx : coords x ∉ K) : (j ∘ e) x = j x :=
    congrArg j (coordsEmb.injective ((he x).trans (p.out i _ (fun h => hx (interior_subset h)))))
  obtain ⟨f,cf,hf,eq,out,ran⟩ := patchInjection hj.1
    (hj.1.continuous.comp e.continuous) (hj.1.injective.comp e.injective)
    (range_comp_subset_range _ _) ck fix
  have onto : Function.Surjective f := by
    rw [← range_eq_univ,ran,e.surjective.range_comp,compl_union_self]
  let F : T ≃ₜ T := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hf,onto⟩) cf
  have ev (x) : F (j x) = j (e x) := congrFun eq x
  have moved (t) (ht : F t ≠ t) : ∃ x, j x = t ∧ coords x ∈ K := by
    by_cases h : t ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,rfl,Classical.byContradiction fun hn => ht ((ev x).trans (fix x hn))⟩
    exact (ht (out h)).elim
  refine ⟨F,?_,fun x => ⟨_,ev x,he x⟩,moved⟩
  intro t n B g x hx
  have test (cg : ContinuousAt g x) : J B g x ↔ J B (F ∘ g) x := by
    by_cases h : t ∈ range j
    · obtain ⟨z,rfl⟩ := h
      let : Nonempty (Rim k q × D) := ⟨z⟩
      let l := Function.invFun j ∘ g
      have a : j ∘ l =ᶠ[𝓝 x] g := by
        filter_upwards [cg.eventually (hj.1.isOpen_range.eventually_mem ⟨z,hx.symm⟩)] with y hy
        exact Function.invFun_eq hy
      have b : j ∘ (e ∘ l) =ᶠ[𝓝 x] F ∘ g :=
        a.mono fun y hy => (ev (l y)).symm.trans (congrArg F hy)
      have m := (hj.2 _ n B l x rfl).symm.trans
        ((me _ n B l x rfl).trans (hj.2 _ n B (e ∘ l) x rfl))
      exact ⟨fun u => congr (m.mp (congr u a.symm)) b,
        fun u => congr (m.mpr (congr u b.symm)) a⟩
    have a : g =ᶠ[𝓝 x] F ∘ g := by
      have hn : g x ∉ j '' (coords ⁻¹' K) := by
        rw [hx]
        exact fun u => h (image_subset_range _ _ u)
      filter_upwards [cg.eventually ((ck.image hj.1.continuous).isClosed.isOpen_compl.eventually_mem hn)]
        with y hy
      apply Eq.symm
      by_contra ne
      obtain ⟨w,hw,kw⟩ := moved (g y) ne
      exact hy ⟨w,kw,hw⟩
    exact ⟨fun u => congr u a,fun u => congr u a.symm⟩
  exact ⟨fun u => (test (cont u)).mp u,
    fun u => (test (F.isEmbedding.toIsInducing.continuousAt_iff.mpr (cont u))).mpr u⟩

set_option maxHeartbeats 800000 in
lemma uniformSide {D' : Set Plane} {T : Type*} [TopologicalSpace T] {j : Rim k q × D → T}
    {l : Rim k q × D' → T} {F : T ≃ₜ T} {f : Ambient k q → Ambient k q}
    (s : Shape i D') (rep : Represents i l j f)
    (ev : ∀ x, ∃ y, F (j x) = j y ∧ coords y = f (coords x)) :
    ∃ b : ℝ, 0 < b ∧ ∀ (z : Rim k q) (w : Plane), w ∈ square b →
      ∀ (h : w ∈ D) (h' : w ∈ D'), F (j (z,⟨w,h⟩)) = l (z,⟨w,h'⟩) := by
  let A := {x : Ambient k q | x ∈ region (units k q) i →
    ∃ a b, coords a = x ∧ coords b = f x ∧ l a = j b}
  have sub : Data.seam k q ⊆ interior A := by
    rintro _ ⟨b,hb,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (rep b hb)
  obtain ⟨δ,hd,hs⟩ := Data.compactSeam.exists_thickening_subset_open isOpen_interior sub
  refine ⟨δ,hd,?_⟩
  intro z w hw h h'
  let x : Rim k q × D := (z,⟨w,h⟩)
  let y : Rim k q × D' := (z,⟨w,h'⟩)
  have mem : coords y ∈ A := by
    apply interior_subset (s := A)
    apply hs
    refine Metric.mem_thickening_iff.mpr ⟨origin (coords y).1,
      ⟨(coords y).1,⟨z.1.property,z.2.property⟩,rfl⟩,?_⟩
    change dist ((z.1.val,z.2.val),w) ((z.1.val,z.2.val),((0,0) : Plane)) < δ
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨hd,hw⟩
  obtain ⟨a,b,ea,eb,e⟩ := mem (coordsMem s y)
  obtain ⟨u,eu,hu⟩ := ev x
  have eq : b = u := coordsEmb.injective (eb.trans hu.symm)
  have ay : a = y := coordsEmb.injective ea
  subst a b
  exact eu.trans e.symm

universe v
variable {n : ℕ} {W Y Z : Body.{v} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} (R : Rounding P)

lemma smallSupport :
    ∃ K : Set (Ambient k q), IsCompact K ∧ Data.seam k q ⊆ interior K ∧
      K ⊆ window k q R.radius ∧ K ⊆ window k q R.support ∧
      ∀ x, coords x ∈ K → ∀ y, P.old (R.left x) = P.block y → y ∈ range R.right := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let B := P.block '' (range R.right)ᶜ
  have cl : IsClosed B :=
    (R.rightProduct.1.isOpen_range.isClosed_compl.isCompact.image P.blockEmb.continuous).isClosed
  obtain ⟨V,o,e⟩ := (coordsEmb (k := k) (q := q) (D := leftHalf R.radius)).toIsInducing.isOpen_iff.mp
    (cl.isOpen_compl.preimage (P.oldEmb.continuous.comp R.leftProduct.1.continuous))
  have sub : Data.seam k q ⊆ V := by
    rintro _ ⟨b,hb,rfl⟩
    let z := liftUnit hb
    let x : Rim k q × leftHalf R.radius := (z,⟨0,(leftShape (R.pos.trans R.small)).zero⟩)
    let y : Rim k q × quadrant R.radius := (z,⟨0,(rightShape (R.pos.trans R.small)).zero⟩)
    change x ∈ coords ⁻¹' V
    rw [e]
    rintro ⟨t,ht,et⟩
    exact ht ⟨y,P.blockEmb.injective (((overlap R x y).mpr rfl).symm.trans et.symm)⟩
  obtain ⟨K,c,h,m⟩ := exists_compact_between Data.compactSeam
    (o.inter windowOpen) (subset_inter sub (seamWindow R.pos))
  have ks := m.trans inter_subset_right
  refine ⟨K,c,h,fun x hx => ⟨(ks hx).1.trans R.small,(ks hx).2.trans R.small⟩,ks,?_⟩
  intro x hx y hy
  have v : x ∈ coords ⁻¹' V := (m hx).1
  rw [e] at v
  by_contra hn
  exact v ⟨y,hn,hy.symm⟩

set_option maxHeartbeats 600000 in
lemma preserveMeet (p : Motion k q K) (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)
    (lf : ∀ x, ∃ y, F (R.left x) = R.left y ∧ coords y = p.f false (coords x))
    (rg : ∀ x, ∃ y, G (R.right x) = R.right y ∧ coords y = p.f true (coords x))
    (mf : ∀ t, F t ≠ t → ∃ x, R.left x = t ∧ coords x ∈ K)
    (mg : ∀ t, G t ≠ t → ∃ x, R.right x = t ∧ coords x ∈ K)
    (safe : ∀ x, coords x ∈ K → ∀ y, P.old (R.left x) = P.block y → y ∈ range R.right)
    (x : W.X) (y : Handle k q) :
    P.old x = P.block y ↔ P.old (F x) = P.block (G y) := by
  have walliff : G y ∈ range wall ↔ y ∈ range wall := by
    by_cases h : G y = y
    · rw [h]
    obtain ⟨v,rfl,_⟩ := mg y h
    obtain ⟨w,ew,cw⟩ := rg v
    rw [ew,R.rightWall,R.rightWall]
    have tr (u : Rim k q × quadrant R.radius) :
        coords u ∈ trace (units k q) ↔ u.2.val.1 = 0 :=
      ⟨fun a => a.2.1,fun a => ⟨⟨u.1.1.property,u.1.2.property⟩,a,u.2.property.2.2⟩⟩
    rw [← tr w,← tr v,cw,p.trace]
  have forward (t : W.X) (h : P.old t = P.block y) : P.old (F t) = P.block (G y) := by
    by_cases hy : y ∈ range R.right
    · obtain ⟨v,rfl⟩ := hy
      obtain ⟨z,_,hz⟩ := (P.meet _ _).mp h
      have zero := (R.rightWall v).mp ⟨z,hz⟩
      let u : Rim k q × leftHalf R.radius :=
        (v.1,⟨v.2.val,v.2.property.1,zero.ge⟩)
      have tu := P.oldEmb.injective (h.trans ((overlap R u v).mpr rfl).symm)
      obtain ⟨u',eu,cu⟩ := lf u
      obtain ⟨v',ev,cv⟩ := rg v
      rw [tu,eu,ev,overlap,cu,cv]
      have vt : coords v ∈ trace (units k q) :=
        ⟨⟨v.1.1.property,v.1.2.property⟩,zero,v.2.property.2.2⟩
      change p.f false (coords v) = p.f true (coords v)
      exact p.agree vt
    have ft : F t = t := by
      by_contra hn
      obtain ⟨u,hu,hk⟩ := mf t hn
      exact hy (safe u hk y ((congrArg P.old hu).trans h))
    have gy : G y = y := by
      by_contra hn
      obtain ⟨v,hv,_⟩ := mg y hn
      exact hy ⟨v,hv⟩
    rw [ft,gy,h]
  refine ⟨forward x,fun h => ?_⟩
  obtain ⟨z,_,hz⟩ := (P.meet _ _).mp h
  obtain ⟨w,hw⟩ := walliff.mp ⟨z,hz⟩
  have e := (P.meet (a w) y).mpr ⟨w,rfl,hw⟩
  exact (congrArg P.old (F.injective (P.oldEmb.injective (h.trans (forward _ e).symm)))).trans e

end JointTopology.Reorder.Mixed.Corner

namespace JointTopology.Reorder.Mixed
open HandleData Set Filter Topology Corner
universe u
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

set_option maxHeartbeats 800000 in
theorem alignSides : alignSidesType.{u} := by
  intro d k q _ _ A L C Y Z a s t _ hs _
  let : CompactSpace C.W.X := C.compact
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let R := s.rounding
  let S := t.rounding
  obtain ⟨K,ck,hk,kr,ks,safe⟩ := smallSupport R
  obtain ⟨p,lp,rp⟩ := extendChanges R S isOpen_interior hk
  obtain ⟨F,hF,lf,mf⟩ := globalSide R.leftProduct (fun h => h.1)
    (fun h e => CollarComparison.charts_congr h e) ck kr p leftDomain
  have right := globalSide R.rightProduct
    (by
      rintro d D f p ⟨U,o,hp,H,c,e⟩
      have b : ContinuousAt (fun y => ((f y).1.val,(f y).2.val)) p :=
        ((c.continuousOn.continuousAt (o.mem_nhds hp)).comp continuous_subtype_val.continuousAt).congr e
      exact (IsInducing.subtypeVal.continuousAt_iff.mpr b.fst).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr b.snd))
    (by
      rintro d D f g p ⟨U,o,hp,H,c,e⟩ eg
      exact ⟨U,o,hp,H,c,e.trans (eg.fun_comp _)⟩) ck kr p rightDomain
  obtain ⟨G,hG,rg,mg⟩ := right
  obtain ⟨b,hb,eb⟩ := uniformSide (leftShape (S.pos.trans S.small)) lp lf
  obtain ⟨c,hc,ec⟩ := uniformSide (rightShape (S.pos.trans S.small)) rp rg
  let r := min (min b c) (min R.radius S.radius)
  have hr : 0 < r := lt_min (lt_min hb hc) (lt_min (R.pos.trans R.small) (S.pos.trans S.small))
  have small (w) (h : w ∈ square r) (v : ℝ) (hv : min b c ≤ v) : w ∈ square v :=
    ⟨h.1.trans_le ((min_le_left _ _).trans hv),h.2.trans_le ((min_le_left _ _).trans hv)⟩
  refine ⟨F,G,r,hr,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),hF,hG,?_,?_,
    fun z w h => eb z w (small w h _ (min_le_left _ _)),
    fun z w h => ec z w (small w h _ (min_le_right _ _))⟩
  · intro x hx
    by_contra hn
    obtain ⟨u,hu,ku⟩ := mf x hn
    apply disjoint_left.mp hs (mem_image_of_mem s.old hx)
    rw [← hu,R.oldChart]
    refine ⟨_,?_,rfl⟩
    let w : angle R.radius := ⟨u.2.val,u.2.property.1,Or.inl u.2.property.2⟩
    change (R.change.symm (R.change w)).val ∈ square R.support
    rw [Homeomorph.symm_apply_apply]
    exact ks ku
  · intro x y
    rw [preserveMeet R p F G lf rg mf mg safe x y,s.meet,t.meet]

end JointTopology.Reorder.Mixed
