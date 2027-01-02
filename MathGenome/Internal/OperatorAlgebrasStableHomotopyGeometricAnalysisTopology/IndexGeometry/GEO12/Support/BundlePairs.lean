import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BundlePairs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GoodCover
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSpace

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.Thom IndexGeometry.TOP05.Transport
open JointTopology JointGeometry.Spectra.Specs ContinuousMap unitInterval
namespace IndexGeometry.GEO12.Support.BundlePairs
set_option maxHeartbeats 1200000
variable {K X Y Z : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {V : PlaneBundle K X} {W : PlaneBundle K Y}

def nz (V : PlaneBundle K X) (p : V.Total) := V.vector p ≠ 0

def respects (V : PlaneBundle K X) (W : PlaneBundle K Y) (f : C(V.Total,W.Total)) :=
  ∀ p, nz V p → nz W (f p)

lemma norm_cont (g : V.Metric) : Continuous (normSq V g) := by
  apply continuous_sigma_iff.mpr
  intro n
  let D := V.part n
  have hd : Continuous (fun p : D.Total => (⟨p.1,p.2,p.2⟩ : (D.sum D).Total)) :=
    (FiberBundle.Prod.isInducing_diag D.F D.E D.F D.E).continuous_iff.mpr
      (continuous_id.prodMk continuous_id)
  exact RCLike.continuous_re.comp ((g n).continuous.comp hd)

def scale (V : PlaneBundle K X) (a : ℝ) (p : V.Total) : V.Total :=
  ⟨p.1,⟨p.2.1,(a : K) • p.2.2⟩⟩

lemma scale_cont (V : PlaneBundle K X) (a : Z → ℝ) (p : Z → V.Total)
    (ha : Continuous a) (hp : Continuous p) : Continuous (fun z => scale V (a z) (p z)) := by
  suffices h : Continuous (fun z : V.Total => (⟨fun r : ℝ => scale V r z, by
      obtain ⟨n,x,v⟩ := z
      exact continuous_sigmaMk.comp ((FiberBundle.totalSpaceMk_isInducing
        (V.part n).F (V.part n).E x).continuous.comp
        (RCLike.continuous_ofReal.smul continuous_const))⟩ : C(ℝ,V.Total))) from
    (h.comp hp).eval ha
  apply continuous_sigma_iff.mpr
  intro n
  refine (ContinuousMap.curry (⟨fun z : (V.part n).Total × ℝ => scale V z.2 ⟨n,z.1⟩, ?_⟩ : C(_, V.Total))).continuous
  let D := V.part n
  refine (continuous_sigmaMk («σ» := fun i => (V.part i).Total) (i := n)).comp (f := fun z : D.Total × ℝ => (⟨z.1.1,(z.2 : K) • z.1.2⟩ : D.Total)) ?_
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  have h := (FiberBundle.continuousAt_totalSpace D.F (Prod.fst : D.Total × ℝ → D.Total)
    (x₀ := z)).mp continuous_fst.continuousAt
  refine ⟨h.1, ?_⟩
  let e := trivializationAt D.F D.E z.1.1
  apply (((RCLike.continuous_ofReal (K := K)).comp (continuous_snd : Continuous (Prod.snd : D.Total × ℝ → ℝ))).continuousAt.smul h.2).congr
  filter_upwards [h.1.eventually (e.open_baseSet.eventually_mem
    (FiberBundle.mem_baseSet_trivializationAt D.F D.E z.1.1))] with w hw
  exact (map_smul (e.linearEquivAt K _ hw) (w.2 : K) w.1.2).symm

lemma norm_scale (g : V.Metric) (a : ℝ) (p : V.Total) :
    normSq V g (scale V a p) = a ^ 2 * normSq V g p := by
  obtain ⟨n,x,v⟩ := p
  change RCLike.re ((g n).inner x ((a : K) • v) ((a : K) • v)) =
    a ^ 2 * RCLike.re ((g n).inner x v v)
  rw [(g n).smul, ← (g n).symm, (g n).smul, RCLike.re_ofReal_mul,
    RCLike.star_def, RCLike.conj_re, RCLike.re_ofReal_mul, sq, mul_assoc]

lemma norm_zero (g : V.Metric) (p : V.Total) (h : ¬ nz V p) : normSq V g p = 0 := by
  obtain ⟨n,⟨x,hx⟩,v⟩ := p
  subst n
  change ¬ v ≠ 0 at h
  have e : v = 0 := not_not.mp h
  have k := norm_scale g 0 (V.point x v)
  have he : scale V 0 (V.point x v) = V.point x v := by
    change V.point x ((((0 : ℝ) : K)) • v) = V.point x v
    rw [RCLike.ofReal_zero, zero_smul,e]
  rw [he,zero_pow (by decide : 2 ≠ 0), zero_mul] at k
  exact k

lemma norm_pos (g : V.Metric) (p : V.Total) (h : nz V p) : 0 < normSq V g p := by
  obtain ⟨n,⟨x,hx⟩,v⟩ := p
  subst n
  exact (g _).pos _ v h

variable (g : V.Metric) (h : W.Metric)

lemma denom (f : C(V.Total,W.Total)) (hf : respects V W f) (p : Disk V g) :
    0 < 1 - normSq V g p.val + normSq W h (f p.val) := by
  by_cases hp : nz V p.val
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.property) (norm_pos h _ (hf _ hp))
  rw [norm_zero g _ hp, sub_zero]
  by_cases hq : nz W (f p.val)
  · exact add_pos one_pos (norm_pos h _ hq)
  rw [norm_zero h _ hq, add_zero]
  exact one_pos

lemma formula (f : C(V.Total,W.Total)) (hf : respects V W f) (p : Disk V g) :
    normSq W h (scale W (Real.sqrt (1 - normSq V g p.val + normSq W h (f p.val)))⁻¹ (f p.val)) =
      normSq W h (f p.val) / (1 - normSq V g p.val + normSq W h (f p.val)) := by
  rw [norm_scale, inv_pow, Real.sq_sqrt (denom g h f hf p).le, div_eq_inv_mul]

/-- Normalize the image vector together with a spare coordinate of squared length
1 − ‖v‖². On the sphere this gives ordinary radial normalization. The extra coordinate
keeps the denominator positive everywhere else, including on the zero section. -/
def radial (f : C(V.Total,W.Total)) (hf : respects V W f) : C(Disk V g, Disk W h) where
  toFun p := ⟨scale W (Real.sqrt (1 - normSq V g p.val + normSq W h (f p.val)))⁻¹ (f p.val), by
    rw [formula g h f hf p, div_le_one (denom g h f hf p)]
    exact le_add_of_nonneg_left (sub_nonneg.mpr p.property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply scale_cont
    · exact ((continuous_const.sub ((norm_cont g).comp continuous_subtype_val)).add
        ((norm_cont h).comp (f.continuous.comp continuous_subtype_val))).sqrt.inv₀
          (fun p => (Real.sqrt_pos.mpr (denom g h f hf p)).ne')
    exact f.continuous.comp continuous_subtype_val

lemma radial_bd (f : C(V.Total,W.Total)) (hf : respects V W f) :
    Set.MapsTo (radial g h f hf) (boundary V g) (boundary W h) := by
  intro p hp
  exact (formula g h f hf p).trans ((div_eq_one_iff_eq (denom g h f hf p).ne').mpr
    (by rw [show normSq V g p.val = 1 from hp, sub_self, zero_add]))

lemma radial_hom {f k : C(V.Total,V.Total)} (hf : respects V V f) (hk : respects V V k)
    (H : HomotopicWith f k (respects V V)) :
    HomotopicWith (radial g g f hf) (radial g g k hk)
      (fun u => Set.MapsTo u (boundary V g) (boundary V g)) := by
  obtain ⟨H⟩ := H
  refine ⟨{ toFun := fun z => radial g g _ (H.prop z.1) z.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := fun t => radial_bd g g _ (H.prop t) }⟩
  · have c := H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_snd : Continuous (Prod.snd : I × Disk V g → _))))
    apply Continuous.subtype_mk
    apply scale_cont
    · exact ((continuous_const.sub ((norm_cont g).comp
        (continuous_subtype_val.comp continuous_snd))).add ((norm_cont g).comp c)).sqrt.inv₀
          (fun p => (Real.sqrt_pos.mpr (denom g g _ (H.prop p.1) p.2)).ne')
    exact c
  · intro p
    have e : H.toHomotopy.curry 0 = f := ContinuousMap.ext H.apply_zero
    exact congrArg (fun a : {u // respects V V u} => radial g g a.val a.property p)
      (show (⟨_, H.prop 0⟩ : {u // respects V V u}) = ⟨f,hf⟩ from Subtype.ext e)
  · intro p
    have e : H.toHomotopy.curry 1 = k := ContinuousMap.ext H.apply_one
    exact congrArg (fun a : {u // respects V V u} => radial g g a.val a.property p)
      (show (⟨_, H.prop 1⟩ : {u // respects V V u}) = ⟨k,hk⟩ from Subtype.ext e)

lemma radial_id : radial g g (ContinuousMap.id _) (fun _ a => a) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change scale V (Real.sqrt (1 - normSq V g p.val + normSq V g p.val))⁻¹ p.val = p.val
  rw [sub_add_cancel, Real.sqrt_one, inv_one]
  obtain ⟨⟨n,x,v⟩,hp⟩ := p
  change (⟨n,⟨x, ((1 : ℝ) : K) • v⟩⟩ : V.Total) = ⟨n,⟨x,v⟩⟩
  rw [RCLike.ofReal_one,one_smul]

/-- Pull the bundle back to the cylinder. Keeping the two endpoint maps explicit
allows us to substitute them before computing in the dependent fibers. -/
lemma transport [CompactSpace X] [T2Space X] (V : PlaneBundle K X)
    (a b : X → X) (H : C(X × I,X)) (ha : (fun x => H (x,0)) = a)
    (hb : (fun x => H (x,1)) = b) :
    ∃ L : ∀ x, V.Fiber (a x) ≃ₗ[K] V.Fiber (b x),
    (∀ {A : Type} [TopologicalSpace A] (x : A → X) (v : ∀ z, V.Fiber (b (x z))),
      Continuous x → Continuous (fun z => V.point (b (x z)) (v z)) →
      Continuous (fun z => V.point (a (x z)) ((L (x z)).symm (v z)))) ∧
    ∀ (x : V.Total → X) (v : ∀ z, V.Fiber (a (x z))),
      Continuous x → Continuous (fun z => V.point (a (x z)) (v z)) →
      ∃ T : C(I × V.Total,V.Total),
        (∀ z, T (0,z) = V.point (a (x z)) (v z)) ∧
        (∀ z, T (1,z) = V.point (b (x z)) (L (x z) (v z))) ∧
        ∀ t z, v z ≠ 0 → nz V (T (t,z)) := by
  subst a b
  let D := V.pullback H
  let T := fun n => Classical.choice (moves D n)
  refine ⟨fun x => travel D T x 0 1, ?_, ?_⟩
  · intro A _ x v hx hv
    have c := travel_cont D T x (fun _ => 1) (fun _ => 0) v hx continuous_const continuous_const
      ((pull_cont V H (fun z => (x z,1)) (hx.prodMk continuous_const) v).mpr hv)
    have d := (pull_cont V H (fun z => (x z,0)) (hx.prodMk continuous_const)
      (fun z => travel D T (x z) 1 0 (v z))).mp c
    exact d.congr fun z => congrArg (V.point _) (travel_symm D T (x z) 0 1 (v z)).symm
  intro x v hx hv
  let w := fun p : I × V.Total => travel D T (x p.2) 0 p.1 (v p.2)
  refine ⟨⟨fun p => V.point (H (x p.2,p.1)) (w p), ?_⟩, ?_, fun _ => rfl, ?_⟩
  · apply (pull_cont V H (fun p : I × V.Total => (x p.2,p.1))
      ((hx.comp continuous_snd).prodMk continuous_fst) w).mp
    exact travel_cont D T (x ∘ Prod.snd) (fun _ => 0) Prod.fst (fun p => v p.2)
      (hx.comp continuous_snd) continuous_const continuous_fst
      (((pull_cont V H (fun z => (x z,0)) (hx.prodMk continuous_const) v).mpr hv).comp continuous_snd)
  · intro z
    exact congrArg (V.point _) (travel_same D T (x z) 0 (v z))
  intro t z hz
  exact (map_ne_zero_iff _ (travel D T (x z) 0 t).injective).mpr hz

lemma endLift [CompactSpace X] [T2Space X] (V : PlaneBundle K X)
    (b : C(X,X)) (hb : Homotopic (ContinuousMap.id X) b) :
    ∃ (L : ∀ x, V.Fiber x ≃ₗ[K] V.Fiber (b x)) (F : C(V.Total,V.Total)),
    (∀ p, F p = V.point (b (V.proj p)) (L (V.proj p) (V.vector p))) ∧
    HomotopicWith (ContinuousMap.id _) F (respects V V) ∧
    ∀ {A : Type} [TopologicalSpace A] (x : A → X) (v : ∀ z, V.Fiber (b (x z))),
      Continuous x → Continuous (fun z => V.point (b (x z)) (v z)) →
      Continuous (fun z => V.point (x z) ((L (x z)).symm (v z))) := by
  obtain ⟨H⟩ := hb
  obtain ⟨L,hi,ht⟩ := transport V id b
    ⟨fun p => H (p.2,p.1), H.continuous.comp continuous_swap⟩
    (funext H.apply_zero) (funext H.apply_one)
  obtain ⟨T,h0,h1,hn⟩ := ht V.proj V.vector (proj_cont V) (taut V)
  exact ⟨L,⟨fun z => T (1,z),T.continuous.comp (continuous_const.prodMk continuous_id)⟩,h1,
    ⟨{toContinuousMap := T, map_zero_left := fun z => (h0 z).trans (point_vector V z),
      map_one_left := fun _ => rfl, prop' := hn}⟩,hi⟩

/-- From FG ∼ id and GJ ∼ id obtain GF ∼ GFGJ ∼ GJ ∼ id within the
specified class of maps. This avoids a coherence assumption on the base homotopies. -/
lemma cancel {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (P : A → Prop) (Q : B → Prop) (F : C(B,A)) (G : C(A,B)) (J : C(B,A))
    (hf : ∀ x, Q x → P (F x)) (hg : ∀ x, P x → Q (G x)) (hj : ∀ x, Q x → P (J x))
    (h : HomotopicWith (ContinuousMap.id _) (F.comp G) (fun u => ∀ x, P x → P (u x)))
    (k : HomotopicWith (ContinuousMap.id _) (G.comp J) (fun u => ∀ x, Q x → Q (u x))) :
    HomotopicWith (G.comp F) (ContinuousMap.id _) (fun u => ∀ x, Q x → Q (u x)) := by
  obtain ⟨H⟩ := h
  obtain ⟨K'⟩ := k
  refine ⟨HomotopyWith.trans (f₁ := (G.comp F).comp (G.comp J)) ?_
    ((HomotopyWith.trans K' ?_).symm)⟩
  · exact { toFun := fun z => G (F (K' z))
            continuous_toFun := G.continuous.comp (F.continuous.comp K'.continuous)
            map_zero_left := fun z => congrArg (G ∘ F) (K'.apply_zero z)
            map_one_left := fun z => congrArg (G ∘ F) (K'.apply_one z)
            prop' := fun t z hz => hg _ (hf _ (K'.prop t z hz)) }
  exact { toFun := fun z => G (H (z.1,J z.2))
          continuous_toFun := G.continuous.comp (H.continuous.comp
            (continuous_fst.prodMk (J.continuous.comp continuous_snd)))
          map_zero_left := fun z => congrArg G (H.apply_zero (J z))
          map_one_left := fun z => congrArg G (H.apply_one (J z))
          prop' := fun t z hz => hg _ (H.prop t _ (hj z hz)) }

lemma pull_point (V : PlaneBundle K X) (f : C(Y,X)) (p : (V.pullback f).Total) :
    pullbackTotal V f p =
      V.point (f ((V.pullback f).proj p)) ((V.pullback f).vector p) := by
  exact (point_vector V (pullbackTotal V f p)).symm.trans (by
    obtain ⟨n,⟨x,hx⟩,v⟩ := p
    subst n
    rfl)

/-- First lift both base homotopies on total spaces. The lift A factors as FG.
Use inverse fiber transport along A to factor the second lift B as GJ. -/
lemma raw [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (V : PlaneBundle K X) (e : HomotopyEquiv X Y) :
    let W := V.pullback e.invFun
    let F := pullbackTotal V e.invFun
    ∃ G : C(V.Total,W.Total), respects V W G ∧
      HomotopicWith (F.comp G) (ContinuousMap.id _) (respects V V) ∧
      HomotopicWith (G.comp F) (ContinuousMap.id _) (respects W W) := by
  let W := V.pullback e.invFun
  let F := pullbackTotal V e.invFun
  obtain ⟨L,A,ha,hA,hi⟩ := endLift V _ e.left_inv.symm
  obtain ⟨R,B,hb,hB,_⟩ := endLift W _ e.right_inv.symm
  let G : C(V.Total,W.Total) := ⟨fun z =>
    W.point (e (V.proj z)) (L (V.proj z) (V.vector z)),
    (pull_cont V e.invFun (e ∘ V.proj) (e.toFun.continuous.comp (proj_cont V))
      (fun z => L (V.proj z) (V.vector z))).mpr (A.continuous.congr ha)⟩
  have hf : respects W V F := by
    intro p hp
    rw [show F p = _ from pull_point V e.invFun p]
    exact hp
  have hg : respects V W G := fun p hp =>
    (map_ne_zero_iff _ (L (V.proj p)).injective).mpr hp
  let x := e.invFun ∘ W.proj
  let v := fun z => R (W.proj z) (W.vector z)
  have c := (pull_cont V e.invFun (e.toFun ∘ x)
    (e.toFun.continuous.comp (e.invFun.continuous.comp (proj_cont W))) v).mp
      (B.continuous.congr hb)
  let J : C(W.Total,V.Total) := ⟨fun z => V.point (x z) ((L (x z)).symm (v z)),
    hi x v (e.invFun.continuous.comp (proj_cont W)) c⟩
  have hj : respects W V J := fun z hz =>
    (map_ne_zero_iff _ (L (x z)).symm.injective).mpr
      ((map_ne_zero_iff _ (R (W.proj z)).injective).mpr hz)
  have eq : F.comp G = A := ContinuousMap.ext fun p =>
    (pull_point V e.invFun (G p)).trans (ha p).symm
  have eq' : G.comp J = B := by
    refine ContinuousMap.ext fun p => Eq.trans ?_ (hb p).symm
    exact congrArg (W.point (e (x p))) ((L (x p)).apply_symm_apply (v p))
  rw [← eq] at hA
  rw [← eq'] at hB
  exact ⟨G,hg,hA.symm,cancel (nz V) (nz W) F G J hf hg hj hA hB⟩

lemma descend (f : C(Disk V g,Z)) (z : Z) (hf : ∀ x ∈ boundary V g, f x = z) :
    ∃ F : C(space V g,Z), F (space V g).point = z ∧ ∀ p, F (Thom.mk V g p) = f p := by
  let a : Augmented V g → Z := Sum.elim f (fun _ => z)
  have ha : ∀ p, atInfinity V g p → a p = z := by
    rintro (p|p) hp
    · exact hf p hp
    rfl
  exact ⟨⟨Quot.lift a (fun p q r => (ha p r.1).trans (ha q r.2).symm),
    continuous_quot_lift _ (f.continuous.sumElim continuous_const)⟩,rfl,fun _ => rfl⟩

/-- Descend the map into the path space, then evaluate. This uses local
compactness of the interval and works for the augmented quotient even for empty spheres. -/
lemma descend_hom (u : C(Disk V g, Disk V g)) (U : C(space V g, space V g))
    (hu : U (space V g).point = (space V g).point)
    (hm : ∀ p, U (Thom.mk V g p) = Thom.mk V g (u p))
    (H : HomotopicWith u (ContinuousMap.id _) (fun k => Set.MapsTo k (boundary V g) (boundary V g))) :
    HomotopicRel U (ContinuousMap.id _) {(space V g).point} := by
  obtain ⟨H⟩ := H
  let f : C(Disk V g × I,space V g) :=
    ⟨fun p => Thom.mk V g (H (p.2,p.1)),
      (Thom.mk V g).continuous.comp (H.continuous.comp continuous_swap)⟩
  obtain ⟨F,hp,hf⟩ := descend g f.curry (ContinuousMap.const I (space V g).point)
    (fun x hx => ContinuousMap.ext fun t => (mk_eq_point_iff V g _).mpr (H.prop t hx))
  refine ⟨{toFun := fun z => F z.2 z.1
           continuous_toFun := F.uncurry.continuous.comp continuous_swap
           map_zero_left := ?_
           map_one_left := ?_
           prop' := ?_}⟩
  · intro x
    rcases point_or_mk V g x with rfl | ⟨p,rfl⟩
    · rw [hp,hu]; rfl
    rw [hf,hm]
    exact congrArg (Thom.mk V g) (H.apply_zero p)
  · intro x
    rcases point_or_mk V g x with rfl | ⟨p,rfl⟩
    · rw [hp]; rfl
    rw [hf]
    exact congrArg (Thom.mk V g) (H.apply_one p)
  intro t x hx
  obtain rfl : x = (space V g).point := hx
  change F _ t = _
  rw [hp,hu]
  rfl

lemma pull_scale (V : PlaneBundle K X) (f : C(Y,X)) (a : ℝ) (p : (V.pullback f).Total) :
    pullbackTotal V f (scale _ a p) = scale V a (pullbackTotal V f p) := rfl

/-- Radial normalization commutes definitionally with the pullback projection
on either side, since that projection preserves the squared norm and scalar multiplication. -/
theorem transfer : BundlePairsSpec.transfer := by
  intro K X Y _ _ _ _ _ _ _ V g e
  let W := V.pullback e.invFun
  let h := pullbackMetric V g e.invFun
  let F := pullbackTotal V e.invFun
  let d := diskMap W h V g F (fun _ => rfl)
  let q := pullbackMap V g e.invFun
  obtain ⟨G,hg,H,J⟩ := raw V e
  let r := radial g h G hg
  have hr := radial_bd g h G hg
  obtain ⟨S,hs,hm⟩ := descend g ((Thom.mk W h).comp r) (space W h).point
    (fun p hp => (mk_eq_point_iff W h _).mpr (hr hp))
  let s : BasedMap (space V g) (space W h) := ⟨S,hs⟩
  have hf : respects W V F := by
    intro p hp
    rw [show F p = _ from pull_point V e.invFun p]
    exact hp
  have left := radial_hom g (f := F.comp G) (fun p hp => hf _ (hg p hp))
    (fun _ a => a) H
  have right := radial_hom h (f := G.comp F) (fun p hp => hg _ (hf p hp))
    (fun _ a => a) J
  rw [radial_id] at left right
  refine ⟨fun _ a => a,r,s,hr,hm,left,right,?_,?_⟩
  · apply descend_hom g (d.comp r) _ (by exact (congrArg q.hom hs).trans q.point_eq) _ left
    intro p
    exact congrArg q.hom (hm p)
  apply descend_hom h (r.comp d) _ (by exact (congrArg S q.point_eq).trans hs) _ right
  exact fun p => hm (d p)

open P202.Cellular Geo0702.Spin.Nerve Set

lemma compactCW (A : Type) [TopologicalSpace A] [CWStructure A]
    [Finite (Σ n, Cell A n)] : CompactSpace A := by
  have eq : (⋃ c : Σ n, Cell A n, closedCell A c.1 c.2) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hx⟩ := iUnion_eq_univ_iff.mp (CWStructure.cover (X := A)) x
    obtain ⟨c,y,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n y,rfl⟩
  constructor
  rw [← eq]
  apply isCompact_iUnion
  intro c
  let : CompactSpace (P202.Cellular.Disk c.1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range (characteristic A c.1 c.2).continuous

theorem finiteModel : BundlePairsSpec.finiteModel := by
  intro M hM
  obtain ⟨ι,U,_,hU,_⟩ := GoodCover.finiteGoodCover M hM (fun _ : Unit => (univ : Set M))
    (fun _ => isOpen_univ) (iUnion_eq_univ_iff.mpr fun _ => ⟨(), trivial⟩)
  refine ⟨ι,U,hU,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨C,hC⟩,_⟩ := hU
  let : CompactSpace M := hM.1
  let : CWStructure (nerve U.sets).Realization := C
  let : CompactSpace (nerve U.sets).Realization := compactCW _
  intro e K _ V g
  exact transfer V g e

end IndexGeometry.GEO12.Support.BundlePairs
