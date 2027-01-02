import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Grassmann

noncomputable section
namespace IndexGeometry.TOP05.StableGrass
open BundleKSpec BundleGroup GrassSpec JointTopology.Bundles.Grass
open PlaneBundle Transport JointTopology.Bundles Models
open scoped unitInterval
universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {U : Tower} {E : PlaneBundle ℂ X} {N : ℕ}
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma Emb.good (j : Emb E N) (x : Y → X) (a : ∀ y, E.Fiber (x y)) (ha : Good E x a) :
    Continuous fun y => j.i (x y) (a y) := j.cont.comp ha

def Emb.level (j : Emb E N) (n : ℕ) : Injection (E.part n) N where
  i x := (j.i x.val).comp (atLevel E n x).symm.toLinearMap
  inj x := (j.inj _).comp (atLevel E n x).symm.injective
  cont := by
    apply j.good (fun p : (E.part n).Total => p.1.val)
      (fun p => (atLevel E n p.1).symm p.2)
    apply (level_cont E n (fun p : (E.part n).Total => p.1) _).mpr
    simp only [LinearEquiv.apply_symm_apply]
    exact continuous_id

lemma rank_diff (x : X) (s : ℕ) :
    rankAt ℂ x (diff E s) = (E.rank x : ℤ) - s := by
  unfold diff
  rw [← BundleK.mk_eq_sub]
  rfl

lemma rank_rep {a : BundleKSpec.Group ℂ X} {f : C(X,Target U)}
    (h : Represents U a f) (x : X) : (f x).1 = rankAt ℂ x a := by
  obtain ⟨E,s,rfl,N,j,g,hg,⟨H⟩⟩ := h
  have c : Continuous (fun t : I => (H (t,x)).1) :=
    (H.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have e := PreconnectedSpace.constant inferInstance c (x := 0) (y := 1)
  simpa only [H.apply_zero,H.apply_one, (hg x).1,rank_diff] using e

lemma eval_zero (x : X) (a : BundleKSpec.Group ℂ X) :
    a ∈ (evaluation ℂ x).ker ↔ rankAt ℂ x a = 0 := by
  change rankAt ℂ x a • ofBundle (.trivial ℂ Unit 1) = 0 ↔ _
  constructor
  · intro h
    have e := congrArg (rankAt ℂ ()) h
    rw [map_zsmul,map_zero,show rankAt ℂ () (ofBundle (.trivial ℂ Unit 1)) = 1 by
      change (1 : ℤ) - 0 = 1; simp,smul_eq_mul,mul_one] at e
    exact e
  · intro h
    rw [h, zero_smul]

lemma extendCont (r N : ℕ) :
    Continuous (extendPlane (𝕜 := ℂ) (r := r) (s := ↑N) le_top) := by
  obtain ⟨M,_⟩ := Schubert.ordinary ℂ
  exact ((M r).stages N).choose_spec.2.2.1.continuous

lemma reindex (U : Tower) {m n : ℕ} (h : m = n) (w : Plane ℂ m ⊤) :
    ∃ v : Plane ℂ n ⊤, U.inc m w = U.inc n v ∧ v.space = w.space := by
  subst n
  exact ⟨w,rfl,rfl⟩

lemma exists_display (U : Tower) (j : Emb E N) (s : ℕ) :
    ∃ f, Displays U j s f := by
  choose g hg using fun n => (@Grassmann.images (Level E.rank n) _ N).1 ℂ
    (E.part n) (j.level n)
  let b (n : ℕ) (x : Level E.rank n) :=
    U.inc _ (extendPlane le_top (g n x))
  let a (x : X) := b (E.rank x) ⟨x,rfl⟩
  have ca : Continuous a := by
    apply discreteLocal E.rank
    intro n
    have e (x : Level E.rank n) : a x.val = b n x := by
      obtain ⟨x,h⟩ := x
      subst n
      rfl
    simp_rw [e]
    exact (U.emb _).continuous.comp ((extendCont _ _).comp (g n).continuous)
  refine ⟨⟨fun x => ((E.rank x : ℤ) - s,a x),
    ((continuous_of_discreteTopology (f := fun k : ℕ => (k : ℤ) - s)).comp
      E.rank.continuous).prodMk ca⟩,fun x => ⟨rfl,?_⟩⟩
  let y : Level E.rank (E.rank x) := ⟨x,rfl⟩
  have e := Grassmann.imageRange _ (hg _ ) y
  let w := extendPlane (t := ⊤) le_top (g _ y)
  have h : (E.part (E.rank x)).rank = E.rank x := E.dimension _
  obtain ⟨v,hv,he⟩ := reindex U h w
  exact ⟨v,hv,congrArg SetLike.coe (he.trans e)⟩

lemma exists_rep [CompactSpace X] [T2Space X] (U : Tower) (a : K0 X) :
    ∃ f, Represents U a f := by
  obtain ⟨E,s,rfl⟩ := BundleGroup.normal a
  obtain ⟨N,⟨d⟩⟩ := BundleGroup.realization E
  let j : Emb E N := ⟨d.i,fun x => Function.LeftInverse.injective (d.left x),
    d.ci _ (proj_cont E) _ (taut E)⟩
  obtain ⟨f,hf⟩ := exists_display U j s
  exact ⟨f,E,s,rfl,N,j,f,hf,.refl _⟩

def Emb.pull (j : Emb E N) (h : C(Y,X)) : Emb (E.pullback h) N where
  i y := j.i (h y)
  inj y := j.inj _
  cont := j.good _ _ ((pulled E h _ (proj_cont _) _).mp (taut _))

def trivPull (s : ℕ) (h : C(Y,X)) :
    ((PlaneBundle.trivial ℂ X s).pullback h).Iso (PlaneBundle.trivial ℂ Y s) :=
  isoOf (fun _ => LinearEquiv.refl _ _) (by
    intro T _ x hx a
    exact (pulled (.trivial ℂ X s) h x hx a).trans ((trivialGood s _ (h.continuous.comp hx) a).trans
      (trivialGood s x hx a).symm))

lemma natural [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (h : C(Y,X)) (p : K0 X →+ K0 Y) (hp : Pulls h p)
    {a : K0 X} {f : C(X,Target U)} (hf : Represents U a f) :
    Represents U (p a) (f.comp h) := by
  obtain ⟨E,s,rfl,N,j,g,hg,H⟩ := hf
  refine ⟨E.pullback h,s,?_,N,j.pull h,g.comp h,fun y => hg (h y),H.comp (.refl h)⟩
  unfold diff
  rw [map_sub,hp,hp]
  exact congrArg (ofBundle (E.pullback h) - ·) (BundleK.ofBundle_iso (trivPull s h))

def trivSum (X : Type u) [TopologicalSpace X] (s t : ℕ) :
    ((PlaneBundle.trivial ℂ X s).sum (PlaneBundle.trivial ℂ X t)).Iso (PlaneBundle.trivial ℂ X (s+t)) := by
  let e : (Vec s × Vec t) ≃L[ℂ] Vec (s+t) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Vec,Module.finrank_prod])
  refine isoOf (fun x => (join (.trivial ℂ X s) (.trivial ℂ X t) x).symm.trans e.toLinearEquiv) ?_
  intro T _ x hx a
  refine (parts _ _ x hx a).trans ?_
  erw [trivialGood s x hx,trivialGood t x hx,trivialGood (s+t) x hx]
  exact continuous_prodMk.symm.trans e.toHomeomorph.isEmbedding.continuous_iff

lemma addition (U : Tower) (E F : PlaneBundle ℂ X) (s t N : ℕ)
    (j : Emb (E.sum F) N) (f : C(X,Target U)) (hf : Displays U j (s+t) f) :
    Represents U (diff E s + diff F t) f := by
  refine ⟨E.sum F,s+t,?_,N,j,f,hf,.refl _⟩
  unfold diff
  have k (A B : PlaneBundle ℂ X) : ofBundle (A.sum B) = ofBundle A + ofBundle B := BundleK.ofBundle_sum _ _
  have e : ofBundle ((PlaneBundle.trivial ℂ X s).sum (.trivial ℂ X t)) = ofBundle (.trivial ℂ X (s+t)) := BundleK.ofBundle_iso (trivSum X s t)
  rw [← e,k,k]
  abel

lemma fromLevel {j : Emb E N} {s : ℕ} {f : C(X,Target U)} (hf : Displays U j s f)
    {n : ℕ} (x : Level E.rank n) {k : ℕ} (w : Plane ℂ k ⊤)
    (hk : k = n) (hw : (w.space : Set (ℕ → ℂ)) =
      Set.range (fun v => pad ((j.level n).i x v))) :
    (f x.val).2 = U.inc k w := by
  obtain ⟨x,h⟩ := x
  subst n
  subst k
  obtain ⟨v,hv,he⟩ := (hf x).2
  have eq : v.space = w.space := SetLike.coe_injective (he.trans hw.symm)
  have e : v = w := by cases v; cases w; congr
  exact hv.trans (congrArg _ e)

lemma sameDim {j l : Emb E N} {s : ℕ} {f g : C(X,Target U)} (hf : Displays U j s f)
    (hg : Displays U l s g) : f.Homotopic g := by
  have localH (n : ℕ) :
      ∃ H : C(I × Level E.rank n,U.space),
        (∀ x, H (0,x) = (f x.val).2) ∧ ∀ x, H (1,x) = (g x.val).2 := by
    obtain ⟨p,hp⟩ := (@Grassmann.images (Level E.rank n) _ N).1 ℂ _ (j.level n)
    obtain ⟨q,hq⟩ := (@Grassmann.images (Level E.rank n) _ N).1 ℂ _ (l.level n)
    obtain ⟨P,Q,a,b,⟨H⟩⟩ := (@Grassmann.independence (Level E.rank n) _ N).1 ℂ _
      (j.level n) (l.level n) _ _ hp hq
    refine ⟨⟨fun z => U.inc _ (extendPlane le_top (H z)),
      (U.emb _).continuous.comp ((extendCont _ _).comp H.continuous)⟩,?_,?_⟩
    · intro x
      simp only [ContinuousMap.coe_mk,H.apply_zero,a]
      exact (fromLevel hf x _ (E.dimension n)
        (congrArg SetLike.coe (Grassmann.imageRange _ hp x))).symm
    · intro x
      simp only [ContinuousMap.coe_mk,H.apply_one,b]
      exact (fromLevel hg x _ (E.dimension n)
        (congrArg SetLike.coe (Grassmann.imageRange _ hq x))).symm
  choose H h₀ h₁ using localH
  let k (z : I × X) := H (E.rank z.2) (z.1,⟨z.2,rfl⟩)
  have ck : Continuous k := by
    let r : C(I × X,ℕ) := E.rank.comp ContinuousMap.snd
    apply discreteLocal r
    intro n
    have eq (z : Level r n) : k z.val = H n (z.val.1,⟨z.val.2,z.property⟩) := by
      obtain ⟨z,e⟩ := z
      subst n
      rfl
    simp_rw [eq]
    exact (H n).continuous.comp (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _))
  exact ⟨⟨⟨fun z => ((f z.2).1,k z),(f.continuous.comp continuous_snd).fst.prodMk ck⟩,
    fun x => Prod.ext rfl (h₀ _ ⟨x,rfl⟩),
    fun x => Prod.ext ((hf x).1.trans (hg x).1.symm) (h₁ _ ⟨x,rfl⟩)⟩⟩

def widen {M : ℕ} (h : N ≤ M) : Vec N →ₗ[ℂ] Vec M :=
  (LinearMap.pi fun i : Fin M => (LinearMap.proj i.val).comp zeroPad)

lemma widen_pad {M : ℕ} (h : N ≤ M) (v : Vec N) : pad (widen h v) = pad v := by
  funext i
  by_cases hi : i < M
  · simp [pad,hi,widen,zeroPad]
  · simp [pad,hi,show ¬ i < N by omega]

def Emb.widenTo (j : Emb E N) {M : ℕ} (h : N ≤ M) : Emb E M where
  i x := (widen h).comp (j.i x)
  inj x := by
    intro v w e
    apply j.inj
    funext i
    exact (zeroPad_fin _ i).symm.trans ((congrFun e (i.castLE h)).trans (zeroPad_fin _ i))
  cont := (widen h).continuous_of_finiteDimensional.comp j.cont

lemma Displays.widenTo {j : Emb E N} {s : ℕ} {f : C(X,Target U)}
    (hf : Displays U j s f) {M : ℕ} (h : N ≤ M) : Displays U (j.widenTo h) s f := by
  intro x
  obtain ⟨r,w,e,a⟩ := hf x
  exact ⟨r,w,e,a.trans (congrArg Set.range (funext fun v => (widen_pad h (j.i x v)).symm))⟩

lemma independent {M : ℕ} {j : Emb E N} {l : Emb E M} {s : ℕ} {f g : C(X,Target U)}
    (hf : Displays U j s f) (hg : Displays U l s g) : f.Homotopic g :=
  sameDim (hf.widenTo (le_max_left N M)) (hg.widenTo (le_max_right N M))

def Emb.pre {F : PlaneBundle ℂ X} (j : Emb E N) (e : F.Iso E) : Emb F N where
  i x := (j.i x).comp (fiberIso e x).toLinearMap
  inj x := (j.inj x).comp (fiberIso e x).injective
  cont := j.good _ _ ((isoGood e _ _).mp (taut _))

lemma Displays.pre {j : Emb E N} {s : ℕ} {f : C(X,Target U)}
    (hf : Displays U j s f) {F : PlaneBundle ℂ X} (e : F.Iso E) :
    Displays U (j.pre e) s f := by
  intro x
  obtain ⟨r,w,a,b⟩ := hf x
  have h := rank_iso e x
  obtain ⟨v,hv,he⟩ := reindex U h.symm w
  refine ⟨by rw [h]; exact r,v,a.trans hv,?_⟩
  rw [he,b]
  exact (Set.range_comp (f := fiberIso e x) (g := fun z => pad (j.i x z)) |>.trans
    (by rw [(fiberIso e x).surjective.range_eq,Set.image_univ])).symm

def prepend (n : ℕ) : Vec n × Vec 1 →ₗ[ℂ] Vec (n+1) where
  toFun v := Fin.cons (v.2 0) v.1
  map_add' v w := by funext i; cases i using Fin.cases <;> simp
  map_smul' a v := by funext i; cases i using Fin.cases <;> simp

lemma prepend_zero (v : Vec N) (w : Vec 1) : pad (prepend N (v,w)) 0 = w 0 := by
  simp [pad,prepend]

lemma prepend_tail (v : Vec N) (w : Vec 1) :
    (fun i => pad (prepend N (v,w)) (i+1)) = pad v := by
  funext i
  by_cases hi : i < N
  · have h : i+1 < N+1 := by omega
    rw [pad,dif_pos h]
    change (Fin.cons (w 0) v : Vec (N+1)) (Fin.succ (⟨i,hi⟩ : Fin N)) = _
    rw [Fin.cons_succ]
    simp [pad,hi]
  · simp [pad,hi]

abbrev line (X : Type u) [TopologicalSpace X] := PlaneBundle.trivial ℂ X 1

def Emb.step (j : Emb E N) : Emb (E.sum (line X)) (N+1) where
  i x := (prepend N).comp (((j.i x).prodMap (LinearMap.id : Vec 1 →ₗ[ℂ] Vec 1)).comp
    (join E (line X) x).symm.toLinearMap)
  inj x := by
    have hinj : Function.Injective (prepend N) := by
      intro a b e
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simpa [prepend] using congrFun e i.succ
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa [prepend] using congrFun e 0
    exact hinj.comp ((Function.Injective.prodMap (j.inj x) Function.injective_id).comp
      (join E (line X) x).symm.injective)
  cont := by
    let F := E.sum (line X)
    have h := (parts E (line X) _ (proj_cont F) _).mp (taut F)
    exact (prepend N).continuous_of_finiteDimensional.comp
      ((j.good _ _ h.1).prodMk ((trivialGood 1 _ (proj_cont F) _).mp h.2))

lemma Displays.step (ht : ordinaryTower.{u} ℂ U) {j : Emb E N} {s : ℕ}
    {f : C(X,Target U)} (hf : Displays U j s f) : Displays U j.step (s+1) f := by
  intro x
  obtain ⟨r,w,a,b⟩ := hf x
  have h : (E.sum (line X)).rank x = E.rank x + 1 := rank_sum _ _ _
  obtain ⟨v,hv,he⟩ := reindex U h.symm (U.step _ w)
  refine ⟨by rw [h,r]; omega,v,a.trans ((U.compat _ w).symm.trans hv),?_⟩
  rw [he]
  ext z
  change z ∈ (U.step _ w).space ↔ _
  rw [ht.1]
  change (fun i => z (i+1)) ∈ (w.space : Set (ℕ → ℂ)) ↔ _
  rw [b]
  constructor
  · rintro ⟨p,hp⟩
    let d : Vec 1 := fun _ => z 0
    refine ⟨join E (line X) x (p,d),?_⟩
    let e := join E (line X) x
    change pad (prepend N (j.i x (e.symm (e (p,d))).1,(e.symm (e (p,d))).2)) = z
    rw [LinearEquiv.symm_apply_apply]
    funext i
    cases i with
    | zero => exact prepend_zero _ _
    | succ i => exact congrFun ((prepend_tail _ _).trans hp) i
  · rintro ⟨p,rfl⟩
    exact ⟨((join E (line X) x).symm p).1,(prepend_tail _ _).symm⟩

lemma addTriv (ht : ordinaryTower.{u} ℂ U) {j : Emb E N} {s : ℕ}
    {f : C(X,Target U)} (hf : Displays U j s f) (t : ℕ) :
    ∃ M, ∃ l : Emb (E.sum (.trivial ℂ X t)) M, Displays U l (s+t) f := by
  induction t with
  | zero =>
    let e := isoTrans (commIso E (.trivial ℂ X 0)) (unitIso E)
    exact ⟨_,_,hf.pre e⟩
  | succ t ih =>
    obtain ⟨M,l,hl⟩ := ih
    let e := isoTrans (assocIso E (.trivial ℂ X t) (line X))
      (sumIso (isoRefl E) (trivSum X t 1))
    exact ⟨_,_,(hl.step ht).pre (isoSymm e)⟩

lemma homotopic_of_equal [CompactSpace X] [T2Space X] (ht : ordinaryTower.{u} ℂ U)
    {a b : K0 X} {f g : C(X,Target U)} (hf : Represents U a f) (hg : Represents U b g)
    (e : a = b) : f.Homotopic g := by
  obtain ⟨E,s,rfl,N,j,p,hp,H⟩ := hf
  obtain ⟨F,t,rfl,M,l,q,hq,G⟩ := hg
  obtain ⟨r,⟨d⟩⟩ := (BundleGroup.equality E (.trivial ℂ X s) F (.trivial ℂ X t)).mp e
  obtain ⟨_,_,h⟩ := addTriv ht hp t
  obtain ⟨_,_,k⟩ := addTriv ht hq s
  obtain ⟨_,_,h'⟩ := addTriv ht h r
  obtain ⟨_,_,k'⟩ := addTriv ht k r
  rw [Nat.add_comm t s] at k'
  exact H.trans ((independent h' (k'.pre d)).trans G.symm)

lemma Emb.reflects (j : Emb E N) {T : Type u} [TopologicalSpace T] (x : T → X)
    (hx : Continuous x) (a : ∀ t, E.Fiber (x t)) :
    Good E x a ↔ Continuous (fun t => j.i (x t) (a t)) := by
  refine ⟨j.good x a,fun h => ?_⟩
  unfold Good
  let r := E.rank.comp (⟨x,hx⟩ : C(T,X))
  apply discreteLocal r
  intro n
  let y : Level r n → Level E.rank n := fun z => ⟨x z.val,z.property⟩
  refine (level_cont E n y (fun z => a z.val)).mpr ?_
  apply Grassmann.reflects (j.level n)
  · exact (hx.comp continuous_subtype_val).subtype_mk _
  · change Continuous (fun z : Level r n =>
      j.i (x z.val) ((atLevel E n (y z)).symm (atLevel E n (y z) (a z.val))))
    simp only [LinearEquiv.symm_apply_apply]
    exact h.comp continuous_subtype_val

lemma isoRange {F : PlaneBundle ℂ X} (j : Emb E N) (k : Emb F N)
    (h : ∀ x, LinearMap.range (j.i x) = LinearMap.range (k.i x)) : Nonempty (E.Iso F) := by
  let e (x : X) := (LinearEquiv.ofInjective (j.i x) (j.inj x)).trans
    ((LinearEquiv.ofEq _ _ (h x)).trans (LinearEquiv.ofInjective (k.i x) (k.inj x)).symm)
  have eq (x : X) (v : E.Fiber x) : k.i x (e x v) = j.i x v := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (k.i x) (k.inj x)).apply_symm_apply
      ((LinearEquiv.ofEq _ _ (h x)) (LinearEquiv.ofInjective (j.i x) (j.inj x) v)))
  refine ⟨isoOf e ?_⟩
  intro T _ x hx a
  rw [j.reflects x hx,k.reflects x hx]
  simp_rw [eq]

lemma common_plane {r t : ℕ} {w : Plane ℂ r ⊤} {v : Plane ℂ t ⊤}
    (h : r = t) (e : U.inc _ w = U.inc _ v) : w.space = v.space := by
  subst t
  rw [(U.emb _).injective e]

lemma equal_dim {F : PlaneBundle ℂ X} {j : Emb E N} {k : Emb F N}
    {s : ℕ} {f : C(X,Target U)} (hf : Displays U j s f) (hg : Displays U k s f) :
    ofBundle E = ofBundle F := by
  suffices h : ∀ x, LinearMap.range (j.i x) = LinearMap.range (k.i x) from
    BundleK.ofBundle_iso (isoRange j k h).some
  intro x
  obtain ⟨a,w,b,c⟩ := hf x
  obtain ⟨d,v,e,l⟩ := hg x
  have eq := common_plane (by omega : E.rank x = F.rank x) (b.symm.trans e)
  rw [eq,l] at c
  let cut (z : ℕ → ℂ) (i : Fin N) := z i.val
  have aux (A : Type) (g : A → Vec N) :
      cut '' (Set.range fun a => pad (g a)) = Set.range g := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun a => funext fun i => zeroPad_fin (g a) i)
  have he := congrArg (Set.image cut) c
  exact SetLike.coe_injective ((aux _ (j.i x)).symm.trans (he.symm.trans (aux _ (k.i x))))

lemma diff_add (E : PlaneBundle ℂ X) (s t : ℕ) :
    diff (E.sum (.trivial ℂ X t)) (s+t) = diff E s := by
  have k (A B : PlaneBundle ℂ X) : ofBundle (A.sum B) = ofBundle A + ofBundle B :=
    BundleK.ofBundle_sum _ _
  have e : ofBundle ((PlaneBundle.trivial ℂ X s).sum (.trivial ℂ X t)) =
      ofBundle (.trivial ℂ X (s+t)) := BundleK.ofBundle_iso (trivSum X s t)
  unfold diff
  rw [← e,k,k]
  abel

lemma equal_display (ht : ordinaryTower.{u} ℂ U) {F : PlaneBundle ℂ X}
    {M s t : ℕ} {j : Emb E N} {k : Emb F M} {f : C(X,Target U)}
    (hf : Displays U j s f) (hg : Displays U k t f) : diff E s = diff F t := by
  obtain ⟨n,_,h⟩ := addTriv ht hf t
  obtain ⟨m,_,l⟩ := addTriv ht hg s
  rw [← diff_add E s t,← diff_add F t s, Nat.add_comm t s]
  rw [Nat.add_comm t s] at l
  unfold diff
  rw [equal_dim (h.widenTo (le_max_left n m)) (l.widenTo (le_max_right n m))]

def Realized (U : Tower) (f : C(X,Target U)) : Prop :=
  ∃ (E : PlaneBundle ℂ X) (s N : ℕ) (j : Emb E N), Displays U j s f

lemma equal_of_cylinder [CompactSpace X] [T2Space X] (ht : ordinaryTower.{u} ℂ U)
    (cyl : ∀ H : C(X × I,Target U), Realized U H)
    {a b : K0 X} {f g : C(X,Target U)} (hf : Represents U a f) (hg : Represents U b g)
    (e : f.Homotopic g) : a = b := by
  obtain ⟨E,s,rfl,N,j,p,hp,H⟩ := hf
  obtain ⟨F,t,rfl,M,l,q,hq,G⟩ := hg
  obtain ⟨D⟩ := H.symm.trans (e.trans G)
  let A : C(X × I,Target U) := ⟨fun z => D (z.2,z.1),D.continuous.comp continuous_swap⟩
  obtain ⟨B,r,k,i,hi⟩ := cyl A
  let y (u : I) : C(X,X × I) := ⟨fun x => (x,u),continuous_id.prodMk continuous_const⟩
  have h₀ : Displays U (i.pull (y 0)) r p := by
    intro x
    rw [← D.apply_zero x]
    exact hi (x,0)
  have h₁ : Displays U (i.pull (y 1)) r q := by
    intro x
    rw [← D.apply_one x]
    exact hi (x,1)
  rw [equal_display ht hp h₀,equal_display ht hq h₁]
  exact congrArg (· - ofBundle (.trivial ℂ X r)) (ends B (ContinuousMap.id _))

lemma rank_stage (ht : ordinaryTower.{u} ℂ U) [CompactSpace X] (f : C(X,Target U)) :
    ∃ (s : ℕ) (r : C(X,ℕ)), (∀ x, (f x).1 = (r x : ℤ) - s) ∧
      (∀ x, 1 ≤ r x) ∧ ∀ x, (f x).2 ∈ Set.range (U.inc (r x)) := by
  obtain ⟨m,g,hg⟩ := ht.2.2 X (ContinuousMap.snd.comp f)
  have hfin := (isCompact_range (continuous_fst.comp f.continuous)).finite_of_discrete
  obtain ⟨b,hb⟩ := hfin.bddBelow
  let s := m + 1 + b.natAbs
  let r : C(X,ℕ) := ⟨fun x => ((f x).1 + s).toNat,
    (continuous_of_discreteTopology (f := fun k : ℤ => (k+s).toNat)).comp
      (continuous_fst.comp f.continuous)⟩
  have bound (x : X) : (f x).1 = (r x : ℤ) - s ∧ m+1 ≤ r x := by
    have h : b ≤ (f x).1 := hb (Set.mem_range_self x)
    dsimp [r,s]
    omega
  refine ⟨s,r,fun x => (bound x).1,fun x => le_trans (by omega) (bound x).2,fun x => ?_⟩
  have h : m ≤ r x := by have := (bound x).2; omega
  suffices H : ∀ k ≥ m, (f x).2 ∈ Set.range (U.inc k) from H _ h
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨g x,hg x⟩
  | succ k _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨U.step k w,(U.compat k w).trans hw⟩

def cut (N : ℕ) : (ℕ → ℂ) →ₗ[ℂ] Vec N := LinearMap.pi fun i : Fin N => LinearMap.proj i.val

lemma cut_pad {m : ℕ} (h : m ≤ N) {z : ℕ → ℂ} (hz : z ∈ Schubert.flag ℂ m) :
    pad (cut N z) = z := by
  funext i
  by_cases hi : i < N
  · simp [pad,hi,cut]
  · simp [pad,hi,hz i (by omega)]

lemma cut_inj {m n : ℕ} (h : m ≤ N) (a : Stiefel ℂ n ↑m) :
    Function.Injective ((cut N).comp a.eval) := by
  intro x y e
  exact a.inj ((cut_pad h (Schubert.supported a x)).symm.trans
    ((congrArg pad e).trans (cut_pad h (Schubert.supported a y))))

lemma cut_rank {m n : ℕ} (h : m ≤ N) (w : Plane ℂ n ↑m) :
    Module.finrank ℂ (w.space.map (cut N)) = n := by
  obtain ⟨a,e⟩ := w.represented
  rw [← e,← LinearMap.range_comp,LinearMap.finrank_range_of_inj (cut_inj h a)]
  simp [Frames.Std]

lemma columns_basis {m n : ℕ} (h : m ≤ N) (a : Stiefel ℂ n ↑m) :
    LinearIndependent ℂ (fun i => cut N (columns a i)) ∧
    Submodule.span ℂ (Set.range fun i => cut N (columns a i)) =
      (spanMap a).space.map (cut N) := by
  let L := (cut N).comp a.eval
  have eq : (fun i => cut N (columns a i)) = L ∘ Pi.basisFun ℂ (Fin n) := by
    funext i
    simp [L,columns]
  rw [eq]
  refine ⟨(Pi.basisFun ℂ (Fin n)).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr
    (cut_inj h a)),?_⟩
  rw [Set.range_comp,← Submodule.map_span,Module.Basis.span_eq,Submodule.map_top,
    LinearMap.range_comp]
  rfl

lemma stages [CompactSpace X] (r : C(X,ℕ)) (f : C(X,Target U))
    (h : ∀ x, (f x).2 ∈ Set.range (U.inc (r x))) :
    ∃ (m : ℕ → ℕ) (w : ∀ n, C(Level r n, Plane ℂ n ↑(m n))),
      ∀ n (x : Level r n), (f x.val).2 = U.inc n (extendPlane le_top (w n x)) := by
  have each (n : ℕ) : ∃ m : ℕ, ∃ w : C(Level r n, Plane ℂ n ↑m),
      ∀ x, (f x.val).2 = U.inc n (extendPlane le_top (w x)) := by
    haveI : CompactSpace (Level r n) :=
      isCompact_iff_compactSpace.mp (isClosed_eq r.continuous (continuous_const (y := n))).isCompact
    choose g hg using fun x : Level r n =>
      (show (f x.val).2 ∈ Set.range (U.inc n) by obtain ⟨x,e⟩ := x; subst n; exact h x)
    have cg : Continuous g := (U.emb n).continuous_iff.mpr
      ((f.continuous.comp continuous_subtype_val).snd.congr fun x => (hg x).symm)
    obtain ⟨m,w,hw⟩ := Grassmann.reduction.1 ℂ n (Level r n) ⟨g,cg⟩
    exact ⟨m,w,fun x => (hg x).symm.trans (congrArg _ (hw x).symm)⟩
  choose m w hw using each
  exact ⟨m,w,hw⟩

open JointTopology in
lemma subbundle (r : C(X,ℕ)) (m : ℕ → ℕ) (w : ∀ n, C(Level r n,Plane ℂ n ↑(m n)))
    (h : ∀ x, m (r x) ≤ N) (pos : ∀ x, 1 ≤ r x) :
    Projection.Subbundle (VBundle.trivial ℂ X N)
      (fun x => (w (r x) ⟨x,rfl⟩).space.map (cut N)) := by
  classical
  intro x
  let n := r x
  have num := ((Charts.minors ℂ n (pos x)).1 (m n)).2.2.2
  obtain ⟨i,hi⟩ := num.2.1 (w n ⟨x,rfl⟩)
  obtain ⟨a,ha⟩ := Charts.span_section ((Charts.principal ℂ n (pos x)).1 (m n)) i
  let V := (w n) ⁻¹' Charts.domain i
  have vo : IsOpen V := (num.1 i).preimage (w n).continuous
  let y : V → X := fun z => z.val.val
  have yo : Topology.IsOpenEmbedding y :=
    (IsOpen.isOpenEmbedding_subtypeVal ((isOpen_discrete ({n} : Set ℕ)).preimage r.continuous)).comp
      vo.isOpenEmbedding_subtypeVal
  let b (z : V) := a ⟨w n z.val,z.property⟩
  have cb : Continuous b := a.continuous.comp
    (((w n).continuous.comp continuous_subtype_val).subtype_mk _)
  let s (j : Fin n) (z : V) := cut N (columns (b z) j)
  have cs (j : Fin n) : Continuous (s j) := by
    have c : Continuous (columns : Stiefel ℂ n ↑(m n) → _) := continuous_induced_dom
    exact continuous_pi fun k => (continuous_apply k.val).comp ((continuous_apply j).comp (c.comp cb))
  let t (j : Fin n) := Function.extend y (s j) (fun _ => 0)
  have et (j : Fin n) (z : V) : t j (y z) = s j z := yo.injective.extend_apply _ _ _
  refine ⟨Set.range y,n,t,yo.isOpen_range,⟨⟨⟨x,rfl⟩,hi⟩,rfl⟩,?_,?_⟩
  · intro j
    have ct : ContinuousOn (t j) (Set.range y) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let e := yo.toIsEmbedding.toHomeomorph
      refine ((cs j).comp e.symm.continuous).congr ?_
      intro z
      obtain ⟨p,rfl⟩ := e.surjective z
      rw [Function.comp_apply,e.symm_apply_apply]
      exact (et j p).symm
    exact ((Bundle.Trivial.homeomorphProd X (Vec N)).symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk ct))
  · rintro _ ⟨z,rfl⟩
    have hw (k : ℕ) (p : Level r k) :
        (w (r p.val) ⟨p.val,rfl⟩).space = (w k p).space := by
      obtain ⟨p,hp⟩ := p
      subst k
      rfl
    have eq : (w (r (y z)) ⟨y z,rfl⟩).space = (spanMap (b z)).space :=
      (hw n z.val).trans (congrArg Plane.space (ha ⟨w n z.val,z.property⟩).symm)
    simp_rw [et,eq]
    exact columns_basis (h x) (b z)

open KernelBundle in
lemma realized [CompactSpace X] (ht : ordinaryTower.{u} ℂ U) (f : C(X,Target U)) :
    Realized U f := by
  obtain ⟨s,r,hr,pos,h⟩ := rank_stage ht f
  obtain ⟨m,w,hw⟩ := stages r f h
  obtain ⟨N,hN⟩ := ((isCompact_range
    ((continuous_of_discreteTopology (f := m)).comp r.continuous)).finite_of_discrete).bddAbove
  have bound (x : X) : m (r x) ≤ N := hN (Set.mem_range_self x)
  let S (x : X) := (w (r x) ⟨x,rfl⟩).space.map (cut N)
  have exists_frame (n : ℕ) (x : Level r n) : Nonempty (Frame S x.val n) := by
    obtain ⟨x,hx⟩ := x
    subst n
    have a := frames S (subbundle r m w bound pos) x
    rw [show Module.finrank ℂ (S x) = r x from cut_rank (bound x) _] at a
    exact a
  let A := fun n x => (exists_frame n x).some
  let B := bundle S r A
  let j : Emb B N := ⟨inc S r A,
    fun x => Function.LeftInverse.injective ((A _ ⟨x,rfl⟩).left _ (A _ ⟨x,rfl⟩).mem),
    (incGood S r A _ (proj_cont B) _).mp (taut B)⟩
  refine ⟨B,s,N,j,fun x => ⟨hr x,extendPlane le_top (w (r x) ⟨x,rfl⟩),hw (r x) ⟨x,rfl⟩,?_⟩⟩
  have ran : LinearMap.range (j.i x) = S x := (A _ ⟨x,rfl⟩).ran _ (A _ ⟨x,rfl⟩).mem
  let v := w (r x) ⟨x,rfl⟩
  have back (z : ℕ → ℂ) (hz : z ∈ v.space) : pad (cut N z) = z :=
    cut_pad (bound x) (Schubert.finite_supported v hz)
  change (v.space : Set (ℕ → ℂ)) = Set.range (pad ∘ j.i x)
  rw [Set.range_comp]
  change _ = pad '' (LinearMap.range (j.i x) : Set (Vec N))
  rw [ran]
  ext z
  constructor
  · intro hz
    exact ⟨cut N z,⟨z,hz,rfl⟩,back z hz⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [back y hy]

theorem classification [CompactSpace X] [T2Space X] (ht : ordinaryTower.{u} ℂ U) :
    Classification U X := by
  refine ⟨exists_rep U,?_,fun _ _ _ _ hf hg =>
    ⟨homotopic_of_equal ht hf hg,equal_of_cylinder ht (realized ht) hf hg⟩,
    fun _ _ => rank_rep,addition U,fun _ _ _ _ _ h p hp _ _ hf => natural h p hp hf⟩
  intro f
  obtain ⟨E,s,N,j,h⟩ := realized ht f
  exact ⟨diff E s,E,s,rfl,N,j,f,h,.refl _⟩

open P202.Cellular in
lemma extendAt [T2Space X] {x : X} (hx : Vertex x) (f : C(X,Y)) (p : C(I,Y))
    (hp : p 0 = f x) :
    ∃ g : C(X,Y), ∃ H : f.Homotopy g, ∀ t, H (t,x) = p t := by
  obtain ⟨c,_,e,he⟩ := hx
  letI : CWStructure X := c
  let A : Subcomplex X := {
    cells := fun n => {d | openCell X n d = {x}}
    contains_closures := by
      intro n d hd
      have h : openCell X n d = {x} := hd
      rw [h,isClosed_singleton.closure_eq]
      intro y hy
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨d,hd⟩,by change y ∈ openCell X n d; rwa [h]⟩⟩ }
  have eq (a : A) : a.val = x := by
    obtain ⟨n,ha⟩ := Set.mem_iUnion.mp a.property
    obtain ⟨d,h⟩ := Set.mem_iUnion.mp ha
    exact (show a.val ∈ ({x} : Set X) from (show openCell X n d.val = {x} from d.property) ▸ h)
  have hxA : x ∈ A.carrier := by
    have h : openCell X 0 e = {x} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨he,?_⟩
      rintro _ ⟨a,rfl⟩
      obtain ⟨b,hb⟩ := he
      exact (congrArg _ (Subsingleton.elim a b)).trans hb
    exact Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨⟨e,h⟩,he⟩⟩
  obtain ⟨g,H,h⟩ := P202.Topology.cwHomotopyExtension X Y A f
    (ContinuousMap.const _ (p 1)) ⟨p.comp ContinuousMap.fst,
      fun a => hp.trans (congrArg f (eq a).symm),fun _ => rfl⟩
  exact ⟨g,H,fun t => h t ⟨x,hxA⟩⟩

lemma rel_of_free [T2Space X] [SimplyConnectedSpace Y] {x : X} (hx : Vertex x)
    {f g : C(X,Y)} (e : f x = g x) (h : f.Homotopic g) : f.HomotopicRel g {x} := by
  obtain ⟨H⟩ := h
  let P : C(X,C(I,Y)) := ContinuousMap.curry
    (⟨fun z => H (z.2,z.1),H.continuous.comp continuous_swap⟩ : C(X × I,Y))
  let p : Path (f x) (f x) := ⟨P x,H.apply_zero x,(H.apply_one x).trans e.symm⟩
  obtain ⟨D⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (f x))
  let K : C(I,C(I,Y)) := ContinuousMap.curry (⟨D,D.continuous⟩ : C(I × I,Y))
  obtain ⟨Q,L,hl⟩ := extendAt hx P K (ContinuousMap.ext fun t => D.apply_zero t)
  have eq (t s : I) : L (t,x) s = D (t,s) := congrArg (fun a : C(I,Y) => a s) (hl t)
  have endpt (t : I) : Q x t = f x := by
    rw [← L.apply_one,eq]
    exact D.apply_one t
  let R (t : I) : C(X,Y) := ⟨fun y => Q y t,Q.continuous.eval continuous_const⟩
  have left : f.HomotopicRel (R 0) {x} := by
    refine ⟨⟨⟨⟨fun z => L z 0,L.continuous.eval continuous_const⟩,?_,?_⟩,?_⟩⟩
    · intro y
      exact (congrArg (fun a : C(I,Y) => a 0) (L.apply_zero y)).trans (H.apply_zero y)
    · exact fun y => congrArg (fun a : C(I,Y) => a 0) (L.apply_one y)
    · rintro t _ rfl
      exact (eq t 0).trans (Path.Homotopy.source D t)
  have right : g.HomotopicRel (R 1) {x} := by
    refine ⟨⟨⟨⟨fun z => L z 1,L.continuous.eval continuous_const⟩,?_,?_⟩,?_⟩⟩
    · intro y
      exact (congrArg (fun a : C(I,Y) => a 1) (L.apply_zero y)).trans (H.apply_one y)
    · exact fun y => congrArg (fun a : C(I,Y) => a 1) (L.apply_one y)
    · rintro t _ rfl
      exact (eq t 1).trans ((Path.Homotopy.target D t).trans e)
  refine left.trans (ContinuousMap.HomotopicRel.trans ?_ right.symm)
  refine ⟨⟨⟨⟨fun z => Q z.2 z.1,(Q.continuous.comp continuous_snd).eval continuous_fst⟩,
    fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
  rintro t _ rfl
  exact (endpt t).trans (endpt 0).symm

theorem based_classification [CompactSpace X] [T2Space X] (ht : ordinaryTower.{u} ℂ U)
    (x : X) (hx : Vertex x) (w : Plane ℂ 0 ⊤) : Based U x w := by
  letI : SimplyConnectedSpace U.space := Grassmann.connected.2.2 U ht
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨f,hf⟩ := exists_rep U a.val
    have h0 := (rank_rep hf x).trans ((eval_zero x a.val).mp a.property)
    let p := PathConnectedSpace.somePath (f x).2 (U.inc 0 w)
    let q : C(I,Target U) := ⟨fun t => (0,p t),continuous_const.prodMk p.continuous⟩
    obtain ⟨g,H,hg⟩ := extendAt hx f q (Prod.ext h0.symm p.source)
    refine ⟨g,(H.apply_one x).symm.trans ((hg 1).trans (Prod.ext rfl p.target)),?_⟩
    obtain ⟨E,s,e,N,j,l,hl,K⟩ := hf
    exact ⟨E,s,e,N,j,l,hl,(ContinuousMap.Homotopic.symm ⟨H⟩).trans K⟩
  · intro f hf
    obtain ⟨a,h⟩ := (classification ht (X := X)).2.1 f
    exact ⟨⟨a,(eval_zero x a).mpr ((rank_rep h x).symm.trans (congrArg Prod.fst hf))⟩,h⟩
  · intro a b f g hf hg ha hb
    have iff := (classification ht (X := X)).2.2.1 _ _ _ _ ha hb
    refine ⟨fun e => ?_,fun h => Subtype.ext (iff.mpr h.homotopic)⟩
    subst b
    have r (y : X) : (f y).1 = (g y).1 := (rank_rep ha y).trans (rank_rep hb y).symm
    let π : C(Target U,U.space) := ContinuousMap.snd
    obtain ⟨H⟩ := rel_of_free hx (f := π.comp f) (g := π.comp g)
      (congrArg Prod.snd (hf.trans hg.symm))
      ((ContinuousMap.Homotopic.refl π).comp (iff.mp rfl))
    refine ⟨⟨⟨⟨fun z => ((f z.2).1,H z),
      (f.continuous.comp continuous_snd).fst.prodMk H.continuous⟩,
      fun y => Prod.ext rfl (H.apply_zero y),fun y => Prod.ext (r y) (H.apply_one y)⟩,?_⟩⟩
    exact fun t _ hy => Prod.ext rfl (H.eq_fst t hy)

theorem representation : representationType.{u} := by
  obtain ⟨U,ht⟩ := Grassmann.stable.{u}.1 ℂ
  let w : Plane ℂ 0 ⊤ := spanMap (Schubert.standardFrame ℂ le_top)
  exact ⟨U,w,ht,fun _ _ _ _ _ => ⟨classification ht,fun x hx => based_classification ht x hx w⟩⟩

end IndexGeometry.TOP05.StableGrass
