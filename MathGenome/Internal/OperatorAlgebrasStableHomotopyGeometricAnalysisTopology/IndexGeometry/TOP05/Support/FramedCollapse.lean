import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import Mathlib.Order.Interval.Set.IsoIoo
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_1
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.Geometry.Manifold.SmoothApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedCollapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.NormalTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FramedSlabSlices
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FramedSlabTransport
noncomputable section
open Set Topology
namespace IndexGeometry.TOP05.FramedCollapse
open scoped OnePoint unitInterval
open BordismSpec Result41Spec FramedCollapseSpec

variable {d k l n : ℕ}

def pair : S d × S l → S (d+l)
  | (none, _) => ∞
  | (some _, none) => ∞
  | (some x, some y) => ↑(Fin.append x y)

def split (v : V (d+l)) : S d × S l :=
  let p := (Fin.appendHomeomorph d l).symm v
  (↑p.1, ↑p.2)

lemma split_open : IsOpenEmbedding (split (d := d) (l := l)) :=
  (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).comp
    (Fin.appendHomeomorph d l).symm.isOpenEmbedding

lemma pair_preimage {U : Set (S (d+l))} (h : ∞ ∉ U) :
    pair (d := d) (l := l) ⁻¹' U = split '' ((↑) ⁻¹' U : Set (V (d+l))) := by
  ext ⟨a,b⟩
  constructor
  · intro hp
    cases a with
    | none => exact (h hp).elim
    | some x =>
      cases b with
      | none => exact (h hp).elim
      | some y =>
        refine ⟨Fin.append x y, hp, ?_⟩
        unfold split
        rw [show Fin.append x y = Fin.appendHomeomorph d l (x,y) from rfl,
          Homeomorph.symm_apply_apply]
        rfl
  · rintro ⟨v,hv,e⟩
    change pair (a,b) ∈ U
    rw [← e]
    change (↑(Fin.appendHomeomorph d l ((Fin.appendHomeomorph d l).symm v)) : S (d+l)) ∈ U
    rwa [Homeomorph.apply_symm_apply]

theorem pair_continuous : Continuous (pair (d := d) (l := l)) := by
  apply continuous_def.mpr
  intro U hU
  obtain ⟨hc,ho⟩ := OnePoint.isOpen_def.mp hU
  by_cases h : ∞ ∈ U
  · apply isClosed_compl_iff.mp
    rw [← preimage_compl, pair_preimage (not_not.mpr h)]
    exact ((hc h).image split_open.continuous).isClosed
  · rw [pair_preimage h]
    exact split_open.isOpenMap _ ho

theorem pair_quotient : IsQuotientMap (pair (d := d) (l := l)) := by
  apply pair_continuous.isClosedMap.isQuotientMap pair_continuous
  intro z
  cases z with
  | none => exact ⟨(∞,∞),rfl⟩
  | some v =>
    refine ⟨split v, ?_⟩
    exact congrArg (fun w : V (d+l) => (↑w : S (d+l)))
      ((Fin.appendHomeomorph d l).apply_symm_apply v)

def liftMap (f : Rep d k) (l : ℕ) (z : S (d+l)) : S (k+l) :=
  z.elim ∞ fun v => pair (f.map (split (d := d) (l := l) v).1,
    (split (d := d) (l := l) v).2)

lemma lift_pair (f : Rep d k) (p : S d × S l) :
    liftMap f l (pair p) = pair (f.map p.1,p.2) := by
  rcases p with ⟨a,b⟩
  cases a with
  | none =>
    change (∞ : S (k+l)) = pair (f.map ∞,b)
    rw [f.based]
    rfl
  | some x =>
    cases b with
    | none =>
      change (∞ : S (k+l)) = pair (f.map ↑x,∞)
      cases f.map ↑x <;> rfl
    | some y =>
      have hs : split (d := d) (l := l) (Fin.append x y) = (↑x,↑y) := by
        unfold split
        rw [show Fin.append x y = Fin.appendHomeomorph d l (x,y) from rfl,
          Homeomorph.symm_apply_apply]
      change pair (f.map (split (d := d) (l := l) (Fin.append x y)).1,
        (split (d := d) (l := l) (Fin.append x y)).2) = _
      rw [hs]
      rfl

def suspend (f : Rep d k) (l : ℕ) : Rep (d+l) (k+l) where
  map := ⟨liftMap f l, by
    apply (pair_quotient (d := d) (l := l)).continuous_iff.mpr
    rw [show liftMap f l ∘ pair (d := d) (l := l) =
      pair ∘ Prod.map f.map id from funext (lift_pair f)]
    exact pair_continuous.comp (f.map.continuous.prodMap continuous_id)⟩
  based := rfl

theorem suspend_spec (f : Rep d k) (l : ℕ) : Susp f (suspend f l) := by
  intro x y
  refine (lift_pair f (↑x,(↑y : S l))).trans ?_
  change pair (f.map ↑x,(↑y : S l)) = _
  cases f.map ↑x <;> rfl

theorem stable_suspend (f : Rep d k) (h : d = n+k) (l : ℕ) :
    stable h f = stable (show d+l = n+(k+l) by omega) (suspend f l) :=
  Quot.sound (.susp h (suspend_spec f l))

theorem suspend_zero (f : Rep d k) (x : V d) (y : V l) :
    (suspend f l).map ↑(Fin.append x y) = ↑(0 : V (k+l)) ↔
      f.map ↑x = ↑(0 : V k) ∧ y = 0 := by
  rw [suspend_spec f l x y]
  cases f.map ↑x with
  | none => exact iff_of_false (OnePoint.infty_ne_coe _) (fun h => OnePoint.infty_ne_coe _ h.1)
  | some v =>
    have e : (0 : V (k+l)) = Fin.appendHomeomorph k l ((0,0) : V k × V l) := by
      ext i
      change 0 = Fin.append (0 : V k) (0 : V l) i
      refine Fin.addCases ?_ ?_ i <;> simp
    rw [e]
    change (↑(Fin.appendHomeomorph k l (v,y)) : S (k+l)) = _ ↔
      (↑v : S k) = _ ∧ _
    rw [OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, (Fin.appendHomeomorph k l).injective.eq_iff]
    simp

def join (d l : ℕ) : (V d × V l) ≃L[ℝ] V (d+l) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := Fin.appendEquiv d l
    map_add' := by
      intro a b
      ext i
      change Fin.append (a.1+b.1) (a.2+b.2) i =
        Fin.append a.1 a.2 i + Fin.append b.1 b.2 i
      refine Fin.addCases ?_ ?_ i <;> simp
    map_smul' := by
      intro r a
      ext i
      change Fin.append (r • a.1) (r • a.2) i = r * Fin.append a.1 a.2 i
      refine Fin.addCases ?_ ?_ i <;> simp }

def extend (g : V d → V k) (l : ℕ) (z : V (d+l)) : V (k+l) :=
  join k l (g ((join d l).symm z).1, ((join d l).symm z).2)

lemma extend_germ (f : Rep d k) (g : V d → V k) (x : V d) (y : V l)
    (he : ∀ᶠ a : V d in 𝓝 x, f.map ↑a = ↑(g a)) :
    ∀ᶠ z : V (d+l) in 𝓝 (join d l (x,y)), (suspend f l).map ↑z = ↑(extend g l z) := by
  have h : Filter.Tendsto (fun z => ((join d l).symm z).1) (𝓝 (join d l (x,y))) (𝓝 x) := by
    simpa [ContinuousAt, Function.comp_def] using (continuous_fst.comp (join d l).symm.continuous).continuousAt
      (x := join d l (x,y))
  filter_upwards [h.eventually he] with z hz
  obtain ⟨⟨a,b⟩,rfl⟩ := (join d l).surjective z
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hz
  unfold extend
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change (suspend f l).map ↑(Fin.append a b) = _
  rw [suspend_spec f l a b, hz]
  rfl

lemma extend_smooth {g : V d → V k} {x : V d} (y : V l) (hg : SmoothNear g x) :
    SmoothNear (extend g l) (join d l (x,y)) := by
  obtain ⟨U,ho,hx,hg⟩ := hg
  refine ⟨(fun z => ((join d l).symm z).1) ⁻¹' U,
    ho.preimage (continuous_fst.comp (join d l).symm.continuous), by simpa, ?_⟩
  exact (join k l).contDiff.comp_contDiffOn
    ((hg.comp (contDiff_fst.comp (join d l).symm.contDiff).contDiffOn
      (mapsTo_preimage _ _)).prodMk
        (contDiff_snd.comp (join d l).symm.contDiff).contDiffOn)

lemma extend_deriv {g : V d → V k} {x : V d} (y : V l) (hg : SmoothNear g x)
    (v : V d) (w : V l) :
    fderiv ℝ (extend g l) (join d l (x,y)) (join d l (v,w)) =
      join k l (fderiv ℝ g x v,w) := by
  obtain ⟨U,ho,hx,hg⟩ := hg
  have hd := ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  let p := join d l (x,y)
  have ha := (join d l).symm.hasFDerivAt (x := p)
  have hb := (ContinuousLinearMap.fst ℝ (V d) (V l)).hasFDerivAt.comp p ha
  have hc := (ContinuousLinearMap.snd ℝ (V d) (V l)).hasFDerivAt.comp p ha
  have hd' : HasFDerivAt g (fderiv ℝ g x)
      ((ContinuousLinearMap.fst ℝ (V d) (V l) ∘ (join d l).symm) p) := by
    simpa [p] using hd
  have hh := (join k l).hasFDerivAt.comp p ((hd'.comp p hb).prodMk hc)
  change fderiv ℝ _ p _ = _
  unfold extend
  erw [hh.fderiv]
  simp

theorem suspend_regular {f : Rep d k} (hf : Regular f) (l : ℕ) :
    Regular (suspend f l) := by
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := (join d l).surjective z
  obtain ⟨g,he,hg,hs⟩ := hf x ((suspend_zero f x y).mp hz).1
  refine ⟨extend g l, extend_germ f g x y he, extend_smooth y hg, ?_⟩
  intro b
  obtain ⟨⟨a,w⟩,rfl⟩ := (join k l).surjective b
  obtain ⟨v,rfl⟩ := hs a
  exact ⟨join d l (v,w), extend_deriv y hg v w⟩

lemma susp_unique {f : Rep d k} {g : Rep (d+l) (k+l)} (h : Susp f g) :
    g = suspend f l := by
  have hm : g.map = (suspend f l).map := by
    ext z
    cases z with
    | none => exact g.based.trans (suspend f l).based.symm
    | some v =>
      obtain ⟨⟨x,y⟩,rfl⟩ := (join d l).surjective v
      exact (h x y).trans (suspend_spec f l x y).symm
  cases g
  cases hs : suspend f l
  rw [hs] at hm
  congr

theorem suspend_path {f g : Rep d k} (h : f.map.HomotopicRel g.map {∞}) (l : ℕ) :
    (suspend f l).map.HomotopicRel (suspend g l).map {∞} := by
  obtain ⟨H⟩ := h
  let a : I → Rep d k := fun t =>
    ⟨⟨fun x => H (t,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H.eq_fst t (mem_singleton _)).trans f.based⟩
  let q : I × S d × S l → I × S (d+l) := Prod.map id pair
  have cq : Continuous q := continuous_id.prodMap pair_continuous
  have hq : IsQuotientMap q := cq.isClosedMap.isQuotientMap cq
    (Function.surjective_id.prodMap pair_quotient.surjective)
  let K : I × S (d+l) → S (k+l) := fun p => liftMap (a p.1) l p.2
  have ck : Continuous K := by
    apply hq.continuous_iff.mpr
    have e : K ∘ q = fun p => pair (H (p.1,p.2.1),p.2.2) :=
      funext fun p => lift_pair (a p.1) p.2
    rw [e]
    exact pair_continuous.comp
      ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  refine ⟨{ toFun := K, continuous_toFun := ck, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    change liftMap (a 0) l z = liftMap f l z
    cases z with
    | none => rfl
    | some v =>
      obtain ⟨⟨x,y⟩,rfl⟩ := (join d l).surjective v
      exact (lift_pair (a 0) (↑x,(↑y : S l))).trans
        ((congrArg (fun w => pair (w,(↑y : S l))) (H.apply_zero ↑x)).trans
          (lift_pair f (↑x,(↑y : S l))).symm)
  · intro z
    change liftMap (a 1) l z = liftMap g l z
    cases z with
    | none => rfl
    | some v =>
      obtain ⟨⟨x,y⟩,rfl⟩ := (join d l).surjective v
      exact (lift_pair (a 1) (↑x,(↑y : S l))).trans
        ((congrArg (fun w => pair (w,(↑y : S l))) (H.apply_one ↑x)).trans
          (lift_pair g (↑x,(↑y : S l))).symm)
  · rintro t x rfl
    rfl

theorem relative_bordism (hr : relativeLaw) {f g : Rep d k} {A B : F n}
    (hf : Regular f) (hg : Regular g) (ha : Extracts f A) (hb : Extracts g B)
    (h : f.map.HomotopicRel g.map {∞}) :
    ∃ T : Trace .framed n Unit, Collar T A 0 ∧ Collar T B 1 := by
  obtain ⟨H⟩ := h
  obtain ⟨_,_,_,_,T,_,h₀,h₁⟩ := hr n d k f g A B hf hg ha hb
    H.toHomotopy.toContinuousMap
    ⟨fun t => (H.eq_fst t (mem_singleton _)).trans f.based, H.apply_zero, H.apply_one⟩
  exact ⟨T,h₀,h₁⟩

def RepresentsZero (s : Stage n) (A : F n) : Prop :=
  ∃ g : Rep s.d s.k, s.rep.map.HomotopicRel g.map {∞} ∧ Regular g ∧ Extracts g A

lemma same_zero (hr : relativeLaw) (s : Stage n) {A B : F n}
    (ha : RepresentsZero s A) (hb : RepresentsZero s B) : cls A = cls B := by
  obtain ⟨f,hf,rf,af⟩ := ha
  obtain ⟨g,hg,rg,bg⟩ := hb
  obtain ⟨T,ta,tb⟩ := relative_bordism hr rf rg af bg (hf.symm.trans hg)
  exact Quot.sound (show Bordant A B from ⟨⟨T,A,B,.refl A,.refl B,ta,tb⟩⟩)

theorem zero_descent (hr : relativeLaw)
    (approx : ∀ d k (f : Rep d k), ∃ g : Rep d k, f.map.HomotopicRel g.map {∞} ∧ Regular g)
    (extract : ∀ n d k, d = n+k → ∀ f : Rep d k, Regular f → ∃ A : F n, Extracts f A)
    (add : ∀ n d k l (f : Rep d k) (A : F n), Regular f → Extracts f A →
      ∃ B : F n, Stabilizes A B ∧ Extracts (suspend f l) B) :
    zeroLaw := by
  intro n
  have ex (s : Stage n) : ∃ A : F n, RepresentsZero s A := by
    obtain ⟨g,h,r⟩ := approx _ _ s.rep
    obtain ⟨A,ha⟩ := extract n _ _ s.size g r
    exact ⟨A,g,h,r,ha⟩
  choose A hA using ex
  have respects (s t : Stage n) (h : Step n s t) : cls (A s) = cls (A t) := by
    cases h with
    | @path d k h f g p =>
      apply same_zero hr _ (hA ⟨d,k,h,f⟩)
      obtain ⟨u,hu,ru,eu⟩ := hA ⟨d,k,h,g⟩
      exact ⟨u,p.trans hu,ru,eu⟩
    | @susp d k l h f g p =>
      obtain ⟨u,hu,ru,eu⟩ := hA ⟨d,k,h,f⟩
      obtain ⟨B,ab,eb⟩ := add n d k l u _ ru eu
      have rb := suspend_regular ru l
      obtain ⟨T,ta,tb⟩ := relative_bordism hr rb rb eb eb (.refl _)
      refine Eq.trans (b := cls B) ?_ ?_
      · exact Quot.sound (show Bordant _ B from ⟨⟨T,B,B,.add ab,.refl B,ta,tb⟩⟩)
      · apply same_zero hr _ _ (hA ⟨d+l,k+l,by omega,g⟩)
        refine ⟨suspend u l,?_,rb,eb⟩
        exact (susp_unique p).symm ▸ suspend_path hu l
  refine ⟨Quot.lift (fun s => cls (A s)) respects, ?_⟩
  intro d k h f
  refine ⟨approx _ _ f, fun rf => ⟨extract n d k h f rf, ?_⟩⟩
  intro B eb
  exact same_zero hr _ (hA ⟨d,k,h,f⟩) ⟨f,.refl _,rf,eb⟩

lemma resize_cancel {a b c : ℕ} (h : a = b) (i : b = c) (x : V a) :
    resize i (resize h x) = resize (h.trans i) x := by subst b c; rfl

lemma resize_join {a b c : ℕ} (h : a = b) (x : V a) (y : V c) :
    resize (congrArg (·+c) h) (Fin.append x y) = join b c (resize h x,y) := by
  subst b
  rfl

lemma sum_split {r q s e p : ℕ} {a : Datum .framed r d q}
    {b : Datum .framed l l l} {c : Datum .framed s e p}
    (hb : Standard b) {hd : d+l = e} {hq : q+l = p} (h : OrderedSum a b c hd hq)
    (z : c.normal) :
    ∃ (v : a.normal) (w : V l), z.val = resize hd (Fin.append v.val w) ∧
      (c.iso z).val = resize hq (Fin.append (a.iso v).val w) := by
  subst e p
  obtain ⟨⟨x,y⟩,he⟩ := (join q l).surjective (c.iso z).val
  let u : a.plane.space := ⟨x, by rw [(a.plane.standard rfl).2]; trivial⟩
  let w : b.normal := ⟨y, by rw [hb.1]; trivial⟩
  obtain ⟨z',hz',he'⟩ := h.2.1 (a.iso.symm u) w
  rw [a.iso.apply_symm_apply, hb.2.1] at he'
  have ez : z' = z := c.iso.injective (Subtype.ext (he'.trans he))
  subst z'
  exact ⟨a.iso.symm u,y,hz',by rw [a.iso.apply_symm_apply]; exact he'⟩

theorem extracts_suspended {A B : F n} {f : Rep d k}
    (ha : Extracts f A) (hab : Stabilizes A B) (hs : B.d = A.d+l) :
    Extracts (suspend f l) B := by
  obtain ⟨hd,hr,hz,hg⟩ := ha
  obtain ⟨u,_,m,b,hb,he,hq,hu⟩ := hab
  have hm : m = l := by omega
  subst m
  have eq := A.framedStage rfl
  have q := B.framedStage rfl
  have sd : B.d = d+l := by omega
  have sr : B.r = k+l := by omega
  have emb (x : A.M) : resize sd (B.emb (u x)) = join d l (resize hd (A.emb x),0) := by
    rw [(hu x).1, resize_cancel]
    exact resize_join hd _ _
  refine ⟨sd,sr,?_,?_⟩
  · ext z
    constructor
    · obtain ⟨⟨x,y⟩,rfl⟩ := (join d l).surjective z
      intro h
      obtain ⟨hx,rfl⟩ := (suspend_zero f x y).mp h
      obtain ⟨a,rfl⟩ := (show x ∈ range (resize hd ∘ A.emb) by rw [← hz]; exact hx)
      exact ⟨u a,emb a⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := u.surjective z
      rw [Function.comp_apply,emb]
      apply (suspend_zero f _ _).mpr
      exact ⟨show resize hd (A.emb x) ∈ {a : V d | f.map ↑a = ↑(0 : V k)} by
        rw [hz]; exact ⟨x,rfl⟩,rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := u.surjective y
    obtain ⟨g,hg,sm,dg⟩ := hg x
    rw [emb]
    refine ⟨extend g l, extend_germ f g _ _ hg, extend_smooth _ sm, ?_⟩
    intro z
    obtain ⟨v,w,ev,ew⟩ := sum_split hb (hu x).2 z
    rw [ev, ew, resize_cancel, resize_cancel]
    rw [show resize (he.trans sd) (Fin.append v.val w) = _ from resize_join hd _ _,
      extend_deriv _ sm,dg]
    exact (resize_join (eq.trans hr) _ _).symm

def productTube {M : Type} (e : M × V k → V d) (l : ℕ)
    (z : M × V (k+l)) : V (d+l) :=
  let u := (join k l).symm z.2
  join d l (e (z.1,u.1),u.2)

theorem productTube_open {M : Type} [TopologicalSpace M] {e : M × V k → V d}
    (he : IsOpenEmbedding e) (l : ℕ) : IsOpenEmbedding (productTube e l) :=
  (join d l).toHomeomorph.isOpenEmbedding.comp
    ((he.prodMap (Homeomorph.refl (V l)).isOpenEmbedding).comp
      ((Homeomorph.prodAssoc M (V k) (V l)).symm.isOpenEmbedding.comp
        ((Homeomorph.refl M).prodCongr (join k l).symm.toHomeomorph).isOpenEmbedding))

theorem project_iff {M : Type} {e : M × V k → V d} (he : Function.Injective e)
    (v : V d) (u : V k) :
    project e ↑v = ↑u ↔ ∃ x, e (x,u) = v := by
  change OnePoint.map Prod.snd (CollapseSpec.inverse e v) = _ ↔ _
  unfold CollapseSpec.inverse
  split
  next h =>
    have hh := h.choose_spec
    rw [OnePoint.map_some,OnePoint.coe_eq_coe]
    constructor
    · intro eq
      exact ⟨h.choose.1,by rw [← eq]; exact hh⟩
    · rintro ⟨x,hx⟩
      exact congrArg Prod.snd (he (hh.trans hx.symm))
  next h =>
    exact iff_of_false (OnePoint.infty_ne_coe _) (fun ⟨x,hx⟩ => h ⟨(x,u),hx⟩)

theorem project_product {M : Type} [TopologicalSpace M] {e : M × V k → V d}
    (he : IsOpenEmbedding e) (v : V d) (w : V l) :
    project (productTube e l) ↑(Fin.append v w) =
      OnePoint.map (fun u => Fin.append u w) (project e ↑v) := by
  cases h : project e ↑v with
  | some u =>
    obtain ⟨x,hx⟩ := (project_iff he.injective v u).mp h
    apply (project_iff (productTube_open he l).injective _ (join k l (u,w))).mpr
    refine ⟨x,?_⟩
    simp [productTube,hx]
    rfl
  | none =>
    by_contra hn
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    obtain ⟨x,hx⟩ := (project_iff (productTube_open he l).injective _ z).mp hz.symm
    obtain ⟨⟨u,t⟩,rfl⟩ := (join k l).surjective z
    change productTube e l (x,join k l (u,t)) = join d l (v,w) at hx
    simp [productTube] at hx
    exact OnePoint.coe_ne_infty u (((project_iff he.injective v u).mpr ⟨x,hx.1⟩).symm.trans h)

theorem product_normalized {A : F n} (a : Tube A) (l : ℕ) :
    ∃ D : A.M × V (A.d+l) × ℝ → V (A.r+l),
      ∀ x (u : (A.data x).normal) (w : V l),
      ContinuousAt D (x,join A.d l (u.val,w),0) ∧
      D (x,join A.d l (u.val,w),0) =
        join A.r l (resize (A.framedStage rfl) ((A.data x).iso u).val,w) ∧
      ∀ᶠ z in 𝓝 (x,join A.d l (u.val,w),(0 : ℝ)),
        ((join A.d l).symm z.2.1).1 ∈ (A.data z.1).normal →
        project (productTube a.e l)
          ↑((join A.d l (A.emb z.1,0) + z.2.2 • z.2.1) : V (A.d+l)) =
          ↑((z.2.2 • D z) : V (A.r+l)) := by
  obtain ⟨D,hD⟩ := a.firstOrder
  let p := fun z : A.M × V (A.d+l) × ℝ =>
    (z.1,((join A.d l).symm z.2.1).1,z.2.2)
  let q := fun z : A.M × V (A.d+l) × ℝ => ((join A.d l).symm z.2.1).2
  have cp : Continuous p := by unfold p; fun_prop
  have cq : Continuous q := by unfold q; fun_prop
  refine ⟨fun z => join A.r l (D (p z),q z),?_⟩
  intro x u w
  obtain ⟨cD,eD,h⟩ := hD x u
  have hp : p (x,join A.d l (u.val,w),0) = (x,u.val,0) := by simp [p]
  refine ⟨(join A.r l).continuous.continuousAt.comp
    (((show ContinuousAt D (p (x,join A.d l (u.val,w),0)) by rw [hp]; exact cD).comp
      cp.continuousAt).prodMk_nhds cq.continuousAt), by simp [hp,q,eD], ?_⟩
  have ht : Filter.Tendsto p (𝓝 (x,join A.d l (u.val,w),0)) (𝓝 (x,u.val,0)) :=
    hp ▸ cp.continuousAt
  filter_upwards [ht.eventually h] with z hz
  intro hv
  rcases z with ⟨y,v,t⟩
  obtain ⟨⟨b,c⟩,rfl⟩ := (join A.d l).surjective v
  have he := hz hv
  simp only [p, ContinuousLinearEquiv.symm_apply_apply] at he
  dsimp only
  rw [← map_smul, ← map_add, ← map_smul]
  simp only [Prod.mk_add_mk,Prod.smul_mk,zero_add,p,q,ContinuousLinearEquiv.symm_apply_apply]
  exact (project_product a.embedding (A.emb y + t • b) (t • c)).trans
    (congrArg (OnePoint.map (fun r => Fin.append r (t • c))) he)

lemma map_resize_id (z : S k) : OnePoint.map (resize (rfl : k = k)) z = z := by
  cases z <;> rfl

lemma rep_eq {f g : Rep d k} (h : ∀ x : V d, f.map ↑x = g.map ↑x) : f = g := by
  have he : f.map = g.map := by
    apply ContinuousMap.ext
    intro z
    cases z with
    | none => exact f.based.trans g.based.symm
    | some x => exact h x
  cases f
  cases g
  congr

lemma transport_project {M : Type} {p r : ℕ} {e : M × V r → V p}
    (hd : p = d) (hr : r = k) {f : Rep d k}
    (hf : ∀ x, f.map ↑(resize hd x) = OnePoint.map (resize hr) (project e ↑x))
    [TopologicalSpace M] (he : IsOpenEmbedding e) :
    ∀ x, (suspend f l).map ↑(resize (congrArg (·+l) hd) x) =
      OnePoint.map (resize (congrArg (·+l) hr)) (project (productTube e l) ↑x) := by
  subst d k
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := (join p l).surjective x
  change (suspend f l).map ↑(Fin.append a b) =
    OnePoint.map (resize rfl) (project (productTube e l) ↑(Fin.append a b))
  rw [map_resize_id,project_product he,suspend_spec f l a b]
  have ha := hf a
  rw [map_resize_id] at ha
  rw [← ha]
  rfl

lemma stable_slab {p r : ℕ} (hd : d = p) (hr : k = r)
    (h : d = n+k) (h' : p = n+r) (f : Rep d k) (g : Rep p r)
    (H : C(I × S d,S k)) (hb : ∀ t, H (t,∞) = ∞)
    (h0 : ∀ x, H (0,x) = f.map x)
    (h1 : ∀ x, H (1,x) = OnePoint.map (resize hr.symm) (g.map (OnePoint.map (resize hd) x))) :
    stable h f = stable h' g := by
  subst p r
  apply Quot.sound
  apply Step.path
  refine ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    change H (1,x) = _
    rw [h1,map_resize_id,map_resize_id]
  · rintro t x rfl
    exact (hb t).trans f.based.symm

open NormalTransport NormalTransport.Stages

theorem canGrow (l : ℕ) : CanAdd .framed l := fun e => by cases e

abbrev growF (A : F n) (l : ℕ) := growCycle A (canGrow l)

theorem grow_split (A : F n) (l : ℕ) (x : A.M)
    (z : ((growF A l).data x).normal) :
    ∃ (u : (A.data x).normal) (w : V l),
      z.val = join A.d l (u.val,w) ∧
      (((growF A l).data x).iso z).val = Fin.append ((A.data x).iso u).val w :=
  sum_split (coords_std (canGrow l)) (grow_order (A.data x) (canGrow l)) z

def growTube {A : F n} (a : Tube A) (l : ℕ) : Tube (growF A l) where
  e := productTube a.e l
  embedding := productTube_open a.embedding l
  core := by
    intro x
    change productTube a.e l (x,0) = join A.d l (A.emb x,0)
    simp [productTube,a.core]
  firstOrder := by
    obtain ⟨D,hD⟩ := product_normalized a l
    refine ⟨D,?_⟩
    intro x z
    obtain ⟨u,w,hz,hi⟩ := grow_split A l x z
    obtain ⟨hc,he,hh⟩ := hD x u w
    rw [hi,hz]
    refine ⟨hc,he.trans (resize_join (A.framedStage rfl) _ _).symm,?_⟩
    filter_upwards [hh] with y hy
    intro hn
    apply hy
    obtain ⟨v,t,hv,_⟩ := grow_split A l y.1 ⟨y.2.1,hn⟩
    change y.2.1 = join A.d l (v.val,t) at hv
    rw [hv,ContinuousLinearEquiv.symm_apply_apply]
    exact v.property

theorem suspensionLaw : FramedCollapseSpec.suspensionLaw := by
  intro d k l f
  refine ⟨suspend f l,suspend_spec f l,fun hf => ⟨suspend_regular hf l,?_⟩,?_⟩
  · intro n A ha
    exact ⟨growF A l,grows A (canGrow l),extracts_suspended ha (grows A (canGrow l)) rfl⟩
  · intro n A hd hr a hf
    exact ⟨growF A l,grows A (canGrow l),growTube a l,congrArg (·+l) hd,
      congrArg (·+l) hr,transport_project hd hr hf a.embedding⟩

open MeasureTheory SmoothManifolds.Ch04

theorem regular_approx {u : V d → V k} (hu : Continuous u) :
    ∃ g : V d → V k, ContDiff ℝ (WithTop.some ⊤) g ∧ (∀ x, dist (g x) (u x) < 1) ∧
      ∀ x, g x = 0 → Function.Surjective (fderiv ℝ g x) := by
  obtain ⟨a,ca,ha,_⟩ := hu.exists_contDiff_approx ⊤ (ε := fun _ => 1/2)
    continuous_const (by intro; norm_num)
  have hnull := euclidean_sard d k univ a isOpen_univ ca.contDiffOn
  have ht : ¬ Metric.ball (0 : V k) (1/2) ⊆ a '' criticalSet univ a := by
    intro h
    exact (Metric.measure_ball_pos volume (0 : V k) (by norm_num : (0:ℝ) < 1/2)).ne'
      (measure_mono_null h hnull)
  obtain ⟨y,hy,hm⟩ := not_subset.mp ht
  rw [Metric.mem_ball,dist_zero_right] at hy
  refine ⟨fun x => a x - y, ca.sub contDiff_const, ?_, ?_⟩
  · intro x
    refine lt_of_le_of_lt (dist_triangle _ (a x) _) ?_
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    linarith [ha x]
  · intro x hx
    have hd := (ca.differentiable (by simp) x).hasFDerivAt.sub_const y
    rw [hd.fderiv]
    exact fun z => by
      by_contra hn
      exact hm ⟨x,⟨mem_univ _,fun hs => hn (hs z)⟩,sub_eq_zero.mp hx⟩

def cut (y : V k) := max 0 (min 1 (2 - ‖y‖))
def coord (y : S k) : V k := y.elim 0 id

lemma cut_cont : Continuous (cut (k := k)) := by unfold cut; fun_prop
lemma coord_cont (y : V k) : ContinuousAt coord (↑y : S k) :=
  OnePoint.continuousAt_coe.mpr continuousAt_id

lemma far : ∀ᶠ y : S k in 𝓝 ∞, y = ∞ ∨ 2 ≤ ‖coord y‖ := by
  have hc := OnePoint.isClosed_image_coe.mpr
    ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : V k) 2⟩
  filter_upwards [hc.isOpen_compl.mem_nhds OnePoint.infty_notMem_image_coe] with y hy
  cases y with
  | none => exact Or.inl rfl
  | some v =>
    right
    change 2 ≤ ‖v‖
    by_contra! hv
    exact hy ⟨v,by simpa using hv.le,rfl⟩

def trunc (z : S k) := cut (coord z) • coord z

lemma trunc_cont : Continuous (trunc (k := k)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  cases y with
  | some v => exact (cut_cont.continuousAt.comp (coord_cont v)).smul (coord_cont v)
  | none =>
    apply (continuousAt_const (y := (0 : V k))).congr
    filter_upwards [far] with y hy
    rcases hy with rfl|hy
    · exact (smul_zero _).symm
    · simp [trunc,cut,max_eq_left (min_le_of_right_le (sub_nonpos.mpr hy))]

def move (f : Rep d k) (g : V d → V k) (p : I × S d) : S k :=
  let y := f.map p.2
  y.elim ∞ fun v => ↑((v + (p.1.val * cut v) • (g (coord p.2) - trunc y)) : V k)

lemma move_far (f : Rep d k) (g : V d → V k) (p : I × S d)
    (h : f.map p.2 = ∞ ∨ 2 ≤ ‖coord (f.map p.2)‖) : move f g p = f.map p.2 := by
  unfold move
  cases e : f.map p.2 with
  | none => rfl
  | some v =>
    rw [e] at h
    have hv : 2 ≤ ‖v‖ := h.resolve_left (OnePoint.coe_ne_infty v)
    have hc : cut v = 0 := max_eq_left (min_le_of_right_le (sub_nonpos.mpr hv))
    change (↑((v + (p.1.val * cut v) • (g (coord p.2) - trunc (↑v : S k))) : V k) : S k) = _
    simp only [hc,mul_zero,zero_smul,add_zero]
    rfl

lemma move_cont (f : Rep d k) {g : V d → V k} (cg : Continuous g) :
    Continuous (move f g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have c : ContinuousAt (fun z : I × S d => f.map z.2) p :=
    (f.map.continuous.comp continuous_snd).continuousAt
  by_cases he : f.map p.2 = ∞
  · apply c.congr
    have ht : Filter.Tendsto (fun z : I × S d => f.map z.2) (𝓝 p) (𝓝 ∞) := he ▸ c
    filter_upwards [ht.eventually far] with z hz using (move_far f g z hz).symm
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp he
  have hv' : p.2 ≠ ∞ := fun h => he ((congrArg f.map h).trans f.based)
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp hv'
  have ca := (coord_cont v).comp_of_eq c hv.symm
  have cb := (coord_cont x).comp_of_eq (continuous_snd.continuousAt (x := p)) hx.symm
  have cc := (continuous_subtype_val.comp (continuous_fst (X := I) (Y := S d))).continuousAt (x := p)
  apply (OnePoint.continuous_coe.continuousAt.comp
    (ca.add ((cc.mul (cut_cont.continuousAt.comp ca)).smul
      ((cg.continuousAt.comp cb).sub (trunc_cont.continuousAt.comp c))))).congr
  filter_upwards [c.eventually (isClosed_singleton.isOpen_compl.mem_nhds he)] with z hz
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
  change (↑((coord (f.map z.2) + (z.1.val * cut (coord (f.map z.2))) • (g (coord z.2) - trunc (f.map z.2))) : V k) : S k) = move f g z
  simp only [move,← hw]
  rfl

lemma move_zero (f : Rep d k) (g : V d → V k) (x : S d) :
    move f g (0,x) = f.map x := by
  unfold move
  dsimp only
  cases f.map x with
  | none => rfl
  | some v =>
    change (↑((v + (0 * cut v) • (g (coord x) - trunc (↑v : S k))) : V k) : S k) = _
    simp only [zero_mul,zero_smul,add_zero]
    rfl

lemma move_near (f : Rep d k) (g : V d → V k) (x : V d)
    (h : ‖coord (f.map ↑x)‖ < 1) (he : f.map ↑x ≠ ∞) :
    move f g (1,↑x) = ↑(g x) := by
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp he
  rw [← hv] at h
  change ‖v‖ < 1 at h
  have hc : cut v = 1 := by unfold cut; rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  unfold move
  dsimp only
  rw [← hv]
  change (↑((v + (1 * cut v) • (g x - cut v • v)) : V k) : S k) = _
  simp [hc]

theorem approximate (d k : ℕ) (f : Rep d k) :
    ∃ u : Rep d k, f.map.HomotopicRel u.map {∞} ∧ Regular u := by
  obtain ⟨g,cg,hg,rg⟩ := regular_approx
    (trunc_cont.comp (f.map.continuous.comp OnePoint.continuous_coe))
  have cm := move_cont f cg.continuous
  have hb (t : I) : move f g (t,∞) = ∞ :=
    (move_far f g _ (.inl f.based)).trans f.based
  let u : Rep d k := ⟨⟨fun x => move f g (1,x),
    cm.comp (continuous_const.prodMk continuous_id)⟩,hb 1⟩
  refine ⟨u,⟨{ toFun := move f g, continuous_toFun := cm,
                map_zero_left := move_zero f g, map_one_left := fun _ => rfl,
                prop' := ?_ }⟩,?_⟩
  · rintro t x rfl
    exact (hb t).trans f.based.symm
  intro x hx
  change move f g (1,↑x) = ↑(0 : V k) at hx
  have he : f.map ↑x ≠ ∞ := by
    intro e
    exact OnePoint.infty_ne_coe _ (((move_far f g (1,↑x) (.inl e)).trans e).symm.trans hx)
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp he
  have small : ‖coord (f.map ↑x)‖ < 1 := by
    have ha := hg x
    simp only [Function.comp_apply,dist_eq_norm] at ha
    unfold move at hx
    dsimp only at hx
    rw [← hv] at hx ha ⊢
    change (↑((v + (1 * cut v) • (g x - trunc (↑v : S k))) : V k) : S k) = _ at hx
    rw [OnePoint.coe_eq_coe,one_mul] at hx
    change ‖v‖ < 1
    rw [eq_neg_of_add_eq_zero_left hx,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cut v from le_max_left _ _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (show cut v ≤ 1 from max_le zero_le_one (min_le_left _ _))) ha
  have gx := OnePoint.coe_injective ((move_near f g x small he).symm.trans hx)
  refine ⟨g,?_,⟨univ,isOpen_univ,mem_univ _,cg.contDiffOn⟩,rg x gx⟩
  have c := (f.map.continuous.comp OnePoint.continuous_coe).continuousAt (x := x)
  have ca := (coord_cont v).comp_of_eq c hv.symm
  filter_upwards [c.eventually (isClosed_singleton.isOpen_compl.mem_nhds he),
    ca.norm.eventually (gt_mem_nhds small)] with y hy h
  exact move_near f g y h hy


theorem zero_of_geometry (hr : relativeLaw)
    (extract : ∀ n d k, d = n+k → ∀ f : Rep d k, Regular f → ∃ A : F n, Extracts f A) :
    zeroLaw :=
  zero_descent hr approximate extract fun _ _ _ l _ A _ ha =>
    ⟨growF A l,grows A (canGrow l),extracts_suspended ha (grows A (canGrow l)) rfl⟩
def collapseRep {A : F n} (a : Tube A) : Rep A.d A.r where
  map := ⟨project a.e, by
    let := A.closed.1
    exact Collapse.continuous_projection.comp (Collapse.continuous_collapse a.embedding)⟩
  based := rfl

theorem collapse_zero {A : F n} (a : Tube A) (x : V A.d) :
    (collapseRep a).map ↑x = ↑(0 : V A.r) ↔ x ∈ range A.emb := by
  change project a.e ↑x = _ ↔ _
  rw [project_iff a.embedding.injective]
  simp only [a.core,mem_range]

theorem slab_eq (hs : slabLaw) {A B : F n} (a : Tube A) (b : Tube B)
    {T : Trace .framed n Unit} (ha : Collar T A 0) (hb : Collar T B 1) :
    stable A.size (collapseRep a) = stable B.size (collapseRep b) := by
  have hd : A.d = B.d := by
    obtain ⟨_,_,_,h,_⟩ := ha
    obtain ⟨_,_,_,j,_⟩ := hb
    exact h.trans j.symm
  have hr : A.r = B.r := by have := A.size; have := B.size; omega
  obtain ⟨H,h,h0,h1⟩ := hs n T A B ha hb a b hd hr
  exact stable_slab hd hr A.size B.size _ _ H h h0 h1

theorem same_tube_class (hs : slabLaw) {A : F n} (a b : Tube A)
    {T : Trace .framed n Unit} (ha : Collar T A 0) (hb : Collar T A 1) :
    (collapseRep a).map.HomotopicRel (collapseRep b).map {∞} := by
  obtain ⟨H,h,h0,h1⟩ := hs n T A A ha hb a b rfl rfl
  refine ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    change H (1,x) = project b.e x
    rw [h1,map_resize_id,map_resize_id]
  · rintro t x rfl
    exact h t

theorem enlarged_self (A : F n) : Enlarges A A := by
  refine ⟨Equiv.refl _,⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩,rfl,0,rfl,rfl,?_⟩
  intro x
  have h : (fun v : V A.q => resize rfl (Fin.append v (0 : V 0))) =
      resize (rfl : A.q = A.q) := by
    funext v i
    exact Fin.append_left (m := A.q) (n := 0) v (0 : V 0) i
  rw [h]
  exact ⟨rfl, DeformationTrace.carries_id _⟩

theorem upgrade_grow (A : F n) {m : ℕ} (h : A.r ≤ m) :
    Upgrade A (growF A (2*m-A.r)) m := by
  refine ⟨show A.r + (2*m-A.r) = 2*m by omega,?_,_,grows A _,enlarged_self _⟩
  rw [ite_eq_left rfl]
  change A.q + (2*m-A.r) = 2*m
  rw [A.framedStage rfl]
  omega

theorem collapse_grow {A : F n} (a : Tube A) (l : ℕ) :
    stable A.size (collapseRep a) =
      stable (growF A l).size (collapseRep (growTube a l)) :=
  Quot.sound (.susp A.size (show Susp (collapseRep a) (collapseRep (growTube a l)) from
    fun x y => project_product a.embedding x y))

theorem collapse_bordant (hs : slabLaw) {A B : F n} (a : Tube A) (b : Tube B)
    (hab : Bordant A B) :
    stable A.size (collapseRep a) = stable B.size (collapseRep b) := by
  have hc := bordant_common glue realize stages hab
  obtain ⟨m,hm,ha,hb⟩ := (hc.and ((Filter.eventually_ge_atTop A.r).and
    (Filter.eventually_ge_atTop B.r))).exists
  obtain ⟨T,ta,tb⟩ := hm _ _ (upgrade_grow A ha) (upgrade_grow B hb)
  exact (collapse_grow a (2*m-A.r)).trans
    ((slab_eq hs (growTube a _) (growTube b _) ta tb).trans (collapse_grow b _).symm)

theorem collapse_of_geometry (hs : slabLaw) (ht : ∀ n (A : F n), Nonempty (Tube A)) :
    collapseLaw := by
  intro n
  let t (A : F n) := Classical.choice (ht n A)
  refine ⟨Quot.lift (fun A => stable A.size (collapseRep (t A)))
    (fun A B => collapse_bordant hs (t A) (t B)), ?_⟩
  intro A
  refine ⟨ht n A, fun a => ⟨collapseRep a,fun _ => rfl,
    collapse_bordant hs a (t A) (reflexivity A),?_⟩⟩
  intro b
  obtain ⟨T,ta,tb⟩ := direct_deform realize (stationary A)
  exact ⟨collapseRep b,fun _ => rfl,same_tube_class hs a b ta tb⟩

theorem compact_zeros (f : Rep d k) :
    IsCompact {x : V d | f.map ↑x = ↑(0 : V k)} := by
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff]
  have e : OnePoint.some '' {x : V d | f.map ↑x = ↑(0 : V k)} =
      f.map ⁻¹' {(↑(0 : V k) : S k)} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro h
      have hn : z ≠ ∞ := fun e =>
        OnePoint.infty_ne_coe _ (f.based.symm.trans (e ▸ h))
      obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
      exact ⟨x,h,rfl⟩
  rw [e]
  exact (isClosed_singleton.preimage f.map.continuous).isCompact

def stop (t : I) : I := ⟨max 0 (min 1 (2*t.val-1/2)),le_max_left _ _,
  max_le zero_le_one (min_le_left _ _)⟩

lemma stop_left (t : I) (h : t.val < 1/4) : stop t = 0 :=
  Subtype.ext (max_eq_left (min_le_of_right_le (by linarith)))

lemma stop_right (t : I) (h : 1-1/4 < t.val) : stop t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (2*t.val-1/2)) = (1 : ℝ)
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

def timePath (s t : I) : I :=
  ⟨(1-s.val)*t.val + s.val*(stop t).val, by
    have hs := s.property
    have ht := t.property
    have hu := (stop t).property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.1) (mul_nonneg hs.1 hu.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2),
        mul_nonneg hs.1 (sub_nonneg.mpr hu.2)]⟩

theorem collar_homotopy {f g : Rep d k} {H : C(I × S d,S k)} (hh : Hom f g H) :
    ∃ K, Hom f g K ∧ H.HomotopicRel K {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞} ∧
      ∀ t : I, ∀ x, (t.val < 1/4 → K (t,x) = f.map x) ∧
        (1-1/4 < t.val → K (t,x) = g.map x) := by
  have cs : Continuous stop := by unfold stop; fun_prop
  have h0 : stop 0 = 0 := stop_left _ (by norm_num)
  have h1 : stop 1 = 1 := stop_right _ (by norm_num)
  let K : C(I × S d,S k) := ⟨fun p => H (stop p.1,p.2),
    H.continuous.comp ((cs.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨K,⟨fun t => hh.1 _,?_,?_⟩,?_,?_⟩
  · intro x
    change H (stop 0,x) = _
    rw [h0,hh.2.1]
  · intro x
    change H (stop 1,x) = _
    rw [h1,hh.2.2]
  · refine ⟨{ toFun := fun p => H (timePath p.1 p.2.1,p.2.2)
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · unfold timePath
      fun_prop
    · rintro ⟨t,x⟩
      have h : timePath 0 t = t := by ext; simp [timePath]
      exact congrArg (fun z => H (z,x)) h
    · rintro ⟨t,x⟩
      have h : timePath 1 t = stop t := by ext; simp [timePath]
      exact congrArg (fun z => H (z,x)) h
    · rintro s ⟨t,x⟩ h
      change H (timePath s t,x) = H (t,x)
      change t = 0 ∨ t = 1 ∨ x = ∞ at h
      rcases h with rfl|rfl|rfl
      · rw [show timePath s 0 = 0 by ext; simp [timePath,h0]]
      · rw [show timePath s 1 = 1 by ext; simp [timePath,h1]]
      · rw [hh.1,hh.1]
  · intro t x
    change (t.val < 1/4 → H (stop t,x) = _) ∧ (1-1/4 < t.val → H (stop t,x) = _)
    constructor
    · intro h; rw [stop_left t h,hh.2.1]
    · intro h; rw [stop_right t h,hh.2.2]

end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec GEO12 Set Filter Topology
open scoped ContDiff Manifold
variable {d k n : ℕ}

def row (L : V d →L[ℝ] V k) : V k →ₗ[ℝ] V d where
  toFun y i := y ⬝ᵥ L (Pi.single i 1)
  map_add' x y := by ext i; simp [add_dotProduct]
  map_smul' c x := by ext i; simp [smul_dotProduct]

lemma row_pair (L : V d →L[ℝ] V k) (y : V k) (x : V d) :
    row L y ⬝ᵥ x = y ⬝ᵥ L x := by
  have h : ∑ i, x i • (Pi.single i (1 : ℝ) : V d) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← h]
  rw [map_sum,dotProduct_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change (y ⬝ᵥ L (Pi.single i 1)) * x i = y ⬝ᵥ (x i • L (Pi.single i 1))
  rw [dotProduct_smul,mul_comm]
  rfl

lemma row_injective {L : V d →L[ℝ] V k} (h : Function.Surjective L) :
    Function.Injective (row L) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,hx⟩ := h y
  apply dotProduct_self_eq_zero.mp
  have hh := row_pair L y x
  rw [hx, show row L y = 0 from hy, zero_dotProduct] at hh
  exact hh.symm

def normalEquiv (L : V d →L[ℝ] V k) (h : Function.Surjective L) :
    (row L).range ≃ₗ[ℝ] V k :=
  let A := L.toLinearMap.domRestrict (row L).range
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨v,⟨y,rfl⟩⟩ hv
    apply Subtype.ext
    apply dotProduct_self_eq_zero.mp
    change row L y ⬝ᵥ row L y = 0
    rw [row_pair,show L (row L y) = 0 from hv,dotProduct_zero]
  LinearEquiv.ofBijective A ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofInjective (row L) (row_injective h)).finrank_eq.symm).mp hi⟩

lemma row_iff (L : V d →L[ℝ] V k) (h : Function.Surjective L) (v : V d) :
    v ∈ (row L).range ↔ ∀ x, L x = 0 → v ⬝ᵥ x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ x hx
    rw [row_pair,hx,dotProduct_zero]
  · intro hv
    obtain ⟨⟨w,hw⟩,he⟩ := (normalEquiv L h).surjective (L v)
    change L w = L v at he
    have hz : L (v-w) = 0 := by rw [map_sub,he,sub_self]
    suffices v - w = 0 by rwa [sub_eq_zero.mp this]
    obtain ⟨y,rfl⟩ := hw
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct,hv _ hz,row_pair,hz,dotProduct_zero,sub_self]

def byDerivative (L : V d →L[ℝ] V k) (h : Function.Surjective L) :
    Datum .framed k d k where
  normal := (row L).range
  plane := ⟨⊤,by simp [V],by simp,fun _ => ⟨rfl,rfl⟩,fun _ => 1,by simp,by simp⟩
  iso := (normalEquiv L h).trans Submodule.topEquiv.symm

lemma derivative_family {X : Type} [TopologicalSpace X] {L : X → V d →L[ℝ] V k}
    (c : Continuous L) (h : ∀ x, Function.Surjective (L x)) :
    Family (fun x => byDerivative (L x) (h x)) := by
  intro x
  let b (y : X) := (Pi.basisFun ℝ (Fin k)).map
    (LinearEquiv.ofInjective (row (L y)) (row_injective (h y)))
  have cb (i : Fin k) : Continuous (fun y => (b y i).val) := by
    apply continuous_pi
    intro j
    change Continuous (fun y => (Pi.basisFun ℝ (Fin k) i) ⬝ᵥ L y (Pi.single j 1))
    unfold dotProduct
    fun_prop
  refine ⟨univ,isOpen_univ,mem_univ _,fun y => b y.val,?_,?_,fun _ => rfl⟩
  · exact fun i => (cb i).comp continuous_subtype_val
  · exact fun i => (c.clm_apply (cb i)).comp continuous_subtype_val


lemma ker_dim (h : d = n+k) (L : V d →L[ℝ] V k) (hs : Function.Surjective L) :
    Module.finrank ℝ (LinearMap.ker L.toLinearMap) = n := by
  have e := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs] at e
  simp only [finrank_top,V,Module.finrank_pi,Fintype.card_fin] at e
  exact Nat.add_left_cancel (e.trans (h.trans (Nat.add_comm _ _)))

lemma split_surj (h : d = n+k) (L : V d →L[ℝ] V k) (hs : Function.Surjective L) :
    ∃ P : V d →L[ℝ] V n, (P.prod L).IsInvertible := by
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨Q,hQ⟩ := K.exists_isCompl
  let a : K ≃ₗ[ℝ] V n := LinearEquiv.ofFinrankEq _ _ (by
    rw [show Module.finrank ℝ K = n from ker_dim h L hs]; simp [V])
  let P := (a.toLinearMap.comp (K.projectionOnto Q hQ)).toContinuousLinearMap
  have hi : Function.Injective (P.prod L).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have he : (P x,L x) = (0,0) := hx
    let y : K := ⟨x,congrArg Prod.snd he⟩
    have ha : a (K.projectionOnto Q hQ y.val) = 0 := congrArg Prod.fst he
    rw [Submodule.projectionOnto_apply_left] at ha
    exact congrArg Subtype.val (a.injective (ha.trans (map_zero a).symm))
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (P.prod L).toLinearMap) (by simp [V,h,Module.finrank_prod])).mp hi
  exact ⟨P,(LinearEquiv.ofBijective _ ⟨hi,hb⟩).toContinuousLinearEquiv,rfl⟩

open FramedCollapseSpec
lemma regular_graph (h : d = n+k) {S : Set (V d)} (x : S)
    (g : V d → V k) (hg : SmoothNear g x.val)
    (hs : Function.Surjective (fderiv ℝ g x.val))
    (he : ∀ᶠ z in 𝓝 x.val, z ∈ S ↔ g z = 0) :
    ∃ (P : V d →L[ℝ] V n) (G : V n → V d), SmoothNear G (P x.val) ∧
      (∀ᶠ y : S in 𝓝 x, G (P y.val) = y.val) ∧
      ∀ᶠ t in 𝓝 (P x.val), G t ∈ S ∧ P (G t) = t := by
  obtain ⟨P,E,hE⟩ := split_surj h _ hs
  let F := fun z => (P z,g z)
  obtain ⟨U,ho,hu,cs⟩ := hg
  have cF : ContDiffOn ℝ ∞ F U := P.contDiff.contDiffOn.prodMk cs
  have ca := cF.contDiffAt (ho.mem_nhds hu)
  have hd : HasFDerivAt F E.toContinuousLinearMap x.val := by
    rw [hE]
    exact P.hasFDerivAt.prodMk ((cs.contDiffAt (ho.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let b := ca.toOpenPartialHomeomorph F hd hn
  have hx : x.val ∈ b.source := ca.mem_toOpenPartialHomeomorph_source hd hn
  let j := fun t : V n => (t,(0 : V k))
  have cj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hj : j (P x.val) = b x.val := Prod.ext rfl ((he.self_of_nhds.mp x.property).symm)
  have ht : j (P x.val) ∈ b.target := hj.symm ▸ b.map_source hx
  have hi : b.symm (j (P x.val)) = x.val := by rw [hj,b.left_inv hx]
  have tc : Tendsto (b.symm ∘ j) (𝓝 (P x.val)) (𝓝 x.val) := by
    have hm := (b.symm.continuousAt ht).comp cj.continuous.continuousAt
    simpa only [ContinuousAt,Function.comp_apply,hi] using hm
  refine ⟨P,b.symm ∘ j,?_,?_,?_⟩
  · have he' : (fderiv ℝ F x.val).IsInvertible := ⟨E,hd.fderiv.symm⟩
    have hh : ∀ᶠ t in 𝓝 (P x.val), ContDiffAt ℝ ∞ (b.symm ∘ j) t := by
      filter_upwards [cj.continuous.continuousAt.preimage_mem_nhds (b.open_target.mem_nhds ht),
        tc.eventually (ho.eventually_mem hu),
        tc.eventually ((ca.continuousAt_fderiv hn).eventually he'.eventually_nhds)]
        with t h1 h2 h3
      have sm := cF.contDiffAt (ho.mem_nhds h2)
      have df := (sm.differentiableAt (by simp)).hasFDerivAt
      obtain ⟨E',ee⟩ := h3
      rw [← ee] at df
      exact (b.contDiffAt_symm h1 df sm).comp t cj.contDiffAt
    obtain ⟨O,hO,o,m⟩ := mem_nhds_iff.mp hh
    exact ⟨O,o,m,fun t h => (show ContDiffAt ℝ ∞ _ _ from hO h).contDiffWithinAt⟩
  · filter_upwards [continuous_subtype_val.continuousAt.eventually he,
      continuous_subtype_val.continuousAt.eventually (b.open_source.eventually_mem hx)]
      with y hy hy'
    change b.symm (P y.val,0) = _
    rw [← hy.mp y.property]
    exact b.left_inv hy'
  · filter_upwards [tc.eventually he,
      cj.continuous.continuousAt.eventually (b.open_target.eventually_mem ht)] with t h1 h2
    have e : (P ((b.symm ∘ j) t),g ((b.symm ∘ j) t)) = (t,0) := b.right_inv h2
    exact ⟨h1.mpr (congrArg Prod.snd e),congrArg Prod.fst e⟩

lemma normal_derivative {W : Manifold} {f : W → V d} (hf : Embedded W f)
    (hd : d = W.dim+k) (x : W) (g : V d → V k) (hg : SmoothNear g (f x))
    (hs : Function.Surjective (fderiv ℝ g (f x))) (hz : ∀ᶠ y in 𝓝 x, g (f y) = 0) :
    NormalAt W f x (byDerivative _ hs) := by
  let L := fderiv ℝ g (f x)
  let T : V W.dim →L[ℝ] V d := mfderiv W.model 𝓘(ℝ,V d) f x
  obtain ⟨U,ho,hx,hg⟩ := hg
  have hzero : L.comp T = 0 := by
    have he : (g ∘ f) =ᶠ[𝓝 x] fun _ => (0 : V k) := hz
    have eq := he.mfderiv_eq (I := W.model) (I' := 𝓘(ℝ,V k))
    have sm : MDifferentiableAt 𝓘(ℝ,V d) 𝓘(ℝ,V k) g (f x) :=
      ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
    rw [mfderiv_comp x sm (hf.1.mdifferentiable (by simp) x),mfderiv_eq_fderiv,
      mfderiv_const] at eq
    exact eq
  have hr : LinearMap.range T.toLinearMap = LinearMap.ker L.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v,rfl⟩
      exact DFunLike.congr_fun hzero v
    · rw [ker_dim hd L hs,LinearMap.finrank_range_of_inj (show Function.Injective T.toLinearMap from hf.2.2 x)]
      simp [V]
  intro v
  rw [show (byDerivative _ hs).normal = (row L).range from rfl,row_iff _ hs]
  change (∀ u, u ∈ LinearMap.ker L.toLinearMap → v ⬝ᵥ u = 0) ↔ _
  rw [← hr]
  exact ⟨fun h u => h _ ⟨u,rfl⟩,fun h _ ⟨u,hu⟩ => hu ▸ h u⟩
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open scoped ContDiff Manifold
lemma nearHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {x : X}
    (h : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a)
    (k : ∀ᶠ b in 𝓝 (f x), ContinuousAt g b ∧ f (g b) = b) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ ⇑e = f ∧ ⇑e.symm = g ∧
      ∀ a ∈ e.source, g (f a) = a := by
  obtain ⟨U,hU,oU,xU⟩ := mem_nhds_iff.mp h
  obtain ⟨W,hW,oW,xW⟩ := mem_nhds_iff.mp k
  have cU : ContinuousOn f U := fun a ha => (hU ha).1.continuousWithinAt
  have cW : ContinuousOn g W := fun b hb => (hW hb).1.continuousWithinAt
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' W
    target := W ∩ g ⁻¹' U
    map_source' := fun a ha => ⟨ha.2,show g (f a) ∈ U by rw [(hU ha.1).2]; exact ha.1⟩
    map_target' := fun b hb => ⟨hb.2,show f (g b) ∈ W by rw [(hW hb.1).2]; exact hb.1⟩
    left_inv' := fun _ ha => (hU ha.1).2
    right_inv' := fun _ hb => (hW hb.1).2
    open_source := cU.isOpen_inter_preimage oU oW
    open_target := cW.isOpen_inter_preimage oW oU
    continuousOn_toFun := cU.mono inter_subset_left
    continuousOn_invFun := cW.mono inter_subset_left }
  exact ⟨e,⟨xU,xW⟩,rfl,rfl,fun a ha => e.left_inv ha⟩

variable {a : SmoothManifolds.ModelKind} {s : Set (V d)}
def sheets (s : Set (V d)) (n : ℕ) (a : SmoothManifolds.ModelKind) :
    Set (ModelChart n a s) :=
  {e | ∀ x ∈ e.source, Collars.Change Subtype.val (Collars.coords e) x ∧
    Collars.Change (Collars.coords e) Subtype.val x}

lemma sheet_exists (x : s) (P : V d → V n) (G : V n → V d)
    (cp : ContDiff ℝ ∞ P) (cg : SmoothNear G (P x.val))
    (h : ∀ᶠ y : s in 𝓝 x, P y.val ∈ modelSet n a ∧ G (P y.val) = y.val)
    (k : ∀ᶠ t in 𝓝 (P x.val), t ∈ modelSet n a → G t ∈ s ∧ P (G t) = t) :
    ∃ e ∈ sheets s n a, x ∈ e.source ∧ (e x).val = P x.val := by
  classical
  let f : s → ModelSpace n a := fun y =>
    if ht : P y.val ∈ modelSet n a then ⟨P y.val,ht⟩ else ⟨P x.val,h.self_of_nhds.1⟩
  let g : ModelSpace n a → s := fun t =>
    if ht : G t.val ∈ s then ⟨G t.val,ht⟩ else x
  obtain ⟨U,ho,hu,sm⟩ := cg
  have r : ∀ᶠ y in 𝓝 x, (f y).val = P y.val ∧ g (f y) = y ∧ P y.val ∈ U := by
    filter_upwards [h,(cp.continuous.comp continuous_subtype_val).continuousAt.eventually
      (ho.eventually_mem hu)] with y hy hy'
    have e : (f y).val = P y.val := by simp [f,hy.1]
    refine ⟨e,?_,hy'⟩
    simp [g,e,hy.2,y.property]
  have w : ∀ᶠ t in 𝓝 (f x), (g t).val = G t.val ∧ f (g t) = t ∧ t.val ∈ U := by
    have ct := continuous_subtype_val.continuousAt (x := f x)
    have ct' : Tendsto Subtype.val (𝓝 (f x)) (𝓝 (P x.val)) := by
      rw [← r.self_of_nhds.1]
      exact ct
    filter_upwards [ct'.eventually k,ct'.eventually (ho.eventually_mem hu)] with t ht ht'
    obtain ⟨h1,h2⟩ := ht t.property
    have e : (g t).val = G t.val := by simp [g,h1]
    refine ⟨e,?_,ht'⟩
    simp [f,e,h2,t.property]
  have u : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ g (f y) = y ∧ (f y).val = P y.val ∧ P y.val ∈ U := by
    filter_upwards [r.eventually_nhds] with y hy
    refine ⟨IsInducing.subtypeVal.continuousAt_iff.mpr ?_,hy.self_of_nhds.2.1,
      hy.self_of_nhds.1,hy.self_of_nhds.2.2⟩
    exact (cp.continuous.comp continuous_subtype_val).continuousAt.congr
      (hy.mono fun z hz => hz.1.symm)
  have v : ∀ᶠ t in 𝓝 (f x), ContinuousAt g t ∧ f (g t) = t := by
    filter_upwards [w.eventually_nhds] with t ht
    refine ⟨IsInducing.subtypeVal.continuousAt_iff.mpr ?_,ht.self_of_nhds.2.1⟩
    exact ((sm.continuousOn.continuousAt (ho.mem_nhds ht.self_of_nhds.2.2)).comp
      continuous_subtype_val.continuousAt).congr (ht.mono fun y hy => hy.1.symm)
  obtain ⟨e,hx,he,_,_⟩ := nearHomeo (u.mono fun y hy => ⟨hy.1,hy.2.1⟩) v
  obtain ⟨D,hD,oD,mD⟩ := mem_nhds_iff.mp (r.and h)
  refine ⟨e.restr D,?_,⟨hx,by rwa [oD.interior_eq]⟩,?_⟩
  · intro y hy
    have hyD := interior_subset hy.2
    have ev : ∀ᶠ z in 𝓝 y, (e z).val = P z.val := by
      rw [he]
      exact (oD.eventually_mem hyD).mono fun z hz => (hD hz).1.1
    refine ⟨Collars.Change.by_map cp (ev.mono fun _ hz => hz.symm),
      U,ho,?_,G,sm,?_⟩
    · change (e y).val ∈ U
      rw [ev.self_of_nhds]
      exact (hD hyD).1.2.2
    · filter_upwards [oD.eventually_mem hyD,ev] with z hz hz'
      change G (e z).val = z.val
      rw [hz']
      exact (hD hz).2.2
  · change (e x).val = _
    rw [he,r.self_of_nhds.1]

lemma sheets_smooth (cover : IsAtlas (sheets s n a)) : IsContDiffAtlas ⊤ (sheets s n a) :=
  Collars.atlas_of_extends _ cover fun _ he _ hd x hx hy =>
    (he x hx).2.trans (hd x hy).1

variable (J : ModelWithCorners ℝ (V n) (ModelSpace n a)) (inc : ∀ t, J t = t.val)
  (cover : IsAtlas (sheets s n a))

abbrev locus := Collars.fromAtlas J inc _ (sheets_smooth cover)

theorem locus_embedding : Embedded (locus J inc cover) (fun x : s => x.val) := by
  let W := locus J inc cover
  let sub : W → V d := fun x : s => x.val
  have h (x : W) : Collars.Change (extChartAt W.model x) sub x ∧
      Collars.Change sub (extChartAt W.model x) x := by
    let e := chartAt (ModelSpace W.dim W.kind) x
    have he : e ∈ sheets s n a := chart_mem_atlas (ModelSpace W.dim W.kind) x
    have hx : x ∈ e.source := mem_chart_source (ModelSpace W.dim W.kind) x
    have eq : ⇑(extChartAt W.model x) = Collars.coords e := funext fun y => inc (e y)
    rw [eq]
    exact ⟨(he x hx).2,(he x hx).1⟩
  have sm : ContMDiff W.model 𝓘(ℝ,V d) ∞ sub :=
    fun x => TraceGlue.change_smooth (M := W) (h x).1 contMDiffAt_extChartAt
  refine ⟨sm,IsEmbedding.subtypeVal,fun x => ?_⟩
  apply TraceGlue.change_injective (M := W) (h x).2 (sm x)
  rw [mfderiv_extChartAt_self]
  exact Function.injective_id


theorem near_congr {g h : V d → V k} {x : V d} (hg : SmoothNear g x)
    (he : h =ᶠ[𝓝 x] g) : SmoothNear h x := by
  obtain ⟨U,o,hx,sm⟩ := hg
  obtain ⟨D,hD,oD,xD⟩ := mem_nhds_iff.mp he
  exact ⟨U ∩ D,o.inter oD,⟨hx,xD⟩,(sm.mono inter_subset_left).congr (fun _ h => hD h.2)⟩

def values (f : Rep d k) (x : V d) : V k := coord (f.map ↑x)
def zeros (f : Rep d k) := {x : V d | f.map ↑x = ↑(0 : V k)}

lemma value_germ {f : Rep d k} (hf : Regular f) (x : zeros f) :
    SmoothNear (values f) x.val ∧ Function.Surjective (fderiv ℝ (values f) x.val) ∧
    (∀ᶠ y : V d in 𝓝 x.val, f.map ↑y = ↑(values f y)) ∧
    ∀ᶠ y in 𝓝 x.val, y ∈ zeros f ↔ values f y = 0 := by
  obtain ⟨g,hg,sm,hs⟩ := hf _ x.property
  have he : values f =ᶠ[𝓝 x.val] g := by
    filter_upwards [hg] with y hy
    exact congrArg coord hy
  have hv : ∀ᶠ y : V d in 𝓝 x.val, f.map ↑y = ↑(values f y) := by
    filter_upwards [hg,he] with y hy h
    rwa [h]
  refine ⟨near_congr sm he,by rwa [he.fderiv_eq],hv,?_⟩
  filter_upwards [hv] with y hy
  change f.map ↑y = _ ↔ _
  rw [hy,OnePoint.coe_eq_coe]

lemma zero_atlas (h : d = n+k) {f : Rep d k} (hf : Regular f) :
    IsAtlas (sheets (zeros f) n .euclidean) := by
  intro x
  obtain ⟨sm,hs,_,he⟩ := value_germ hf x
  obtain ⟨P,G,cG,hg,ht⟩ := regular_graph h x _ sm hs he
  obtain ⟨e,a,b,_⟩ := sheet_exists (a := .euclidean) x P G P.contDiff cG
    (hg.mono fun _ hy => ⟨trivial,hy⟩) (ht.mono fun _ hy _ => hy)
  exact ⟨e,a,b⟩

lemma near_deriv_cont {s : Set (V d)} {g : V d → V k}
    (sm : ∀ x : s, SmoothNear g x.val) :
    Continuous (fun x : s => fderiv ℝ g x.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,ho,hu,hg⟩ := sm x
  exact ((hg.contDiffAt (ho.mem_nhds hu)).continuousAt_fderiv (by simp)).comp
    continuous_subtype_val.continuousAt

theorem extract (n d k : ℕ) (h : d = n+k) (f : Rep d k) (hf : Regular f) :
    ∃ A : F n, Extracts f A := by
  let M := locus (Result41.flatModel n) (fun _ => rfl) (zero_atlas h hf)
  let j : M → V d := fun y : zeros f => y.val
  have hj : Embedded M j := locus_embedding _ _ _
  have hc : Closed M := by
    have : M.model.Boundaryless :=
      ⟨Set.eq_univ_of_forall fun v => ⟨⟨v,trivial⟩,rfl⟩⟩
    exact ⟨isCompact_iff_compactSpace.mp (compact_zeros f),
      ModelWithCorners.Boundaryless.boundary_eq_empty⟩
  let L (x : M) := fderiv ℝ (values f) (j x)
  have hs (x : M) : Function.Surjective (L x) := (value_germ hf x).2.1
  have hL : Continuous L := near_deriv_cont (s := zeros f) (fun x => (value_germ hf x).1)
  let A : F n := {
    M := M
    dim := rfl
    closed := hc
    label := ⟨fun _ => (),continuous_const⟩
    r := k
    d := d
    q := k
    size := h
    fits := le_rfl
    unitaryStage := by simp
    framedStage := fun _ => rfl
    emb := j
    embedded := hj
    data := fun x => byDerivative (L x) (hs x)
    normal := fun x => normal_derivative hj h x (values f) (value_germ hf x).1 (hs x)
      (Eventually.of_forall fun y => congrArg coord (show f.map ↑(j y) = ↑(0 : V k) from y.property))
    regular := derivative_family hL hs }
  refine ⟨A,rfl,rfl,?_,?_⟩
  · exact (Subtype.range_val (s := zeros f)).symm
  · intro x
    exact ⟨values f,(value_germ hf x).2.2.1,(value_germ hf x).1,fun _ => rfl⟩

theorem zero_of_relative (hr : relativeLaw) : zeroLaw :=
  zero_of_geometry hr extract

end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec GEO12 Set Filter Topology FramedCollapseSpec MeasureTheory SmoothManifolds.Ch04
open scoped ContDiff
variable {d k n : ℕ}

lemma smoothNear_open (u : V d → V k) : IsOpen {z | SmoothNear u z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨U,h,m,s⟩
  exact ⟨U,fun _ x => ⟨U,h,x,s⟩,h,m⟩

lemma shift_regular (b : V d → V k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : V k, ‖y‖ < δ ∧ ∀ z, SmoothNear b z → b z = y →
      Function.Surjective (fderiv ℝ b z) := by
  let U := {z | SmoothNear b z}
  have hU : ContDiffOn ℝ ∞ b U := by
    rintro z ⟨D,o,m,c⟩
    exact (c.contDiffAt (o.mem_nhds m)).contDiffWithinAt
  have hn := euclidean_sard d k U b (smoothNear_open b) hU
  have ht : ¬ Metric.ball (0 : V k) δ ⊆ b '' criticalSet U b := by
    intro h
    exact (Metric.measure_ball_pos volume (0 : V k) hδ).ne' (measure_mono_null h hn)
  obtain ⟨y,hy,hm⟩ := not_subset.mp ht
  rw [Metric.mem_ball,dist_zero_right] at hy
  exact ⟨y,hy,fun z hz he => by_contra fun h => hm ⟨z,⟨hz,h⟩,he⟩⟩

lemma perturb {u : V d → V k} (cu : Continuous u)
    {r : V d → ℝ} (cr : ContDiff ℝ ∞ r) (hr : ∀ x, r x ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : V d → V k, Continuous E ∧ (∀ x, ‖E x - u x‖ < δ) ∧
    (∀ x, r x = 0 → E x = u x) ∧
    ∀ x, E x = 0 → (SmoothNear u x ∨ ∀ᶠ t in 𝓝 x, r t = 1) →
      (r x = 0 → Function.Surjective (fderiv ℝ u x)) →
      SmoothNear E x ∧ Function.Surjective (fderiv ℝ E x) := by
  obtain ⟨a,ca,ha,_⟩ := cu.exists_contDiff_approx ⊤ (ε := fun _ => δ/2)
    continuous_const (fun _ => half_pos hδ)
  let A := u + r • (a-u)
  let b := r⁻¹ • A
  obtain ⟨y,hy,reg⟩ := shift_regular b (half_pos hδ)
  let E := fun x => A x - r x • y
  have hA (x) : A x = u x + r x • (a x - u x) := rfl
  refine ⟨E,?_,?_,?_,?_⟩
  · have c := cr.continuous
    have c' := ca.continuous
    unfold E A
    fun_prop
  · intro x
    unfold E
    rw [hA,sub_right_comm,add_sub_cancel_left,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (hr x).1]
    have h := ha x
    rw [dist_eq_norm] at h
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hr x).2)
      ((norm_sub_le _ _).trans_lt (by linarith))
  · intro x hx
    simp [E,hA,hx]
  intro x hx hx' hs
  have sm : SmoothNear A x := by
    rcases hx' with ⟨U,o,m,s⟩|h
    · exact ⟨U,o,m,s.add (cr.contDiffOn.smul (ca.contDiffOn.sub s))⟩
    · obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp h
      exact ⟨U,o,m,ca.contDiffOn.congr (fun z hz => by
        rw [hA,show r z = 1 from hU hz,one_smul,add_sub_cancel])⟩
  obtain ⟨U,o,m,s⟩ := sm
  refine ⟨⟨U,o,m,s.sub (cr.contDiffOn.smul contDiffOn_const)⟩,?_⟩
  have dr := (cr.differentiable (by simp) x).hasFDerivAt
  by_cases h : r x = 0
  · have hm : IsLocalMin r x := Eventually.of_forall fun t => h.symm ▸ (hr t).1
    have su : SmoothNear u x := hx'.resolve_right fun ht => zero_ne_one (h.symm.trans ht.self_of_nhds)
    obtain ⟨V,ov,mv,sv⟩ := su
    have du := ((sv.contDiffAt (ov.mem_nhds mv)).differentiableAt (by simp)).hasFDerivAt
    have dh := (du.add (dr.smul (((ca.differentiable (by simp)) x).hasFDerivAt.sub du))).sub
      (dr.smul_const y)
    have de : fderiv ℝ E x = _ := dh.fderiv
    rw [de,h,hm.fderiv_eq_zero]
    simpa using hs h
  have sb : SmoothNear b x := by
    refine ⟨U ∩ {t | r t ≠ 0},o.inter (isOpen_ne_fun cr.continuous continuous_const),
      ⟨m,h⟩,(cr.contDiffOn.inv (fun _ ht => ht.2)).smul (s.mono inter_subset_left)⟩
  have byx : b x = y := by
    change (r x)⁻¹ • A x = y
    rw [show A x = r x • y from sub_eq_zero.mp hx,inv_smul_smul₀ h]
  have rs := reg x sb byx
  obtain ⟨V,ov,mv,sv⟩ := sb
  have db := ((sv.contDiffAt (ov.mem_nhds mv)).differentiableAt (by simp)).hasFDerivAt
  have he : E =ᶠ[𝓝 x] r • (fun z => b z - y) := by
    filter_upwards [cr.continuous.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds h)]
      with z hz
    change A z - r z • y = r z • ((r z)⁻¹ • A z - y)
    rw [smul_sub,smul_inv_smul₀ (show r z ≠ 0 from hz)]
  rw [((dr.smul (db.sub_const y)).congr_of_eventuallyEq he).fderiv]
  intro v
  obtain ⟨w,hw⟩ := rs ((r x)⁻¹ • v)
  exact ⟨w,by simp [byx,hw,smul_inv_smul₀ h]⟩
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Filter Topology Set FramedCollapseSpec
open Collars (joinTime joinTime_smooth)
open DeformationTrace (headVec tailVal headSmooth tailSmooth headJoin tailJoin)
open scoped unitInterval OnePoint
variable {d k n : ℕ}

lemma near_endpoint {f : Rep d k} (hf : Regular f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : V d, ∀ v : V k, f.map ↑x = ↑v → ‖v‖ < δ →
      SmoothNear (values f) x := by
  let O : Set (S d) := OnePoint.some '' {x | SmoothNear (values f) x}
  have ho : IsOpen O := OnePoint.isOpen_image_coe.mpr (smoothNear_open _)
  have hc := (ho.isClosed_compl.isCompact.image f.map.continuous).isClosed
  have hm : (↑(0 : V k) : S k) ∉ f.map '' Oᶜ := by
    rintro ⟨z,hz,h⟩
    cases z with
    | none => exact OnePoint.infty_ne_coe _ (f.based.symm.trans h)
    | some x => exact hz ⟨x,(value_germ hf ⟨x,h⟩).1,rfl⟩
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    ((hc.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds
      (show (0 : V k) ∈ OnePoint.some ⁻¹' (f.map '' Oᶜ)ᶜ from hm))
  refine ⟨δ,hδ,?_⟩
  intro x v he hv
  have hx : (↑x : S d) ∈ O := by
    by_contra hn
    exact h (show v ∈ Metric.ball (0 : V k) δ by simpa using hv) ⟨↑x,hn,he⟩
  obtain ⟨z,hz,e⟩ := hx
  exact OnePoint.coe_injective e ▸ hz

def adjust (u : S k) (w : V k) : S k :=
  u.elim ∞ fun v => ↑((v + cut v • w) : V k)

lemma adjust_far (u : S k) (w : V k) (h : u = ∞ ∨ 2 ≤ ‖coord u‖) :
    adjust u w = u := by
  cases u with
  | none => rfl
  | some v =>
    have hv : 2 ≤ ‖v‖ := h.resolve_left (OnePoint.coe_ne_infty _)
    have hc : cut v = 0 := max_eq_left (min_le_of_right_le (sub_nonpos.mpr hv))
    change (↑((v + cut v • w) : V k) : S k) = _
    rw [hc,zero_smul,add_zero]
    rfl

lemma adjust_zero (u : S k) : adjust u 0 = u := by
  cases u with
  | none => rfl
  | some v =>
    change (↑((v + cut v • (0 : V k)) : V k) : S k) = _
    rw [smul_zero,add_zero]
    rfl

lemma adjust_near (v w : V k) (h : ‖v‖ < 1) : adjust ↑v (w - trunc ↑v) = ↑w := by
  have hc : cut v = 1 := by unfold cut; rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  change (↑((v + cut v • (w - cut v • v)) : V k) : S k) = _
  simp [hc]

lemma adjust_hit {u : S k} {w : V k} (h : adjust u w = ↑(0 : V k)) :
    ∃ v : V k, u = ↑v ∧ ‖v‖ ≤ ‖w‖ := by
  cases u with
  | none => exact (OnePoint.infty_ne_coe _ h).elim
  | some v =>
    refine ⟨v,rfl,?_⟩
    have e : v + cut v • w = 0 := OnePoint.coe_injective h
    rw [eq_neg_of_add_eq_zero_left e,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cut v from le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))

def clamp (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t
def readSlab (H : C(I × S d,S k)) (x : V (d+1)) := H (clamp (tailVal x), ↑(headVec x))
lemma read_cont (H : C(I × S d,S k)) : Continuous (readSlab H) :=
  H.continuous.comp ((continuous_projIcc.comp (tailSmooth d).continuous).prodMk
    (OnePoint.continuous_coe.comp (headSmooth d).continuous))
lemma read_join (H : C(I × S d,S k)) (t : I) (x : V d) :
    readSlab H (joinTime (x,t.val)) = H (t,↑x) := by
  simp [readSlab,clamp]

def deform (H : C(I × S d,S k)) (D : V (d+1) → V k) (p : I × I × S d) :=
  adjust (H p.2) (p.1.val • D (joinTime (coord p.2.2,p.2.1.val)))

lemma deform_cont (H : C(I × S d,S k)) (hb : ∀ t, H (t,∞) = ∞)
    {D : V (d+1) → V k} (cD : Continuous D) :
    Continuous (deform H D) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have c := (H.continuous.comp continuous_snd).continuousAt (x := p)
  by_cases he : H p.2 = ∞
  · apply c.congr
    have ht : Tendsto (H ∘ Prod.snd) (𝓝 p) (𝓝 ∞) := he ▸ c
    filter_upwards [ht.eventually far] with z hz using (adjust_far _ _ hz).symm
  obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp he
  have hx : p.2.2 ≠ ∞ := fun h => he (by rw [← Prod.eta p.2,h,hb])
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp hx
  have ca := (coord_cont v).comp_of_eq c hv.symm
  have cb := (coord_cont x).comp_of_eq (continuous_snd.snd.continuousAt (x := p)) hx.symm
  let W := fun z : I × I × S d => z.1.val • D (joinTime (coord z.2.2,z.2.1.val))
  have cw : ContinuousAt W p := by
    change ContinuousAt (fun z : I × I × S d => coord z.2.2) p at cb
    have cj := (joinTime_smooth d).continuous
    unfold W
    fun_prop
  apply (OnePoint.continuous_coe.continuousAt.comp
    (ca.add ((cut_cont.continuousAt.comp ca).smul cw))).congr
  filter_upwards [c.eventually (isClosed_singleton.isOpen_compl.mem_nhds he)] with z hz
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
  change (↑((coord (H z.2) + cut (coord (H z.2)) • W z) : V k) : S k) = adjust (H z.2) (W z)
  change (↑w : S k) = H z.2 at hw
  rw [← hw]
  rfl

def weight (t : ℝ) := Real.smoothTransition (16*t-2) * Real.smoothTransition (16*(1-t)-2)

lemma weight_range (t : ℝ) : weight t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
     (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩
lemma weight_ends {t : ℝ} (h : t < 1/8 ∨ 1-1/8 < t) : weight t = 0 := by
  unfold weight
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 16*t-2 ≤ 0),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 16*(1-t)-2 ≤ 0),mul_zero]
lemma weight_inside {t : ℝ} (h : 3/16 < t) (j : t < 1-3/16) : weight t = 1 := by
  unfold weight
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*t-2),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*(1-t)-2),one_mul]

def slabValues (H : C(I × S d,S k)) (x : V (d+1)) := coord (readSlab H x)

def SlabRegular (H : C(I × S d,S k)) :=
  ∀ x, readSlab H x = ↑(0 : V k) →
    SmoothNear (slabValues H) x ∧ Function.Surjective (fderiv ℝ (slabValues H) x)

def timeWeight (x : V (d+1)) := weight (tailVal x)

lemma wt_smooth : ContDiff ℝ (WithTop.some ⊤) (timeWeight (d := d)) := by
  have := tailSmooth d
  unfold timeWeight weight
  fun_prop

lemma head_deriv (x v : V (d+1)) : fderiv ℝ headVec x v = headVec v := by
  let L : V (d+1) →ₗ[ℝ] V d := ⟨⟨headVec,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact DFunLike.congr_fun (L.toContinuousLinearMap.hasFDerivAt (x := x)).fderiv v

lemma pull_head {g : V d → V k} {x : V (d+1)} (h : SmoothNear g (headVec x)) :
    SmoothNear (g ∘ headVec) x ∧
    ∀ v, fderiv ℝ (g ∘ headVec) x v = fderiv ℝ g (headVec x) (headVec v) := by
  obtain ⟨U,ho,hx,sm⟩ := h
  refine ⟨⟨headVec ⁻¹' U, ho.preimage (headSmooth d).continuous,hx,
    sm.comp (headSmooth d).contDiffOn (mapsTo_preimage _ _)⟩,?_⟩
  intro v
  rw [fderiv_comp _ ((sm.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    ((headSmooth d).differentiable (by simp) x),ContinuousLinearMap.comp_apply,head_deriv]

lemma trunc_small {v : V k} (hv : ‖v‖ < 1) : trunc (↑v : S k) = v := by
  have hc : cut v = 1 := by unfold cut; rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  change cut v • v = _
  rw [hc,one_smul]

lemma near_small {H : C(I × S d,S k)} {x : V (d+1)} {v : V k}
    (e : readSlab H x = ↑v) (hv : ‖v‖ < 1) :
    ∀ᶠ z in 𝓝 x, ∃ w : V k, readSlab H z = ↑w ∧ ‖w‖ < 1 := by
  have h := OnePoint.isOpen_image_coe.mpr (Metric.isOpen_ball (x := (0 : V k)) (ε := 1))
  have hm : readSlab H x ∈ OnePoint.some '' Metric.ball (0 : V k) 1 :=
    ⟨v,by simpa using hv,e.symm⟩
  filter_upwards [(read_cont H).continuousAt.eventually (h.eventually_mem hm)]
    with z hz
  obtain ⟨w,hw,he⟩ := hz
  exact ⟨w,he.symm,by simpa using hw⟩

lemma end_regular {H : C(I × S d,S k)} {x : V (d+1)} {v : V k}
    (e : readSlab H x = ↑v) (hv : ‖v‖ < 1)
    {f : Rep d k} (hf : Regular f)
    (h : ∀ᶠ z in 𝓝 x, readSlab H z = f.map ↑(headVec z))
    (sm : SmoothNear (values f) (headVec x)) :
    SmoothNear (trunc ∘ readSlab H) x ∧
    ((trunc ∘ readSlab H) x = 0 → Function.Surjective (fderiv ℝ (trunc ∘ readSlab H) x)) := by
  have eq : trunc ∘ readSlab H =ᶠ[𝓝 x] values f ∘ headVec := by
    filter_upwards [near_small e hv,h] with z hz he
    obtain ⟨w,hw,hs⟩ := hz
    simp only [Function.comp_apply,values,← he,hw,trunc_small hs]
    rfl
  obtain ⟨s,ds⟩ := pull_head sm
  refine ⟨near_congr s eq,?_⟩
  intro hz
  have hz' : f.map ↑(headVec x) = ↑(0 : V k) := by
    rw [← h.self_of_nhds,e,OnePoint.coe_eq_coe]
    simpa only [Function.comp_apply,e,trunc_small hv] using hz
  intro y
  obtain ⟨w,hw⟩ := (value_germ hf ⟨headVec x,hz'⟩).2.1 y
  refine ⟨joinTime (w,0),?_⟩
  rw [eq.fderiv_eq,ds,headJoin]
  exact hw

lemma collar_left {H : C(I × S d,S k)} {x : V (d+1)}
    {f : Rep d k} {ε : ℝ} (he : 0 < ε)
    (h : ∀ t : I, ∀ y, t.val < ε → H (t,y) = f.map y) (hx : tailVal x < ε) :
    ∀ᶠ z in 𝓝 x, readSlab H z = f.map ↑(headVec z) := by
  filter_upwards [(tailSmooth d).continuous.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  apply h
  change max 0 (min 1 (tailVal z)) < ε
  exact max_lt he (lt_of_le_of_lt (min_le_right _ _) hz)

lemma collar_right {H : C(I × S d,S k)} {x : V (d+1)}
    {f : Rep d k} {ε : ℝ} (he : 0 < ε)
    (h : ∀ t : I, ∀ y, 1-ε < t.val → H (t,y) = f.map y) (hx : 1-ε < tailVal x) :
    ∀ᶠ z in 𝓝 x, readSlab H z = f.map ↑(headVec z) := by
  filter_upwards [(tailSmooth d).continuous.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  apply h
  change 1-ε < max 0 (min 1 (tailVal z))
  exact lt_of_lt_of_le (lt_min (by linarith) hz) (le_max_right _ _)

def Fixed (d : ℕ) : Set (I × S d) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞}
def Ends (f g : Rep d k) (H : C(I × S d,S k)) (ε : ℝ) :=
  ∀ t : I, ∀ x, (t.val < ε → H (t,x) = f.map x) ∧
    (1-ε < t.val → H (t,x) = g.map x)

lemma perturb_slab {f g : Rep d k} (hf : Regular f) (hg : Regular g)
    {H : C(I × S d,S k)} (hh : Hom f g H) (hend : Ends f g H (1/4)) :
    ∃ K, Hom f g K ∧ H.HomotopicRel K (Fixed d) ∧ Ends f g K (1/8) ∧ SlabRegular K := by
  obtain ⟨a,ha,fa⟩ := near_endpoint hf
  obtain ⟨b,hb,gb⟩ := near_endpoint hg
  let δ := min 1 (min a b)
  have hd : 0 < δ := lt_min zero_lt_one (lt_min ha hb)
  let u := trunc ∘ readSlab H
  have cu : Continuous u := trunc_cont.comp (read_cont H)
  obtain ⟨E,cE,approx,fix,reg⟩ := perturb cu wt_smooth (fun _ => weight_range _) hd
  let D := E - u
  have cD : Continuous D := cE.sub cu
  let K : C(I × S d,S k) := ⟨fun p => deform H D (1,p),
    (deform_cont H hh.1 cD).comp (continuous_const.prodMk continuous_id)⟩
  have D0 (t : I) (h : t.val < 1/8 ∨ 1-1/8 < t.val) (y : V d) :
      D (joinTime (y,t.val)) = 0 := by
    apply sub_eq_zero.mpr
    exact fix _ (by unfold timeWeight; rw [tailJoin]; exact weight_ends h)
  have Dp (s t : I) (x : S d) (h : t.val < 1/8 ∨ 1-1/8 < t.val) :
      deform H D (s,t,x) = H (t,x) := by
    change adjust (H (t,x)) (s.val • D (joinTime (coord x,t.val))) = _
    rw [D0 t h,smul_zero,adjust_zero]
  have hp (s t : I) : deform H D (s,t,∞) = ∞ := by
    unfold deform
    dsimp only
    rw [hh.1]
    rfl
  refine ⟨K,⟨hp 1,fun x => (Dp 1 0 x (Or.inl (by norm_num))).trans (hh.2.1 x),
    fun x => (Dp 1 1 x (Or.inr (by norm_num))).trans (hh.2.2 x)⟩,?_,?_,?_⟩
  · refine ⟨{ toFun := deform H D
              continuous_toFun := deform_cont H hh.1 cD
              map_zero_left := ?_
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    · intro p
      simp [deform,adjust_zero]
    · rintro s ⟨t,x⟩ hx
      change t = 0 ∨ t = 1 ∨ x = ∞ at hx
      rcases hx with rfl|rfl|rfl
      · exact Dp s _ x (Or.inl (by norm_num))
      · exact Dp s _ x (Or.inr (by norm_num))
      · exact (hp s t).trans (hh.1 t).symm
  · exact fun t x => ⟨fun h => (Dp 1 t x (.inl h)).trans ((hend t x).1 (by linarith)),
      fun h => (Dp 1 t x (.inr h)).trans ((hend t x).2 (by linarith))⟩
  have eq (x : V (d+1)) : readSlab K x = adjust (readSlab H x) (D x) := by
    change adjust (readSlab H x) ((1:ℝ) • D (joinTime (headVec x,(clamp (tailVal x)).val))) = _
    rw [one_smul]
    by_cases m : tailVal x ∈ Icc (0:ℝ) 1
    · rw [show (clamp (tailVal x)).val = tailVal x from congrArg Subtype.val
        (projIcc_of_mem zero_le_one m),show joinTime (headVec x,tailVal x) = x from Fin.snoc_init_self _]
    have h : tailVal x < 1/8 ∨ 1-1/8 < tailVal x := by
      simp only [mem_Icc,not_and_or,not_le] at m
      rcases m with m|m <;> [left;right] <;> linarith
    have hc : (clamp (tailVal x)).val < 1/8 ∨ 1-1/8 < (clamp (tailVal x)).val := by
      change max 0 (min 1 (tailVal x)) < 1/8 ∨ 1-1/8 < max 0 (min 1 (tailVal x))
      rcases h with h|h
      · exact .inl (max_lt (by norm_num) ((min_le_right _ _).trans_lt h))
      · exact .inr ((lt_min (by norm_num) h).trans_le (le_max_right _ _))
    rw [D0 _ hc,show D x = 0 from sub_eq_zero.mpr (fix x (weight_ends h))]
  intro x hx
  obtain ⟨v,hv,hm⟩ := adjust_hit ((eq x).symm.trans hx)
  have hδ : ‖v‖ < δ := hm.trans_lt (approx x)
  obtain ⟨h1,h2,h3⟩ := (lt_min_iff.mp hδ).imp_right lt_min_iff.mp
  have agree : ∀ᶠ z in 𝓝 x, readSlab K z = ↑(E z) := by
    filter_upwards [near_small hv h1] with z hz
    obtain ⟨w,hw,hs⟩ := hz
    rw [eq]
    change adjust (readSlab H z) (E z - trunc (readSlab H z)) = _
    rw [hw,adjust_near _ _ hs]
  have ex := OnePoint.coe_injective (agree.self_of_nhds.symm.trans hx)
  have he : slabValues K =ᶠ[𝓝 x] E := agree.mono fun z hz => congrArg coord hz
  suffices SmoothNear E x ∧ Function.Surjective (fderiv ℝ E x) from
    ⟨near_congr this.1 he,by rw [he.fderiv_eq];exact this.2⟩
  by_cases l : tailVal x < 1/4
  · have el := collar_left (f := f) (H := H) (by norm_num : (0:ℝ)<1/4)
      (fun t y => (hend t y).1) l
    obtain ⟨s,j⟩ := end_regular hv h1 hf el (fa _ _ (el.self_of_nhds.symm.trans hv) h2)
    exact reg x ex (.inl s) (fun h => j ((fix x h).symm.trans ex))
  by_cases r : 1-1/4 < tailVal x
  · have er := collar_right (f := g) (H := H) (by norm_num : (0:ℝ)<1/4)
      (fun t y => (hend t y).2) r
    obtain ⟨s,j⟩ := end_regular hv h1 hg er (gb _ _ (er.self_of_nhds.symm.trans hv) h3)
    exact reg x ex (.inl s) (fun h => j ((fix x h).symm.trans ex))
  have ev : ∀ᶠ z in 𝓝 x, timeWeight z = 1 := by
    filter_upwards [(tailSmooth d).continuous.continuousAt.eventually
      (lt_mem_nhds (by linarith : 3/16 < tailVal x)),
      (tailSmooth d).continuous.continuousAt.eventually
      (gt_mem_nhds (by linarith : tailVal x < 1-3/16))] with z h j
    exact weight_inside h j
  exact reg x ex (.inr ev) (fun h => (zero_ne_one (h.symm.trans ev.self_of_nhds)).elim)
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Filter Topology Set FramedCollapseSpec
open Collars (joinTime joinTime_smooth)
open DeformationTrace (headVec tailVal headSmooth tailSmooth headJoin tailJoin reflect reflects refSmooth twice)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open scoped unitInterval OnePoint
variable {d k n : ℕ} {H : C(I × S d,S k)}

lemma rejoin (x : V (d+1)) : joinTime (headVec x,tailVal x) = x := Fin.snoc_init_self _

def hits (H : C(I × S d,S k)) : Set (V (d+1)) :=
  {x | tailVal x ∈ I ∧ readSlab H x = ↑(0 : V k)}

lemma hits_compact (hb : ∀ t, H (t,∞) = ∞) : IsCompact (hits H) := by
  let U := {p : I × V d | H (p.1,↑p.2) = ↑(0 : V k)}
  have hc : IsCompact U := by
    let i : I × V d → I × S d := Prod.map id OnePoint.some
    have hi : IsEmbedding i := (Homeomorph.refl _).isEmbedding.prodMap
      OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [hi.isCompact_iff]
    have eq : i '' U = H ⁻¹' {(↑(0 : V k) : S k)} := by
      ext ⟨t,p⟩
      constructor
      · rintro ⟨z,hz,e⟩
        exact e ▸ (show i z ∈ H ⁻¹' {(↑(0 : V k) : S k)} from hz)
      · intro h
        cases p with
        | none => exact (OnePoint.infty_ne_coe _ ((hb t).symm.trans h)).elim
        | some v => exact ⟨(t,v),h,rfl⟩
    rw [eq]
    exact (isClosed_singleton.preimage H.continuous).isCompact
  have e : hits H = (fun p : I × V d => joinTime (p.2,p.1.val)) '' U := by
    ext z
    constructor
    · rintro ⟨ht,hz⟩
      let t : I := ⟨tailVal z,ht⟩
      refine ⟨(t,headVec z),?_,rejoin z⟩
      change H (t,↑(headVec z)) = _
      rw [← read_join]
      exact (congrArg (readSlab H) (rejoin z)).trans hz
    · rintro ⟨⟨t,x⟩,hx,rfl⟩
      exact ⟨by rw [tailJoin]; exact t.property,(read_join H t x).trans hx⟩
  rw [e]
  exact hc.image ((joinTime_smooth d).continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))

def Patch (n : ℕ) (H : C(I × S d,S k)) (x : hits H) :=
  ∃ e ∈ sheets (hits H) (n+1) .halfSpace, x ∈ e.source ∧
    (tailVal (e x).val = 0 ↔ tailVal x.val = 0 ∨ tailVal x.val = 1)

lemma middle_patch (h : d = n+k) (hr : SlabRegular H) (x : hits H)
    (hi : 0 < tailVal x.val ∧ tailVal x.val < 1) : Patch n H x := by
  obtain ⟨sm,hs⟩ := hr _ x.property.2
  have he : ∀ᶠ z in 𝓝 x.val, z ∈ hits H ↔ slabValues H z = 0 := by
    filter_upwards [near_small x.property.2 (by simp),
      (tailSmooth d).continuous.continuousAt.eventually (lt_mem_nhds hi.1),
      (tailSmooth d).continuous.continuousAt.eventually (gt_mem_nhds hi.2)] with z hz h1 h2
    obtain ⟨v,hv,_⟩ := hz
    change (tailVal z ∈ I ∧ readSlab H z = _) ↔ coord (readSlab H z) = _
    rw [hv,OnePoint.coe_eq_coe,and_iff_right (show tailVal z ∈ I from ⟨h1.le,h2.le⟩)]
    rfl
  obtain ⟨P,G,cG,hg,ht⟩ := regular_graph (n := n+1) (by omega) x _ sm hs he
  let v : V (n+1) := (fun _ => 1) - P x.val
  let p := fun y => P y + v
  let q : V (n+1) → V (n+1) := fun y => y - v
  have cq : ContDiff ℝ (WithTop.some ⊤) q := contDiff_id.sub contDiff_const
  have cp : ContDiff ℝ (WithTop.some ⊤) p := P.contDiff.add contDiff_const
  have e : q (p x.val) = P x.val := add_sub_cancel_right _ _
  have eq : tailVal (p x.val) = 1 := by simp [tailVal,p,v]
  have cg : SmoothNear (G ∘ q) (p x.val) := by
    obtain ⟨U,o,m,c⟩ := cG
    refine ⟨q ⁻¹' U,o.preimage cq.continuous,by rwa [mem_preimage,e],
      c.comp cq.contDiffOn (mapsTo_preimage _ _)⟩
  have l : ∀ᶠ y : hits H in 𝓝 x, p y.val ∈ modelSet (n+1) .halfSpace ∧
      G (q (p y.val)) = y.val := by
    have hn := ((tailSmooth n).continuous.comp (cp.continuous.comp continuous_subtype_val)).continuousAt
      (x := x)
    filter_upwards [hg,hn.eventually (lt_mem_nhds (by rw [eq]; norm_num : 0 < tailVal (p x.val)))]
      with y hy hz
    exact ⟨le_of_lt hz,by simp [p,q,hy]⟩
  have r : ∀ᶠ y in 𝓝 (p x.val), G (q y) ∈ hits H ∧ p (G (q y)) = y := by
    rw [← e] at ht
    filter_upwards [cq.continuous.continuousAt.eventually ht] with y hy
    exact ⟨hy.1,by unfold p; rw [hy.2]; exact sub_add_cancel _ _⟩
  obtain ⟨a,ha,ma,ea⟩ := sheet_exists x p (G ∘ q) cp cg l (r.mono fun _ hy _ => hy)
  refine ⟨a,ha,ma,?_⟩
  rw [ea,eq]
  exact iff_of_false one_ne_zero (by rintro (e|e) <;> linarith)

lemma end_patch (h : d = n+k) (x : hits H) {f : Rep d k} (hf : Regular f)
    (b : Bool) (hx : reflect b (tailVal x.val) = 0)
    (hc : ∀ᶠ z in 𝓝 x.val, readSlab H z = f.map ↑(headVec z)) : Patch n H x := by
  let y : zeros f := ⟨headVec x.val,hc.self_of_nhds.symm.trans x.property.2⟩
  obtain ⟨sm,hs,_,he⟩ := value_germ hf y
  obtain ⟨P,G,cG,hg,ht⟩ := regular_graph h y _ sm hs he
  let p (z : V (d+1)) := joinTime (P (headVec z),reflect b (tailVal z))
  let q (t : V (n+1)) := joinTime (G (headVec t),reflect b (tailVal t))
  have hpx : headVec (p x.val) = P y.val := headJoin _ _
  have hpt : tailVal (p x.val) = 0 := (tailJoin _ _).trans hx
  have hy : q (p x.val) = x.val := by
    unfold q
    rw [hpx,hg.self_of_nhds]
    unfold p
    rw [tailJoin,twice]
    exact rejoin x.val
  have cp : ContDiff ℝ (WithTop.some ⊤) p := (joinTime_smooth n).comp
    ((P.contDiff.comp (headSmooth d)).prodMk ((refSmooth b).comp (tailSmooth d)))
  have cq : SmoothNear q (p x.val) := by
    obtain ⟨U,o,m,c⟩ := cG
    refine ⟨headVec ⁻¹' U,o.preimage (headSmooth n).continuous,by rwa [mem_preimage,hpx],
      (joinTime_smooth d).comp_contDiffOn
        ((c.comp (headSmooth n).contDiffOn (mapsTo_preimage _ _)).prodMk
          ((refSmooth b).comp (tailSmooth n)).contDiffOn)⟩
  have cq' : ContinuousAt q (p x.val) := by
    obtain ⟨_,o,m,c⟩ := cq
    exact c.continuousOn.continuousAt (o.mem_nhds m)
  have hleft : ∀ᶠ z : hits H in 𝓝 x, p z.val ∈ modelSet (n+1) .halfSpace ∧ q (p z.val) = z.val := by
    rw [nhds_subtype] at hg
    obtain ⟨D,hD,hd⟩ := hg
    filter_upwards [continuous_subtype_val.continuousAt.eventually hc,
      ((headSmooth d).continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hD]
      with z hz hD'
    let w : zeros f := ⟨headVec z.val,hz.symm.trans z.property.2⟩
    have eg : G (P (headVec z.val)) = headVec z.val := hd (a := w) hD'
    constructor
    · change 0 ≤ tailVal (p z.val)
      unfold p
      rw [tailJoin]
      exact (reflects b z.property.1).1
    · simp only [p,q,headJoin,tailJoin,twice,eg,rejoin]
  have hright : ∀ᶠ t in 𝓝 (p x.val), t ∈ modelSet (n+1) .halfSpace →
      q t ∈ hits H ∧ p (q t) = t := by
    rw [← hy] at hc
    rw [← hpx] at ht
    filter_upwards [cq'.eventually hc,(headSmooth n).continuous.continuousAt.eventually ht,
      (tailSmooth n).continuous.continuousAt.eventually
        (gt_mem_nhds (by rw [hpt]; norm_num : tailVal (p x.val) < 1))] with t ec et htl
    intro htm
    refine ⟨⟨?_,ec.trans ?_⟩,?_⟩
    · unfold q
      rw [tailJoin]
      exact reflects b ⟨htm,htl.le⟩
    · unfold q
      rw [headJoin]
      exact et.1
    · simp only [p,q,headJoin,tailJoin,twice,et.2,rejoin]
  obtain ⟨e,a,m,eq⟩ := sheet_exists x p q cp cq hleft hright
  refine ⟨e,a,m,?_⟩
  rw [eq,hpt]
  simp only [true_iff]
  cases b <;> simp [reflect] at hx <;> [left;right] <;> linarith

variable {f g : Rep d k} (h : d = n+k) (hf : Regular f) (hg : Regular g)
  (hh : Hom f g H) (he : Ends f g H (1/8)) (hr : SlabRegular H)
include h hf hg he hr in
lemma hit_patch (x : hits H) : Patch n H x := by
  obtain ⟨l,r⟩ := x.property.1
  rcases l.eq_or_lt with l|l
  · exact end_patch h x hf false l.symm (collar_left (by norm_num : (0:ℝ)<1/8)
      (fun t y => (he t y).1) (by rw [← l];norm_num))
  rcases r.eq_or_lt with r|r
  · exact end_patch h x hg true (by simp [reflect,r]) (collar_right (by norm_num : (0:ℝ)<1/8)
      (fun t y => (he t y).2) (by rw [r];norm_num))
  exact middle_patch h hr x ⟨l,r⟩

include h hf hg he hr in
lemma hit_atlas : IsAtlas (sheets (hits H) (n+1) .halfSpace) := by
  intro x
  obtain ⟨e,a,b,_⟩ := hit_patch h hf hg he hr x
  exact ⟨e,a,b⟩

abbrev hitManifold := locus (Collars.lastModel n) (Collars.lastModel_val n)
  (hit_atlas h hf hg he hr)

lemma hit_boundary (x : hits H) :
    x ∈ (hitManifold h hf hg he hr).model.boundary (hitManifold h hf hg he hr).carrier ↔
      tailVal x.val = 0 ∨ tailVal x.val = 1 := by
  obtain ⟨e,a,m,t⟩ := hit_patch h hf hg he hr x
  exact (TraceGlue.boundary_eq (hitManifold h hf hg he hr) x).symm.trans ((Collars.fromAtlas_boundary
    (Collars.lastModel n) (Collars.lastModel_val n) _ (sheets_smooth (hit_atlas h hf hg he hr))
      a m).trans t)

def preimageTrace (hh : Hom f g H) : Trace .framed n Unit :=
  let W := hitManifold h hf hg he hr
  let j : W → V (d+1) := fun x : hits H => x.val
  let L (x : W) := fderiv ℝ (slabValues H) (j x)
  have hs (x : W) : Function.Surjective (L x) := (hr _ x.property.2).2
  have cL : Continuous L := near_deriv_cont (s := hits H) (fun x => (hr _ x.property.2).1)
  have hj : Embedded W j := locus_embedding _ _ _
  have ej : (fun x : W => Fin.snoc (headVec (j x)) (tailVal (j x))) = j :=
    funext fun x => rejoin (j x)
  { W := W
    dim := rfl
    compact := isCompact_iff_compactSpace.mp (hits_compact hh.1)
    label := ⟨fun _ => (),continuous_const⟩
    r := k
    d := d
    q := k
    size := h
    fits := le_rfl
    unitaryStage := by simp
    framedStage := fun _ => rfl
    space := fun x => headVec (j x)
    height := fun x => tailVal (j x)
    interval := fun x => x.property.1
    boundary := hit_boundary h hf hg he hr
    embedded := ej.symm ▸ hj
    data := fun x => byDerivative (L x) (hs x)
    normal := by
      intro x
      rw [ej]
      exact normal_derivative hj (show d+1 = (n+1)+k by omega) x (slabValues H)
        (hr _ x.property.2).1 (hs x) (Eventually.of_forall fun y => congrArg coord y.property.2)
    regular := derivative_family cL hs }


lemma trace_zero : Traces H (preimageTrace h hf hg he hr hh) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · ext ⟨t,x⟩
    constructor
    · intro hx
      let w : hits H := ⟨joinTime (x,t.val),⟨by rw [tailJoin]; exact t.property,
        (read_join H t x).trans hx⟩⟩
      exact ⟨w,Prod.ext (Subtype.ext (tailJoin _ _)) (headJoin _ _)⟩
    · rintro ⟨w,hw⟩
      have mt := congrArg (fun p : I × V d => p.1.val) hw
      have mx := congrArg Prod.snd hw
      change tailVal w.val = t.val at mt
      change headVec w.val = x at mx
      have eq : joinTime (x,t.val) = w.val := by rw [← mt,← mx,rejoin]
      change H (t,↑x) = _
      rw [← read_join,eq]
      exact w.property.2
  · intro w
    change ∃ u : V (d+1) → V k, SmoothNear u (joinTime (headVec w.val,tailVal w.val)) ∧ _
    rw [rejoin]
    refine ⟨slabValues H,(hr _ w.property.2).1,?_,?_⟩
    · let p : I × V d := (⟨tailVal w.val,w.property.1⟩,headVec w.val)
      have c : Continuous (fun z : I × V d => H (z.1,↑z.2)) :=
        H.continuous.comp (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))
      have hn : H (p.1,↑p.2) ≠ ∞ := by
        rw [← read_join,show joinTime (p.2,p.1.val) = w.val from rejoin _,w.property.2]
        exact OnePoint.coe_ne_infty _
      filter_upwards [(c.continuousAt (x := p)).eventually
        (isClosed_singleton.isOpen_compl.mem_nhds hn)] with y hy
      obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp hy
      change H (y.1,↑y.2) = ↑(coord (readSlab H (joinTime (y.2,y.1.val))))
      rw [read_join,← hv]
      rfl
    · intro u
      change fderiv ℝ (slabValues H) (joinTime (headVec w.val,tailVal w.val)) _ = _
      rw [rejoin]
      rfl

lemma framed_carries {r q p : ℕ} (a : Datum .framed r p q)
    (hd : p = d) (hk : r = k) (hq : q = k)
    (L : V (d+1) →L[ℝ] V k) (hs : Function.Surjective L)
    (hm : ∀ u : a.normal, joinTime (resize hd u.val,0) ∈ (row L).range)
    (heq : ∀ u : a.normal, L (joinTime (resize hd u.val,0)) = resize hq (a.iso u).val) :
    Carries a (byDerivative L hs) (fun v => Fin.snoc (resize hd v) 0) (resize hq) := by
  subst r q p
  let i : a.normal →ₗ[ℝ] (row L).range :=
    { toFun := fun v => ⟨joinTime (v.val,0),hm v⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        ext j
        cases j using Fin.lastCases <;> simp [joinTime]
      map_smul' := by
        intro c u
        apply Subtype.ext
        ext j
        cases j using Fin.lastCases <;> simp [joinTime] }
  have hi : Function.Injective i := by
    intro v w e
    have e' : joinTime (v.val,0) = joinTime (w.val,0) := congrArg Subtype.val e
    apply Subtype.ext
    simpa using congrArg headVec e'
  have dim := a.iso.finrank_eq.trans a.plane.rank
  have dim' : Module.finrank ℝ (row L).range = k := by
    rw [(normalEquiv L hs).finrank_eq];simp [V]
  let e := LinearEquiv.ofBijective i ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim.trans dim'.symm)).mp hi⟩
  refine ⟨rfl,fun v => ⟨i v,rfl,heq v⟩,?_⟩
  intro u
  refine ⟨u.map e,?_,rfl,fun j => congrArg Subtype.val (Module.Basis.map_apply u e j)⟩
  unfold orient
  rw [a.plane.unsigned (fun h => by cases h)]
  rfl

lemma extracted_orthogonal {A : F n} {f : Rep d k} (ha : Extracts f A)
    (rf : Regular f) (hd : A.d = d) (x : A.M) (u : (A.data x).normal)
    (w : V d) (hw : fderiv ℝ (values f) (resize hd (A.emb x)) w = 0) :
    resize hd u.val ⬝ᵥ w = 0 := by
  subst d
  obtain ⟨_,hk,eq,_⟩ := ha
  have m (y : A.M) : A.emb y ∈ zeros f := by
    change A.emb y ∈ {z : V A.d | f.map ↑z = ↑(0 : V k)}
    rw [eq]
    exact ⟨y,rfl⟩
  obtain ⟨sm,hs,_⟩ := value_germ rf ⟨_,m x⟩
  have hz : ∀ᶠ y in 𝓝 x, values f (A.emb y) = 0 :=
    Eventually.of_forall fun y => congrArg coord
      (show f.map ↑(A.emb y) = ↑(0 : V k) from m y)
  have hdim : A.d = A.M.dim + k := by rw [A.size,A.dim,hk]
  have hn := normal_derivative A.embedded hdim x (values f) sm hs hz
  have hu := (hn u.val).mpr ((A.normal x u.val).mp u.property)
  exact (row_iff _ hs _).mp hu w hw

lemma end_carries {A : F n} {p : Rep d k} (ha : Extracts p A)
    (rf : Regular p) (hd : A.d = d) (hq : A.q = k)
    (x : A.M) (z : V (d+1)) (hz : headVec z = resize hd (A.emb x))
    (hc : ∀ᶠ y in 𝓝 z, readSlab H y = p.map ↑(headVec y))
    (hs : Function.Surjective (fderiv ℝ (slabValues H) z)) :
    Carries (A.data x) (byDerivative _ hs)
      (fun v => Fin.snoc (resize hd v) 0) (resize hq) := by
  have eq : slabValues H =ᶠ[𝓝 z] values p ∘ headVec :=
    hc.mono fun _ hy => congrArg coord hy
  have ha' := ha
  obtain ⟨_,hk,em,a⟩ := ha
  have mx : headVec z ∈ zeros p := by
    unfold zeros
    rw [em]
    exact ⟨x,hz.symm⟩
  obtain ⟨sm,_,_⟩ := value_germ rf ⟨_,mx⟩
  have deriv (v : V (d+1)) : fderiv ℝ (slabValues H) z v =
      fderiv ℝ (values p) (resize hd (A.emb x)) (headVec v) := by
    rw [eq.fderiv_eq,(pull_head sm).2,hz]
  apply framed_carries _ hd hk hq _ hs
  · intro u
    apply (row_iff _ hs _).mpr
    intro w hw
    rw [deriv] at hw
    have e := extracted_orthogonal ha' rf hd x u _ hw
    unfold dotProduct
    rw [Fin.sum_univ_castSucc]
    simp only [joinTime,Fin.snoc_last,zero_mul,add_zero,Fin.snoc_castSucc]
    exact e
  · intro u
    obtain ⟨G,eg,_,fr⟩ := a x
    have g : values p =ᶠ[𝓝 (resize hd (A.emb x))] G :=
      eg.mono fun _ hy => congrArg coord hy
    rw [deriv,headJoin,g.fderiv_eq]
    exact fr u

lemma end_collar {A : F n} {p : Rep d k} (ha : Extracts p A)
    (rf : Regular p) (i : ℝ)
    (hc : ∀ x : V (d+1), |tailVal x - i| < 1/8 →
      ∀ᶠ y in 𝓝 x, readSlab H y = p.map ↑(headVec y)) :
    Collar (preimageTrace h hf hg he hr hh) A i := by
  have ha' := ha
  obtain ⟨hd,hk,eq,_⟩ := ha
  have hq := (A.framedStage rfl).trans hk
  refine ⟨1/8,by norm_num,by norm_num,hd,hq,hk,?_⟩
  intro t ht hti
  constructor
  · intro w hw
    change tailVal w.val = t at hw
    have e := (hc w.val (by rwa [hw])).self_of_nhds
    have m : headVec w.val ∈ range (resize hd ∘ A.emb) := by
      rw [← eq]
      exact e.symm.trans w.property.2
    obtain ⟨x,hx⟩ := m
    exact ⟨x,hx.symm⟩
  · intro x
    let z := joinTime (resize hd (A.emb x),t)
    have m := hc z (by unfold z; rwa [tailJoin])
    have mv : headVec z ∈ zeros p := by
      unfold zeros z
      rw [eq,headJoin]
      exact ⟨x,rfl⟩
    let w : hits H := ⟨z,⟨by unfold z; rwa [tailJoin],m.self_of_nhds.trans mv⟩⟩
    exact ⟨w,tailJoin _ _,headJoin _ _,Subsingleton.elim _ _,
      end_carries ha' rf hd hq x z (headJoin _ _) m (hr _ w.property.2).2⟩

theorem relativeLaw : FramedCollapseSpec.relativeLaw := by
  intro n d k f g A B hf hg ha hb H hh
  obtain ⟨H',hh',p,e⟩ := collar_homotopy hh
  obtain ⟨K,hk,q,en,reg⟩ := perturb_slab hf hg hh' e
  obtain ⟨hd,hr,_⟩ := id ha
  have h : d = n+k := hd.symm.trans (A.size.trans (congrArg (n+·) hr))
  refine ⟨K,hk,p.trans q,⟨1/8,by norm_num,en⟩,preimageTrace h hf hg en reg hk,
    trace_zero h hf hg hk en reg,?_,?_⟩
  · apply end_collar _ _ _ _ _ _ ha hf
    intro x hx
    exact collar_left (by norm_num : (0:ℝ)<1/8) (fun t y => (en t y).1)
      (by linarith [(abs_lt.mp hx).2])
  · apply end_collar _ _ _ _ _ _ hb hg
    intro x hx
    exact collar_right (by norm_num : (0:ℝ)<1/8) (fun t y => (en t y).2)
      (by linarith [(abs_lt.mp hx).1])
end IndexGeometry.TOP05.FramedCollapse


namespace IndexGeometry.TOP05.FramedCollapse
theorem zeroLaw : FramedCollapseSpec.zeroLaw := zero_of_relative relativeLaw
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Filter Topology Set
open IsotopyLift (Eu flat gram_unit)
variable {d k n q : ℕ} {X : Type} [TopologicalSpace X]

def resizeEquiv {i j : ℕ} (h : i = j) : V i ≃ₗ[ℝ] V j := by subst j; exact LinearEquiv.refl _ _
def coordIso (a : Datum .framed k d q) (h : q = k) : a.normal ≃ₗ[ℝ] V k :=
  let e : a.plane.space ≃ₗ[ℝ] V q :=
    (LinearEquiv.ofEq _ _ (a.plane.standard rfl).2).trans Submodule.topEquiv
  (a.iso.trans e).trans (resizeEquiv h)

lemma coordIso_val (a : Datum .framed k d q) (h : q = k) (u : a.normal) :
    coordIso a h u = resize h (a.iso u).val := by subst q; rfl

def frame (a : Datum .framed k d q) (h : q = k) : V k →L[ℝ] V d :=
  (a.normal.subtype.comp (coordIso a h).symm.toLinearMap).toContinuousLinearMap

lemma frame_inj (a : Datum .framed k d q) (h : q = k) :
    Function.Injective (frame a h) :=
  Subtype.val_injective.comp (coordIso a h).symm.injective

lemma frame_range (a : Datum .framed k d q) (h : q = k) (v : V d) :
    (∃ w, frame a h w = v) ↔ v ∈ a.normal := by
  refine ⟨?_,fun hv => ⟨coordIso a h ⟨v,hv⟩,congrArg Subtype.val
    ((coordIso a h).symm_apply_apply _)⟩⟩
  rintro ⟨w,rfl⟩
  exact ((coordIso a h).symm w).property

lemma inverse_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : X → E →L[ℝ] E} (c : Continuous A) (hu : ∀ x, IsUnit (A x)) :
    Continuous (fun x => Ring.inverse (A x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ci : ContinuousAt Ring.inverse (A x) := by
    obtain ⟨u,e⟩ := hu x
    rw [← e]
    exact NormedRing.inverse_continuousAt u
  exact ci.comp c.continuousAt

lemma frame_cont {F : X → Datum .framed k d q} (h : q = k) (hf : Family F) :
    Continuous (fun x => frame (F x) h) := by
  subst q
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,o,m,b,c1,c2,_⟩ := hf x
  let B (y : U) := ((F y.val).normal.subtype.comp (b y).equivFun.symm.toLinearMap).toContinuousLinearMap
  let J (y : U) := ((b y).equivFun.symm.trans (coordIso (F y.val) rfl)).toContinuousLinearEquiv
  let A (y : U) := (J y).toContinuousLinearMap
  have cb : Continuous B := by
    rw [continuous_clm_apply]
    intro v
    have e (y : U) : B y v = ∑ i, v i • (b y i).val := by
      change (F y.val).normal.subtype ((b y).equivFun.symm v) = _
      rw [Module.Basis.equivFun_symm_apply,map_sum]
      simp
    simp_rw [e]
    exact continuous_finsetSum _ fun i _ => (continuous_const (y := v i)).smul (c1 i)
  have ca : Continuous A := by
    rw [continuous_clm_apply]
    intro v
    have e (y : U) : A y v = ∑ i, v i • ((F y.val).iso (b y i)).val := by
      change (coordIso _ rfl) ((b y).equivFun.symm v) = _
      rw [Module.Basis.equivFun_symm_apply,map_sum]
      simp only [map_smul]
      rfl
    simp_rw [e]
    exact continuous_finsetSum _ fun i _ => (continuous_const (y := v i)).smul (c2 i)
  have hu (y : U) : IsUnit (A y) := ContinuousLinearMap.isUnit_iff_bijective.mpr (J y).bijective
  apply ContinuousWithinAt.continuousAt _ (o.mem_nhds m)
  apply ContinuousOn.continuousWithinAt _ m
  rw [continuousOn_iff_continuous_domRestrict]
  apply (cb.clm_comp (inverse_cont ca hu)).congr
  intro y
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (J y).surjective w
  change B y ((Ring.inverse (A y) * A y) v) =
    frame _ rfl (coordIso (F y.val) rfl ((b y).equivFun.symm v))
  rw [Ring.inverse_mul_cancel _ (hu y)]
  exact (congrArg Subtype.val ((coordIso _ rfl).symm_apply_apply _)).symm

def euMap (A : V k →L[ℝ] V d) :=
  (flat d).symm.toContinuousLinearMap ∘L A ∘L (flat k).toContinuousLinearMap

def leftOp (A : V k →L[ℝ] V d) : V d →L[ℝ] V k :=
  let B := euMap A
  (flat k).toContinuousLinearMap ∘L Ring.inverse (B.adjoint ∘L B) ∘L
    B.adjoint ∘L (flat d).symm.toContinuousLinearMap

lemma eu_inj {A : V k →L[ℝ] V d} (ha : Function.Injective A) :
    Function.Injective (euMap A) :=
  (flat d).symm.injective.comp (ha.comp (flat k).injective)

lemma leftOp_left {A : V k →L[ℝ] V d} (ha : Function.Injective A) (v : V k) :
    leftOp A (A v) = v := by
  let B := euMap A
  obtain ⟨w,rfl⟩ := (flat k).surjective v
  change flat k ((Ring.inverse (B.adjoint ∘L B) * (B.adjoint ∘L B)) w) = _
  rw [Ring.inverse_mul_cancel _ (gram_unit _ (eu_inj ha))]
  rfl

lemma leftOp_cont {A : X → V k →L[ℝ] V d} (ca : Continuous A)
    (ha : ∀ x, Function.Injective (A x)) : Continuous (fun x => leftOp (A x)) := by
  have cb : Continuous (fun x => euMap (A x)) :=
    continuous_const.clm_comp (ca.clm_comp continuous_const)
  have ct := ContinuousLinearMap.adjoint.continuous.comp cb
  have ci := inverse_cont (ct.clm_comp cb) (fun x => gram_unit _ (eu_inj (ha x)))
  exact continuous_const.clm_comp (ci.clm_comp (ct.clm_comp continuous_const))

lemma leftOp_normal (a : Datum .framed k d q) (h : q = k) (v : a.normal) :
    leftOp (frame a h) v.val = resize h (a.iso v).val := by
  have e : frame a h (coordIso a h v) = v.val :=
    congrArg Subtype.val ((coordIso a h).symm_apply_apply _)
  exact (congrArg (leftOp _) e.symm).trans ((leftOp_left (frame_inj a h) _).trans
    (coordIso_val a h v))
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open GEO12 BordismSpec Set Filter Topology
open scoped ContDiff Manifold
open SmoothManifolds.EuclideanTubular.NormalFrames
open SmoothManifolds.EuclideanTubularData (dotOrthogonal)
variable {d k n : ℕ} {M : Manifold}

def Local {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (x : X) :=
  ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f =ᶠ[𝓝 x] e

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Y → Z} {x : X}

lemma Local.comp (hg : Local g (f x)) (hf : Local f x) : Local (g ∘ f) x := by
  obtain ⟨e,m,he⟩ := hf
  obtain ⟨a,t,ha⟩ := hg
  rw [he.self_of_nhds] at t ha
  refine ⟨e.trans a,⟨m,t⟩,?_⟩
  filter_upwards [he,(e.continuousAt m).eventually ha] with y hy hu
  exact (congrArg g hy).trans hu

lemma Local.congr {i : X → Y} (hf : Local f x) (h : i =ᶠ[𝓝 x] f) : Local i x := by
  obtain ⟨e,m,he⟩ := hf
  exact ⟨e,m,h.trans he⟩
end

lemma normal_chart {f : M → V d} (hf : Embedded M f) (x : M)
    (hx : M.model.IsInteriorPoint x) :
    let e := extChartAt M.model x
    let g := f ∘ e.symm
    let D := fderiv ℝ g
    ContDiffOn ℝ ∞ g (interior e.target) ∧
    Function.Injective (D (e x)) ∧
    ∀ᶠ y in 𝓝 x, LinearMap.range (D (e y)).toLinearMap =
      LinearMap.range (mfderiv M.model 𝓘(ℝ,V d) f y).toLinearMap := by
  intro e g D
  have hs : ContDiffOn ℝ ∞ g (interior e.target) := by
    intro v hv
    have c := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hv)
    exact ((hf.1 _).comp _ c).contDiffAt.contDiffWithinAt
  have ht := ModelWithCorners.isInteriorPoint_iff.mp hx
  have hn : ∀ᶠ y in 𝓝 x, Function.Injective (D (e y)) ∧
      LinearMap.range (D (e y)).toLinearMap =
        LinearMap.range (mfderiv M.model 𝓘(ℝ,V d) f y).toLinearMap := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x,
      (contMDiffAt_extChartAt (n := ∞) (I := M.model) (x := x)).continuousAt.eventually
        (isOpen_interior.eventually_mem ht)] with y hy hy'
    have eq : (g ∘ e) =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_extChartAt_source x).eventually_mem hy] with z hz
      exact congrArg f (e.left_inv hz)
    have dg := (hs.contDiffAt (isOpen_interior.mem_nhds hy')).differentiableAt (by simp)
    have df := eq.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,V d))
    rw [mfderiv_comp _ dg.mdifferentiableAt (mdifferentiableAt_extChartAt (I := M.model) (x := x) (by rwa [← extChartAt_source M.model x])),
      mfderiv_eq_fderiv] at df
    have act (w : Tangent M y) : D (e y) (mfderiv M.model 𝓘(ℝ,V M.dim) e y w) =
        (mfderiv M.model 𝓘(ℝ,V d) f y w : V d) := DFunLike.congr_fun df w
    have hb := (isInvertible_mfderiv_extChartAt hy).bijective
    constructor
    · intro u v h
      obtain ⟨a,rfl⟩ := hb.2 u
      obtain ⟨b,rfl⟩ := hb.2 v
      exact congrArg _ (hf.2.2 y ((act a).symm.trans (h.trans (act b))))
    · apply SetLike.ext
      intro v
      constructor
      · rintro ⟨u,rfl⟩
        obtain ⟨a,rfl⟩ := hb.2 u
        exact ⟨a,(act a).symm⟩
      · rintro ⟨a,rfl⟩
        exact ⟨_,act a⟩
  exact ⟨hs,hn.self_of_nhds.1,hn.mono fun _ h => h.2⟩

lemma local_smooth_add {g : V n → V d} {x : V n} {B : V n → V k →L[ℝ] V d}
    (hg : ContDiffAt ℝ ∞ g x) (hb : ContDiffAt ℝ ∞ B x)
    (hi : Function.Injective (fderiv ℝ g x)) (hj : Function.Injective (B x))
    (hr : LinearMap.range (B x).toLinearMap =
      dotOrthogonal (LinearMap.range (fderiv ℝ g x).toLinearMap)) :
    Local (fun z : V n × V k => g z.1 + B z.1 z.2) (x,0) := by
  let D := fderiv ℝ g x
  let e := (LinearEquiv.ofInjective (B x).toLinearMap hj).trans (LinearEquiv.ofEq _ _ hr)
  have bij := SmoothManifolds.EuclideanTubular.normal_sum_bijective _ D hi rfl e (B x) (fun _ => rfl)
  let A := (LinearEquiv.ofBijective (D.coprod (B x)).toLinearMap bij).toContinuousLinearEquiv
  let F := fun z : V n × V k => g z.1 + B z.1 z.2
  have dc := ((hg.differentiableAt (by simp)).hasFDerivAt).comp (x,(0 : V k)) (hasFDerivAt_fst (𝕜 := ℝ))
  have df : HasFDerivAt F A.toContinuousLinearMap (x,0) := dc.add (hasFDerivAt_varying_linear_zero (hb.differentiableAt (by simp)))
  have cf : ContDiffAt ℝ ∞ F (x,0) :=
    (hg.comp (x,0) contDiffAt_fst).add ((hb.comp (x,0) contDiffAt_fst).clm_apply contDiffAt_snd)
  exact ⟨cf.toOpenPartialHomeomorph F df (by simp),cf.mem_toOpenPartialHomeomorph_source df
    (by simp),EventuallyEq.rfl⟩

lemma local_fiber_change {F : M → V k →L[ℝ] V d}
    (cF : Continuous F) (iF : ∀ y, Function.Injective (F y))
    (x : M) (hx : M.model.IsInteriorPoint x)
    {B : V M.dim → V n →L[ℝ] V d} {K : V M.dim → V d →L[ℝ] V n}
    (cb : ∀ᶠ p in 𝓝 (extChartAt M.model x x), ContinuousAt B p ∧ ContinuousAt K p)
    (inv : ∀ᶠ y in 𝓝 x, let p := extChartAt M.model x y
      (∀ u, K p (B p u) = u) ∧
      (∀ v, B p (K p (F y v)) = F y v) ∧
      (∀ w, ∃ v, F y v = B p w)) :
    Local (fun z : M × V k => (extChartAt M.model x z.1,
      K (extChartAt M.model x z.1) (F z.1 z.2))) (x,0) := by
  let e := extChartAt M.model x
  let f := fun z : M × V k => (e z.1,K (e z.1) (F z.1 z.2))
  let g := fun z : V M.dim × V n => (e.symm z.1,leftOp (F (e.symm z.1)) (B z.1 z.2))
  have ht : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp hx)
  have e1 : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have e2 : ContinuousAt e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x (n := ∞)).continuousWithinAt.continuousAt ht
  have hh : ∀ᶠ z in 𝓝 (x,(0 : V k)), ContinuousAt f z ∧ g (f z) = z := by
    filter_upwards [continuous_fst.continuousAt.eventually inv,
      continuous_fst.continuousAt.eventually (extChartAt_source_mem_nhds (I := M.model) x),
      continuous_fst.continuousAt.eventually (e1.eventually cb)] with z hz hu hc
    have ce : ContinuousAt e z.1 := (continuousOn_extChartAt x).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds hu)
    have c := ce.comp (continuous_fst.continuousAt (x := z))
    refine ⟨c.prodMk_nhds ((hc.2.comp (f := e ∘ Prod.fst) c).clm_apply
      ((cF.continuousAt.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)),?_⟩
    simp only [f,g,e.left_inv hu]
    exact Prod.ext rfl ((congrArg (leftOp (F z.1)) (hz.2.1 z.2)).trans (leftOp_left (iF _) _))
  have jj : ∀ᶠ z in 𝓝 (f (x,0)), ContinuousAt g z ∧ f (g z) = z := by
    have ha : ∀ᶠ t in 𝓝 (e x), let p := e.symm t
        (∀ u, K t (B t u) = u) ∧ ∀ u, ∃ v, F p v = B t u := by
      have tv : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by simpa only [ContinuousAt,e.left_inv (mem_extChartAt_source x)] using e2
      filter_upwards [ht,tv.eventually inv] with t h1 h2
      dsimp only at h2
      rw [show extChartAt M.model x (e.symm t) = t from e.right_inv h1] at h2
      exact ⟨h2.1,h2.2.2⟩
    filter_upwards [continuous_fst.continuousAt.eventually ha,
      continuous_fst.continuousAt.eventually cb,
      continuous_fst.continuousAt.eventually (eventually_mem_nhds_iff.mpr ht)]
      with z hz hc hu
    have ce : ContinuousAt e.symm z.1 := (continuousOn_extChartAt_symm x).continuousAt hu
    have c := ce.comp (continuous_fst.continuousAt (x := z))
    refine ⟨c.prodMk_nhds (((leftOp_cont cF iF).continuousAt.comp c).clm_apply
      ((hc.1.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)),?_⟩
    obtain ⟨v,hv⟩ := hz.2 z.2
    simp only [f,g,e.right_inv (mem_of_mem_nhds hu),← hv,leftOp_left (iF _)]
    rw [hv,hz.1]
  obtain ⟨a,ha,ea,_⟩ := nearHomeo hh jj
  exact ⟨a,ha,EventuallyEq.of_eq ea.symm⟩

variable {q : ℕ}
def raw {X : Type} (f : X → V d) (a : X → Datum .framed k d q) (h : q = k)
    (z : X × V k) := f z.1 + frame (a z.1) h z.2

theorem local_raw {f : M → V d} {a : M → Datum .framed k d q}
    (h : q = k) (hf : Embedded M f) (ha : Family a)
    (hn : ∀ y, NormalAt M f y (a y)) (x : M) (hx : M.model.IsInteriorPoint x) :
    Local (raw f a h) (x,0) := by
  let e := extChartAt M.model x
  let g := f ∘ e.symm
  let D := fderiv ℝ g
  obtain ⟨cg,hi,hr⟩ := normal_chart hf x hx
  have ht : e x ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hx
  obtain ⟨U,o,sub,m,B,K,cb,ck,bk⟩ := exists_local_normal_frames isOpen_interior D
    (cg.fderiv_of_isOpen isOpen_interior (by simp)) _ ht hi
  let F := fun y => frame (a y) h
  have ce : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have ev : ∀ᶠ y in 𝓝 x, e y ∈ U ∧
      (a y).normal = dotOrthogonal (LinearMap.range (D (e y)).toLinearMap) := by
    filter_upwards [ce.eventually (o.eventually_mem m),hr] with y hy ee
    refine ⟨hy,?_⟩
    rw [ee]
    apply SetLike.ext
    intro v
    rw [hn y]
    exact ⟨fun p _ ⟨u,hu⟩ => hu ▸ p u,fun p u => p _ ⟨u,rfl⟩⟩
  have hh := local_fiber_change (F := F) (frame_cont h ha) (fun _ => frame_inj _ _) x hx
    (B := B) (K := K) ((o.eventually_mem m).mono fun _ h1 =>
      ⟨cb.continuousOn.continuousAt (o.mem_nhds h1),ck.continuousOn.continuousAt (o.mem_nhds h1)⟩)
    (by
      filter_upwards [ev] with y hy
      obtain ⟨r,i,j⟩ := bk _ hy.1
      refine ⟨i,fun v => j _ ?_,fun w => (frame_range _ _ _).mpr ?_⟩
      · rw [← hy.2]
        exact (frame_range _ _ _).mp ⟨v,rfl⟩
      · rw [hy.2,← r]
        exact ⟨w,rfl⟩)
  have hs := local_smooth_add (g := g) (B := B)
    (cg.contDiffAt (isOpen_interior.mem_nhds ht)) (cb.contDiffAt (o.mem_nhds m))
    hi (Function.LeftInverse.injective (bk _ m).2.1) (bk _ m).1
  apply Local.congr (Local.comp (by simpa only [map_zero] using hs) hh)
  filter_upwards [continuous_fst.continuousAt.eventually ev,
    continuous_fst.continuousAt.eventually (extChartAt_source_mem_nhds (I := M.model) x)]
    with z hz hu
  change f z.1 + F z.1 z.2 = f (e.symm (e z.1)) + B (e z.1) (K (e z.1) (F z.1 z.2))
  rw [e.left_inv hu,(bk _ hz.1).2.2]
  rw [← hz.2]
  exact (frame_range _ _ _).mp ⟨_,rfl⟩
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Set Topology Filter FramedCollapseSpec
open scoped OnePoint unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d k n : ℕ}

lemma Local.near {f : X → Y} {x : X} (h : Local f x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U ∧ ∀ y ∈ U, map f (𝓝 y) = 𝓝 (f y) := by
  obtain ⟨e,m,he⟩ := h
  obtain ⟨U,i,o,mm⟩ := mem_nhds_iff.mp he
  refine ⟨U ∩ e.source,o.inter e.open_source,⟨mm,m⟩,?_,?_⟩
  · exact fun a ha b hb h => e.injOn ha.2 hb.2 ((i ha.1).symm.trans (h.trans (i hb.1)))
  intro y hy
  have eq : f =ᶠ[𝓝 y] e := mem_of_superset (o.mem_nhds hy.1) i
  rw [map_congr eq,eq.self_of_nhds,e.map_nhds_eq hy.2]

def rad (k : ℕ) : Collapse.Radius (V k) :=
  ⟨norm,continuous_norm,norm_nonneg,fun a ha x => by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]⟩

def squeeze (c : ℝ) (v : V k) := (1 + c*‖v‖)⁻¹ • v

lemma squeeze_open {c : ℝ} (hc : 0 ≤ c) : IsOpenEmbedding (squeeze (k := k) c) := by
  convert Collapse.openSlice _ (Collapse.shrinking (rad k) hc) 1 using 1
  funext v
  simp [Collapse.shrink,squeeze,rad]

lemma squeeze_small {r c : ℝ} (hr : 0 < r) (hc : r⁻¹ ≤ c) (v : V k) :
    ‖squeeze c v‖ < r := by
  have h := (inv_pos.mpr hr).trans_le hc
  unfold squeeze
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div,
    div_lt_iff₀ (by positivity),mul_add,mul_one,← mul_assoc]
  have h' := mul_le_mul_of_nonneg_left hc hr.le
  rw [mul_inv_cancel₀ hr.ne'] at h'
  exact lt_add_of_pos_of_le hr (le_mul_of_one_le_left (norm_nonneg _) h')

lemma uniform_small [CompactSpace X] {P : X × V k → Prop}
    (h : ∀ x, ∀ᶠ z in 𝓝 (x,(0 : V k)), P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ x v, ‖v‖ < r → P (x,v) := by
  have sub : (univ : Set X) ×ˢ ({0} : Set (V k)) ⊆ interior {z | P z} := by
    rintro ⟨x,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨A,B,_,o,ha,hb,ab⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior sub
  obtain ⟨r,hr,hb'⟩ := Metric.isOpen_iff.mp o _ (hb (mem_singleton _))
  exact ⟨r,hr,fun x v hv => interior_subset (ab ⟨ha (mem_univ _),
    hb' (by simpa using hv)⟩)⟩

def compress (f : X × V k → Y) (c : ℝ) := f ∘ Prod.map id (squeeze c)

lemma globalize [CompactSpace X] [T2Space Y] {f : X × V k → Y}
    (cf : Continuous f) (hi : Function.Injective fun x => f (x,0))
    (hl : ∀ x, Local f (x,0)) {P : X × V k → Prop}
    (hp : ∀ x, ∀ᶠ z in 𝓝 (x,(0 : V k)), P z) :
    ∀ᶠ c in atTop, IsOpenEmbedding (compress f c) ∧ ∀ x v, P (x,squeeze c v) := by
  let K := (univ : Set X) ×ˢ ({0} : Set (V k))
  have ck : IsCompact K := isCompact_univ.prod isCompact_singleton
  let R := {z : (X × V k) × X × V k | f z.1 = f z.2 → z.1 = z.2}
  have s : K ×ˢ K ⊆ interior R := by
    rintro ⟨⟨x,v⟩,y,w⟩ ⟨⟨_,hv⟩,_,hw⟩
    change v = 0 at hv
    change w = 0 at hw
    subst v w
    apply mem_interior_iff_mem_nhds.mpr
    by_cases e : x = y
    · subst y
      obtain ⟨U,o,m,i,_⟩ := (hl x).near
      exact mem_of_superset ((o.prod o).mem_nhds ⟨m,m⟩) fun z hz => fun h => i hz.1 hz.2 h
    · exact mem_of_superset ((isOpen_ne_fun (cf.comp continuous_fst)
        (cf.comp continuous_snd)).mem_nhds (hi.ne e)) fun _ h => fun he => (h he).elim
  obtain ⟨A,B,oa,ob,ha,hb,ab⟩ := generalized_tube_lemma ck ck isOpen_interior s
  obtain ⟨r,hr,h⟩ := uniform_small (P := fun z => P z ∧ z ∈ A ∧ z ∈ B ∧
      map f (𝓝 z) = 𝓝 (f z)) (by
    intro x
    obtain ⟨U,o,m,_,u⟩ := (hl x).near
    have mx : (x,(0 : V k)) ∈ K := ⟨trivial,rfl⟩
    filter_upwards [hp x,oa.eventually_mem (ha mx),ob.eventually_mem (hb mx),
      o.eventually_mem m] with z hz a b j using ⟨hz,a,b,u z j⟩)
  filter_upwards [eventually_ge_atTop r⁻¹] with c hc
  have j := fun x v => h x _ (squeeze_small hr hc v)
  have e := (IsOpenEmbedding.id (X := X)).prodMap (squeeze_open (k := k) ((inv_pos.mpr hr).le.trans hc))
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap (cf.comp e.continuous) ?_
    (IsOpenMap.of_nhds_le ?_),fun x v => (j x v).1⟩
  · intro a b he
    apply e.injective
    exact (show (Prod.map id (squeeze c) a,Prod.map id (squeeze c) b) ∈ R from
      interior_subset (ab ⟨(j _ a.2).2.1,(j _ b.2).2.2.1⟩)) he
  · intro x
    unfold compress
    rw [← map_map,e.map_nhds_eq]
    exact (j x.1 x.2).2.2.2.ge

lemma raw_cont {q : ℕ} {f : X → V d} {a : X → Datum .framed k d q} (h : q = k)
    (hf : Continuous f) (ha : Family a) : Continuous (raw f a h) :=
  (hf.comp continuous_fst).add (((frame_cont h ha).comp continuous_fst).clm_apply continuous_snd)

def normalAdd (A : F n) := raw A.emb A.data (A.framedStage rfl)

lemma local_cycle (A : F n) (x : A.M) : Local (normalAdd A) (x,0) := by
  apply local_raw _ A.embedded A.regular A.normal
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  change x ∉ A.M.model.boundary A.M
  simp [A.closed.2]

lemma cycle_open (A : F n) :
    ∀ᶠ c in atTop, IsOpenEmbedding (compress (normalAdd A) c) := by
  let : CompactSpace A.M := A.closed.1
  apply (globalize (P := fun _ => True) (raw_cont _ A.embedded.2.1.continuous A.regular)
    _ (local_cycle A) (fun _ => Eventually.of_forall fun _ => trivial)).mono
  · exact fun _ h => h.1
  intro x y e
  apply A.embedded.2.1.injective
  simpa [normalAdd,raw] using e

lemma squeeze_cancel {c : ℝ} (v : V k) (h : c * ‖v‖ < 1) :
    squeeze c ((1-c*‖v‖)⁻¹ • v) = v := by
  have hp := sub_pos.mpr h
  unfold squeeze
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), smul_smul,
    show 1 + c * ((1-c*‖v‖)⁻¹ * ‖v‖) = (1-c*‖v‖)⁻¹ by field_simp; ring,
    inv_inv,mul_inv_cancel₀ hp.ne',one_smul]

def canonical (A : F n) (c : ℝ) (he : IsOpenEmbedding (compress (normalAdd A) c)) :
    Tube A where
  e := compress (normalAdd A) c
  embedding := he
  core := by intro x; simp [compress,normalAdd,raw,squeeze]
  firstOrder := by
    let B := fun x => frame (A.data x) (A.framedStage rfl)
    let L := fun z : A.M × V A.d × ℝ => leftOp (B z.1) z.2.1
    let r := fun z : A.M × V A.d × ℝ => c * ‖z.2.2 • L z‖
    have cl : Continuous L := ((leftOp_cont (frame_cont _ A.regular)
      (fun _ => frame_inj _ _)).comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)
    have cr : Continuous r := continuous_const.mul
      (((continuous_snd.comp continuous_snd).smul cl).norm)
    refine ⟨fun z => (1-r z)⁻¹ • L z,fun x u => ?_⟩
    have rz : r (x,u.val,0) = 0 := by simp [r]
    refine ⟨((continuousAt_const.sub cr.continuousAt).inv₀ (by simp [rz])).smul cl.continuousAt,
      by simpa only [rz,sub_zero,inv_one,one_smul] using leftOp_normal (A.data x) (A.framedStage rfl) u,?_⟩
    filter_upwards [cr.continuousAt.eventually (gt_mem_nhds (show r (x,u.val,0) < 1 by simp [rz]))]
      with z hz hn
    obtain ⟨v,hv⟩ := (frame_range (A.data z.1) (A.framedStage rfl) _).mpr hn
    have hl : B z.1 (L z) = z.2.1 := by
      unfold L B
      rw [← hv,leftOp_left (frame_inj _ _),hv]
    apply (project_iff he.injective _ _).mpr
    refine ⟨z.1,?_⟩
    change A.emb z.1 + B z.1 (squeeze c (z.2.2 • (1-r z)⁻¹ • L z)) = _
    rw [smul_comm, squeeze_cancel (z.2.2 • L z) hz, map_smul,hl]

theorem tubes (n : ℕ) (A : F n) : Nonempty (Tube A) := by
  obtain ⟨c,hc⟩ := (cycle_open A).exists
  exact ⟨canonical A c hc⟩
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Set Topology Filter FramedCollapseSpec
open scoped OnePoint unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d k n : ℕ}

def mix (t : I) (x y : V k) := (1-t.val) • x + t.val • y

variable {A : F n}

def safe (a b : Tube A) (p : S A.d) :=
  p ≠ ∞ ∧ ∃ u v : V A.r, project a.e p = ↑u ∧ project b.e p = ↑v ∧
    (project a.e p ≠ ↑(0 : V A.r) → ∀ t, mix t u v ≠ 0)

def rays (A : F n) (z : (I × A.M × V A.r) × ℝ) :=
  (z.1.2.1,frame (A.data z.1.2.1) (A.framedStage rfl) z.1.2.2,z.2)

lemma rays_cont (A : F n) : Continuous (rays A) :=
  (continuous_fst.snd.fst).prodMk ((((frame_cont _ A.regular).comp
    continuous_fst.snd.fst).clm_apply continuous_fst.snd.snd).prodMk continuous_snd)

lemma divided (a : Tube A) :
    ∃ D : (I × A.M × V A.r) × ℝ → V A.r, ∀ p : I × A.M × V A.r,
      ContinuousAt D (p,0) ∧ D (p,0) = p.2.2 ∧
      ∀ᶠ z in 𝓝 (p,(0 : ℝ)), project a.e ↑(normalAdd A (z.1.2.1,z.2 • z.1.2.2)) =
        ↑((z.2 • D z) : V A.r) := by
  obtain ⟨D,h⟩ := a.firstOrder
  refine ⟨D ∘ rays A,fun p => ?_⟩
  let u := (coordIso (A.data p.2.1) (A.framedStage rfl)).symm p.2.2
  obtain ⟨c,e,m⟩ := h p.2.1 u
  refine ⟨c.comp_of_eq (rays_cont A).continuousAt rfl,e.trans ?_,?_⟩
  · rw [← coordIso_val]
    exact LinearEquiv.apply_symm_apply _ _
  filter_upwards [(rays_cont A).continuousAt.eventually
    (show ∀ᶠ z in 𝓝 (rays A (p,0)), _ from m)] with z hz
  simp only [normalAdd,raw,map_smul]
  exact hz ((frame_range _ _ _).mp ⟨_,rfl⟩)

lemma safe_small (a b : Tube A) :
    ∃ r : ℝ, 0 < r ∧ ∀ x v, ‖v‖ < r → safe a b ↑(normalAdd A (x,v)) := by
  obtain ⟨D,hd⟩ := divided a
  obtain ⟨E,he⟩ := divided b
  let K := (univ : Set I) ×ˢ (univ : Set A.M) ×ˢ Metric.sphere (0 : V A.r) 1
  let := A.closed.1
  have ck : IsCompact K := isCompact_univ.prod (isCompact_univ.prod (isCompact_sphere _ _))
  let U := {z : (I × A.M × V A.r) × ℝ | mix z.1.1 (D z) (E z) ≠ 0 ∧
    project a.e ↑(normalAdd A (z.1.2.1,z.2 • z.1.2.2)) = ↑((z.2 • D z) : V A.r) ∧
    project b.e ↑(normalAdd A (z.1.2.1,z.2 • z.1.2.2)) = ↑((z.2 • E z) : V A.r)}
  have sub : K ×ˢ ({0} : Set ℝ) ⊆ interior U := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change t = 0 at ht
    subst t
    have c : ContinuousAt (fun z => mix z.1.1 (D z) (E z)) (p,0) := by
      unfold mix
      have cd := (hd p).1
      have ce := (he p).1
      fun_prop
    have m : mix p.1 (D (p,0)) (E (p,0)) ≠ 0 := by
      rw [(hd p).2.1,(he p).2.1,mix,← add_smul,sub_add_cancel,one_smul]
      have h : ‖p.2.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2.2
      exact norm_ne_zero_iff.mp (h ▸ one_ne_zero : ‖p.2.2‖ ≠ 0)
    apply mem_interior_iff_mem_nhds.mpr
    exact (c.eventually (eventually_ne_nhds m)).and ((hd p).2.2.and (he p).2.2)
  obtain ⟨_,B,_,o,i,j,h⟩ := generalized_tube_lemma ck isCompact_singleton isOpen_interior sub
  obtain ⟨r,hr,bb⟩ := Metric.isOpen_iff.mp o _ (j (mem_singleton _))
  refine ⟨r,hr,fun x v hv => ⟨OnePoint.coe_ne_infty _,?_⟩⟩
  by_cases e : v = 0
  · subst v
    have z (d : Tube A) : project d.e ↑(normalAdd A (x,0)) = ↑(0 : V A.r) :=
      (project_iff d.embedding.injective _ _).mpr ⟨x,by simp [d.core,normalAdd,raw]⟩
    exact ⟨0,0,z a,z b,fun ne => (ne (z a)).elim⟩
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : V A.r) 1 := by
    simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have m (t : I) : ((t,x,u),‖v‖) ∈ U :=
    interior_subset (h ⟨i ⟨trivial,trivial,hu⟩,bb (by simpa using hv)⟩)
  have w : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _
  have val (t : I) := (m t).2
  dsimp only at val
  simp only [w] at val
  refine ⟨_,_,(val 0).1,(val 0).2,fun _ t => ?_⟩
  rw [OnePoint.coe_eq_coe.mp ((val 0).1.symm.trans (val t).1),
    OnePoint.coe_eq_coe.mp ((val 0).2.symm.trans (val t).2)]
  unfold mix
  rw [smul_comm (1-t.val),smul_comm t.val,← smul_add]
  exact smul_ne_zero (norm_ne_zero_iff.mpr e) (m t).1

lemma safe_near (a b : Tube A) (x : A.M) : ∀ᶠ p in 𝓝 (↑(A.emb x) : S A.d), safe a b p := by
  obtain ⟨r,hr,h⟩ := safe_small a b
  obtain ⟨_,_,m,_,e⟩ := (local_cycle A x).near
  rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq,
    show A.emb x = normalAdd A (x,0) by simp [normalAdd,raw],← e _ m]
  exact eventually_map.mpr (eventually_map.mpr
    ((continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(0 : V A.r)‖ < r by simpa using hr))).mono fun z hz => h _ _ hz))

theorem tube_path (a b : Tube A) :
    (collapseRep a).map.HomotopicRel (collapseRep b).map {∞} := by
  let Z := range (fun x => (↑(A.emb x) : S A.d))
  let := A.closed.1
  have cz : IsClosed Z := (isCompact_range
    (OnePoint.continuous_coe.comp A.embedded.2.1.continuous)).isClosed
  have sub : Z ⊆ interior {p | safe a b p} := by
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (safe_near a b x)
  obtain ⟨U,o,i,h⟩ := normal_exists_closure_subset cz isOpen_interior sub
  have s : ∀ p ∈ closure U, safe a b p := fun _ m => (interior_subset (s := {p | safe a b p})) (h m)
  have off (d : Tube A) (x : S A.d) (hx : x ∉ interior (closure U)) :
      (collapseRep d).map x ≠ ↑(0 : V A.r) := by
    cases x with
    | none => exact (OnePoint.coe_ne_infty _).symm
    | some x =>
      intro e
      obtain ⟨z,rfl⟩ := (collapse_zero d x).mp e
      exact hx (interior_maximal subset_closure o (i ⟨z,rfl⟩))
  have disk : IsCompact {x | (rad A.r).ρ x ≤ 1} := by
    change IsCompact {x : V A.r | ‖x‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : V A.r) 1
  have zz : OnePoint.some '' {x | (rad A.r).ρ x = 0} = ({↑(0 : V A.r)} : Set (S A.r)) := by
    change OnePoint.some '' {x : V A.r | ‖x‖ = 0} = _
    simp
  let L := fun z : I × S A.d => (↑(mix z.1 (coord (project a.e z.2))
    (coord (project b.e z.2))) : S A.r)
  apply Collapse.local_comparison {↑(0 : V A.r)} ∞ (zz ▸ Collapse.radial_pinch (rad A.r) disk)
    ∞ _ _ rfl rfl (closure U) isClosed_closure (fun m => (s _ m).1 rfl) (off a) (off b) L
  · intro z hz
    obtain ⟨u,v,hu,hv,_⟩ := (s z.2 hz).2
    have cc (d : Tube A) (w : V A.r) (hw : project d.e z.2 = ↑w) :
        ContinuousAt (fun p : I × S A.d => coord (project d.e p.2)) z :=
      (coord_cont w).comp_of_eq ((collapseRep d).map.continuous.comp
        continuous_snd).continuousAt hw
    have ca := cc a u hu
    have cb := cc b v hv
    apply ContinuousAt.continuousWithinAt
    unfold L mix
    fun_prop
  · intro p m
    obtain ⟨u,v,hu,hv,_⟩ := (s _ m).2
    change L (0,p) = project a.e p
    simp [L,mix,hu,coord]
  · intro p m
    obtain ⟨u,v,hu,hv,_⟩ := (s _ m).2
    change L (1,p) = project b.e p
    simp [L,mix,hv,coord]
  intro t p m
  obtain ⟨u,v,hu,hv,hn⟩ := (s p (closure_closure.subset m.1)).2
  unfold L
  rw [mem_singleton_iff,hu,hv,OnePoint.coe_eq_coe]
  exact hn (off a p m.2) t
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Set Topology Filter FramedCollapseSpec
open scoped OnePoint unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d k n : ℕ}
open Collars (joinTime joinTime_smooth)
open DeformationTrace (headVec tailVal headSmooth tailSmooth headJoin tailJoin)
open Function (invFun)

lemma local_inverse_pair {f : X → Y} {g : Y → X} {x : X}
    (h : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a)
    (k : ∀ᶠ b in 𝓝 (f x), ContinuousAt g b ∧ f (g b) = b) : Local f x := by
  obtain ⟨e,m,t,_⟩ := nearHomeo h k
  exact ⟨e,m,Eventually.of_forall fun _ => congrFun t.symm _⟩

lemma local_lift {Z : Type} [TopologicalSpace Z] [Nonempty X] [Nonempty Y]
    {f : X → Z} {g : Y → Z} (hf : IsEmbedding f) (hg : IsEmbedding g) {x : X}
    (h : ∀ᶠ a in 𝓝 x, f a ∈ range g)
    (k : ∀ᶠ b in 𝓝 (invFun g (f x)), g b ∈ range f) : Local (invFun g ∘ f) x := by
  have aux {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [Nonempty U] [Nonempty V]
      {p : U → Z} {q : V → Z} (hp : IsEmbedding p) (hq : IsEmbedding q) (u : U)
      (m : ∀ᶠ a in 𝓝 u, p a ∈ range q) :
      ∀ᶠ a in 𝓝 u, ContinuousAt (invFun q ∘ p) a ∧ (invFun p ∘ q) ((invFun q ∘ p) a) = a := by
    have eq : q ∘ (invFun q ∘ p) =ᶠ[𝓝 u] p :=
      m.mono fun a ha => Function.invFun_eq ha
    filter_upwards [eventually_eventually_nhds.mpr eq] with a ha
    change q ∘ (invFun q ∘ p) =ᶠ[𝓝 a] p at ha
    refine ⟨hq.continuousAt_iff.mpr (hp.continuous.continuousAt.congr ha.symm),?_⟩
    exact (congrArg (invFun p) (ha.self_of_nhds)).trans (Function.leftInverse_invFun hp.injective a)
  exact local_inverse_pair (aux hf hg _ h) (aux hg hf _ k)

lemma Local.prod {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    {f : X → Y} {g : Z → W} {x : X} {z : Z} (a : Local f x) (b : Local g z) :
    Local (Prod.map f g) (x,z) := by
  obtain ⟨e,m,h⟩ := a
  obtain ⟨i,j,l⟩ := b
  refine ⟨e.prod i,⟨m,j⟩,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually h,continuous_snd.continuousAt.eventually l]
    with p hp hq using Prod.ext hp hq

lemma homeo_local (e : X ≃ₜ Y) (x : X) : Local e x :=
  ⟨e.toOpenPartialHomeomorph,trivial,EventuallyEq.rfl⟩

def resizeH {p q : ℕ} (h : p = q) : V p ≃ₜ V q := by subst q; exact Homeomorph.refl _
lemma resizeH_val {p q : ℕ} (h : p = q) : ⇑(resizeH h) = resize h := by subst q; rfl

def toSlab (x : V (d+1)) : I × V d := (clamp (tailVal x),headVec x)
def fromSlab (p : I × V d) := joinTime (p.2,p.1.val)
lemma toSlab_cont : Continuous (toSlab (d := d)) :=
  (continuous_projIcc.comp (tailSmooth d).continuous).prodMk (headSmooth d).continuous
lemma fromSlab_cont : Continuous (fromSlab (d := d)) :=
  (joinTime_smooth d).continuous.comp (continuous_snd.prodMk continuous_fst.subtype_val)
lemma slab_join (x : V d) (t : I) : toSlab (joinTime (x,t.val)) = (t,x) := by
  simp [toSlab,clamp]

lemma local_slab {x : V (d+1)} (h : tailVal x ∈ Ioo (0:ℝ) 1) : Local toSlab x := by
  apply local_inverse_pair (g := fromSlab)
  · filter_upwards [(tailSmooth d).continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem h)]
      with y hy
    refine ⟨toSlab_cont.continuousAt,?_⟩
    change joinTime (headVec y,(clamp (tailVal y)).val) = y
    rw [show (clamp (tailVal y)).val = tailVal y from congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)),rejoin]
  exact Eventually.of_forall fun p => ⟨fromSlab_cont.continuousAt,slab_join _ _⟩

abbrev Tr (n : ℕ) := Trace .framed n Unit
def loc (T : Tr n) (w : T.W) := joinTime (T.space w,T.height w)
def onSlab (T : Tr n) := toSlab ∘ raw (loc T) T.data (T.framedStage rfl)
def stamp (T : Tr n) (w : T.W) : I := ⟨T.height w,T.interval w⟩
lemma loc_emb (T : Tr n) : IsEmbedding (loc T) := T.embedded.2.1
lemma stamp_cont (T : Tr n) : Continuous (stamp T) := by
  have eq : stamp T = fun w => (toSlab (loc T w)).1 := by
    funext w
    exact (congrArg Prod.fst (slab_join (T.space w) (stamp T w))).symm
  rw [eq]
  exact (toSlab_cont.comp (loc_emb T).continuous).fst
lemma slab_core (T : Tr n) (w : T.W) : onSlab T (w,0) = (stamp T w,T.space w) := by
  simp only [onSlab,Function.comp_apply,raw,map_zero,add_zero]
  exact slab_join (T.space w) (stamp T w)

variable {T : Tr n} {A : F n}

lemma frame_carries {hd : A.d = T.d} {hq : A.q = T.q} (hr : A.r = T.r)
    {x : A.M} {w : T.W}
    (e : Carries (A.data x) (T.data w) (fun v => Fin.snoc (resize hd v) 0) (resize hq))
    (v : V T.r) : frame (T.data w) (T.framedStage rfl) v =
      joinTime (resize hd (frame (A.data x) (A.framedStage rfl) (resize hr.symm v)),0) := by
  let u := (coordIso (A.data x) (A.framedStage rfl)).symm (resize hr.symm v)
  obtain ⟨b,m,i⟩ := e.2.1 u
  have h : coordIso (T.data w) (T.framedStage rfl) b = v := by
    rw [coordIso_val,i,resize_cancel]
    have j := coordIso_val (A.data x) (A.framedStage rfl) u
    unfold u at j
    rw [LinearEquiv.apply_symm_apply] at j
    have l := congrArg (resize hr) j
    rw [resize_cancel,resize_cancel] at l
    exact l.symm
  exact (congrArg Subtype.val ((coordIso _ _).symm_apply_eq.mpr h.symm)).trans m

def endLoc (hd : A.d = T.d) (p : I × A.M) :=
  joinTime (resize hd (A.emb p.2),p.1.val)

lemma end_emb (hd : A.d = T.d) : IsEmbedding (endLoc (A := A) (T := T) hd) := by
  have hs : IsEmbedding (fromSlab (d := T.d)) :=
    Function.LeftInverse.isEmbedding (f := toSlab) (fun p => slab_join p.2 p.1)
      toSlab_cont fromSlab_cont
  have hr := (resizeH hd).isEmbedding
  rw [resizeH_val] at hr
  exact hs.comp (IsEmbedding.id.prodMap (hr.comp A.embedded.2.1))

lemma end_eq {hd : A.d = T.d} {hq : A.q = T.q} (hr : A.r = T.r)
    {x : A.M} {w : T.W} {t : I} (ht : T.height w = t.val)
    (hs : T.space w = resize hd (A.emb x))
    (e : Carries (A.data x) (T.data w) (fun v => Fin.snoc (resize hd v) 0) (resize hq))
    (v : V T.r) : onSlab T (w,v) = (t,resize hd (normalAdd A (x,resize hr.symm v))) := by
  simp only [onSlab,Function.comp_apply,raw,loc,hs,ht,frame_carries (T := T) (A := A) hr e]
  rw [← slab_join (resize hd (normalAdd A (x,resize hr.symm v))) t]
  apply congrArg toSlab
  ext i
  cases i using Fin.lastCases <;> simp [joinTime,normalAdd,raw,resize]

lemma match_end {hd : A.d = T.d} {w : T.W} {p : I × A.M}
    (h : endLoc (A := A) (T := T) hd p = loc T w) :
    stamp T w = p.1 ∧ T.space w = resize hd (A.emb p.2) := by
  have e := congrArg toSlab h
  change toSlab (joinTime (_,p.1.val)) = toSlab (joinTime (T.space w,(stamp T w).val)) at e
  rw [slab_join,slab_join] at e
  exact Prod.mk.inj e.symm

def Matches (T : Tr n) (A : F n) (hd : A.d = T.d) (hr : A.r = T.r) (w : T.W) (x : A.M) :=
  T.space w = resize hd (A.emb x) ∧
  ∀ v, onSlab T (w,v) = (stamp T w,resize hd (normalAdd A (x,resize hr.symm v)))

lemma end_band {t : I} (ha : Collar T A t.val) (hd : A.d = T.d) (hr : A.r = T.r) :
    ∀ᶠ s in 𝓝 t, (∀ w, stamp T w = s → ∃ x, Matches T A hd hr w x) ∧
      ∀ x, ∃ w, stamp T w = s ∧ Matches T A hd hr w x := by
  obtain ⟨r,h,_,_,hq,_,e⟩ := ha
  filter_upwards [Metric.ball_mem_nhds t h] with s hs
  obtain ⟨l,j⟩ := e s.val s.property (show dist s.val t.val < r from hs)
  have m (x : A.M) : ∃ w, stamp T w = s ∧ Matches T A hd hr w x := by
    obtain ⟨w,u,v,_,i⟩ := j x
    exact ⟨w,Subtype.ext u,v,end_eq (A := A) (T := T) hr rfl v i⟩
  refine ⟨fun w hw => ?_,m⟩
  obtain ⟨x,hx⟩ := l w (congrArg Subtype.val hw)
  obtain ⟨y,hy,h'⟩ := m x
  have eq : w = y := by
    apply (loc_emb T).injective
    unfold loc
    rw [hx,h'.1,show T.height w = T.height y from congrArg Subtype.val (hw.trans hy.symm)]
  exact ⟨x,eq.symm ▸ h'⟩

lemma local_end {w : T.W} (ha : Collar T A (stamp T w).val) :
    Local (onSlab T) (w,0) ∧
    ∀ᶠ z in 𝓝 (w,(0 : V T.r)), (onSlab T z).1 = stamp T z.1 := by
  obtain ⟨_,_,_,hd,_,hr,_⟩ := id ha
  have band := end_band ha hd hr
  obtain ⟨x,hx⟩ := band.self_of_nhds.1 w rfl
  have : Nonempty T.W := ⟨w⟩
  have : Nonempty A.M := ⟨x⟩
  let f := endLoc (A := A) (T := T) hd
  let g := invFun f ∘ loc T
  have cf : IsEmbedding f := end_emb hd
  have near : ∀ᶠ y in 𝓝 w, (g y).1 = stamp T y ∧ Matches T A hd hr y (g y).2 ∧
      f (g y) = loc T y := by
    filter_upwards [(stamp_cont T).continuousAt.eventually band] with y hy
    obtain ⟨a,ma⟩ := hy.1 y rfl
    have e : f (stamp T y,a) = loc T y := by simp [f,endLoc,loc,ma.1,stamp]
    have e' : g y = (stamp T y,a) := by
      unfold g
      rw [Function.comp_apply,← e,Function.leftInverse_invFun cf.injective _]
    rw [e']
    exact ⟨rfl,ma,e⟩
  have lg : Local g w := by
    apply local_lift (loc_emb T) cf (near.mono fun y h => ⟨_,h.2.2⟩)
    change ∀ᶠ p in 𝓝 (g w), f p ∈ range (loc T)
    have b := band
    rw [← near.self_of_nhds.1] at b
    filter_upwards [continuous_fst.continuousAt.eventually b] with p hp
    obtain ⟨y,h,e⟩ := hp.2 p.2
    refine ⟨y,?_⟩
    simp [f,endLoc,loc,e.1,show T.height y = p.1.val from congrArg Subtype.val h]
  let u := Prod.map g (resizeH hr.symm)
  let a := Homeomorph.prodAssoc I A.M (V A.r)
  let b := Prod.map (id : I → I) (normalAdd A)
  let j := Prod.map (id : I → I) (resizeH hd)
  have eq : onSlab T =ᶠ[𝓝 (w,0)] j ∘ b ∘ a ∘ u := by
    filter_upwards [continuous_fst.continuousAt.eventually near] with z hz
    change onSlab T (z.1,z.2) =
      ((g z.1).1,resizeH hd (normalAdd A ((g z.1).2,resizeH hr.symm z.2)))
    rw [resizeH_val,resizeH_val,hz.1,hz.2.1.2 z.2]
  refine ⟨?_,?_⟩
  · have l := (homeo_local a _).comp (lg.prod (homeo_local (resizeH hr.symm) 0))
    have m : Local b ((a ∘ u) (w,0)) := by
      change Local b ((g w).1,(g w).2,resizeH hr.symm 0)
      rw [resizeH_val,show resize hr.symm 0 = 0 by rfl]
      exact (homeo_local (Homeomorph.refl I) _).prod (local_cycle A _)
    exact (((homeo_local ((Homeomorph.refl I).prodCongr (resizeH hd)) _).comp
      (m.comp l))).congr eq
  filter_upwards [continuous_fst.continuousAt.eventually near] with z hz
  exact congrArg Prod.fst (hz.2.1.2 z.2)
end IndexGeometry.TOP05.FramedCollapse

namespace IndexGeometry.TOP05.FramedCollapse
open BordismSpec Set Topology Filter FramedCollapseSpec
open scoped OnePoint unitInterval
open DeformationTrace (tailJoin)
variable {n : ℕ} {T : Tr n} {A B : F n}

lemma onSlab_cont (T : Tr n) : Continuous (onSlab T) :=
  toSlab_cont.comp (raw_cont _ (loc_emb T).continuous T.regular)

/-- A tube point lying in an end hyperplane has its foot in the same end. -/
def KeepsEnds (T : Tr n) (z : T.W × V T.r) : Prop :=
  ((onSlab T z).1 = 0 → T.height z.1 = 0) ∧
  ((onSlab T z).1 = 1 → T.height z.1 = 1)

lemma local_trace (ha : Collar T A 0) (hb : Collar T B 1) (w : T.W) :
    Local (onSlab T) (w,0) ∧ ∀ᶠ z in 𝓝 (w,(0 : V T.r)), KeepsEnds T z := by
  by_cases h : T.height w = 0 ∨ T.height w = 1
  · obtain ⟨C,hc⟩ : ∃ C : F n, Collar T C (stamp T w).val := by
      change ∃ C : F n, Collar T C (T.height w)
      rcases h with h|h
      · exact ⟨A,h.symm ▸ ha⟩
      · exact ⟨B,h.symm ▸ hb⟩
    obtain ⟨l,m⟩ := local_end (w := w) hc
    refine ⟨l,?_⟩
    filter_upwards [m] with z hz
    exact ⟨fun e => congrArg Subtype.val (hz.symm.trans e),
      fun e => congrArg Subtype.val (hz.symm.trans e)⟩
  have hi : T.W.model.IsInteriorPoint w := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change w ∉ T.W.model.boundary T.W
    exact fun hw => h ((T.boundary w).mp hw)
  obtain ⟨a,b⟩ := not_or.mp h
  have ht : T.height w ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne (T.interval w).1 (Ne.symm a),lt_of_le_of_ne (T.interval w).2 b⟩
  constructor
  · apply Local.comp (f := raw (loc T) T.data (T.framedStage rfl)) _
      (local_raw _ T.embedded T.regular T.normal w hi)
    apply local_slab
    simpa only [raw,map_zero,add_zero,loc,tailJoin] using ht
  · have ct := (onSlab_cont T).fst.subtype_val.continuousAt (x := (w,0))
    have m : ((onSlab T (w,0)).1).val ∈ Ioo (0:ℝ) 1 := by rw [slab_core]; exact ht
    filter_upwards [ct.eventually (isOpen_Ioo.eventually_mem m)] with z hz
    exact ⟨fun e => ((ne_of_gt hz.1) (congrArg Subtype.val e)).elim,
      fun e => ((ne_of_lt hz.2) (congrArg Subtype.val e)).elim⟩

lemma trace_open (ha : Collar T A 0) (hb : Collar T B 1) :
    ∀ᶠ c in atTop, IsOpenEmbedding (compress (onSlab T) c) ∧
      ∀ w v, KeepsEnds T (w,squeeze c v) := by
  let : CompactSpace T.W := T.compact
  refine globalize (P := KeepsEnds T) (onSlab_cont T) ?_ (fun w => (local_trace ha hb w).1)
    (fun w => (local_trace ha hb w).2)
  intro x y h
  simp only [slab_core] at h
  exact (loc_emb T).injective (congrArg fromSlab h)

lemma canonical_endpoint {t : I} (ha : Collar T A t.val)
    (hd : A.d = T.d) (hr : A.r = T.r) {c : ℝ}
    (he : IsOpenEmbedding (compress (normalAdd A) c))
    (ht : ∀ w v, (onSlab T (w,squeeze c v)).1 = t → T.height w = t.val) :
    FramedSlabSlicesSpec.Endpoint T A hd hr (canonical A c he) c (onSlab T) t := by
  obtain ⟨left,right⟩ := (end_band ha hd hr).self_of_nhds
  refine ⟨normalAdd A,fun _ _ => rfl,ht,?_,?_⟩
  · intro w hw
    have e : stamp T w = t := Subtype.ext hw
    obtain ⟨x,m⟩ := left w e
    exact ⟨x,fun v => by rw [m.2 v,e]⟩
  intro x
  obtain ⟨w,e,m⟩ := right x
  exact ⟨w,congrArg Subtype.val e,fun v => by rw [m.2 v,e]⟩

/-- Compress the trace and both normal tubes at a common scale. The comparison
paths on the two ends then allow arbitrary normalized tubes there. -/
theorem slabLaw : FramedCollapseSpec.slabLaw := by
  intro n T A B ha hb a b hd hr
  obtain ⟨_,_,_,hD,_,hR,_⟩ := id ha
  obtain ⟨_,_,_,kD,_,kR,_⟩ := id hb
  obtain ⟨c,⟨he,ht⟩,ea,eb⟩ :=
    ((trace_open ha hb).and ((cycle_open A).and (cycle_open B))).exists
  let a₀ := canonical A c ea
  let b₀ := canonical B c eb
  obtain ⟨H,hi,h0,h1⟩ := FramedSlabSlices.slices n T A B hD hR kD kR a₀ b₀ c
    (onSlab T) he (canonical_endpoint (t := 0) ha hD hR ea (fun w v => (ht w v).1))
    (canonical_endpoint (t := 1) hb kD kR eb (fun w v => (ht w v).2))
  exact FramedSlabTransport.transport n T.d T.r A B hD hR kD kR a₀ a b₀ b H hi h0 h1
    ⟨(collapseRep a).map,(collapseRep a₀).map,fun _ => rfl,fun _ => rfl,tube_path a a₀⟩
    ⟨(collapseRep b₀).map,(collapseRep b).map,fun _ => rfl,fun _ => rfl,tube_path b₀ b⟩
    hd hr

theorem collapseLaw : FramedCollapseSpec.collapseLaw :=
  collapse_of_geometry slabLaw tubes

end IndexGeometry.TOP05.FramedCollapse

/-! ### Comparison with the sequential sphere spectrum

The new suspension parameter in a cubical representative is its last coordinate.
In the suspension target it comes first in the reduced cylinder. The charts below
identify that cylinder with the one-point compactification by appending its
parameter to the Euclidean coordinates. This uses the same order on both sides.
-/

namespace IndexGeometry.TOP05.FramedCollapse.SequentialComparison
open BordismSpec FramedCollapseSpec Topology Set
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open scoped OnePoint unitInterval Topology.Homotopy

def intervalCoord : V 1 ≃ₜ Ioo (0:I) 1 :=
  (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).trans
    ((orderIsoIooNegOneOne ℝ).toHomeomorph.trans {
      toFun := fun x => by
        have h := x.property
        exact ⟨⟨(x.val+1)/2,by constructor <;> linarith [h.1,h.2]⟩,by
          change 0 < (x.val+1)/2 ∧ (x.val+1)/2 < 1
          constructor <;> linarith [h.1,h.2]⟩
      invFun := fun x => by
        have h : 0 < x.val.val ∧ x.val.val < 1 := x.property
        exact ⟨2*x.val.val-1,by constructor <;> linarith [h.1,h.2]⟩
      left_inv := fun x => Subtype.ext (by dsimp; ring)
      right_inv := fun x => Subtype.ext (Subtype.ext (by dsimp; ring))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.add continuous_const).div_const _
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact (continuous_const.mul continuous_subtype_val.subtype_val).sub continuous_const })

structure CircleParam where
  q : C(I,S 1)
  pole : ∀ t, q t = ∞ ↔ t = 0 ∨ t = 1
  unique : ∀ t u, q t = q u → q t ≠ ∞ → t = u
  onto : Function.Surjective q

variable {k d n : ℕ}

abbrev L (k : ℕ) := sphereSpectrum.{0}.stage k
abbrev Chart (k : ℕ) := {e : L k ≃ₜ S k // e (L k).point = ∞}

lemma pair_pole (x : S d) (y : S k) : pair (x,y) = ∞ ↔ x = ∞ ∨ y = ∞ := by
  cases x <;> cases y
  · exact iff_of_true rfl (.inl rfl)
  · exact iff_of_true rfl (.inl rfl)
  · exact iff_of_true rfl (.inr rfl)
  exact iff_of_false (OnePoint.coe_ne_infty _) (not_or.mpr ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _⟩)

lemma pair_inj {x z : S d} {y w : S k} (h : pair (x,y) = pair (z,w))
    (m : pair (x,y) ≠ ∞) : x = z ∧ y = w := by
  have l := not_or.mp (mt (pair_pole x y).mpr m)
  have r := not_or.mp (mt (pair_pole z w).mpr (h ▸ m : pair (z,w) ≠ ∞))
  cases x with
  | none => exact (l.1 rfl).elim
  | some a =>
    cases y with
    | none => exact (l.2 rfl).elim
    | some b =>
      cases z with
      | none => exact (r.1 rfl).elim
      | some c =>
        cases w with
        | none => exact (r.2 rfl).elim
        | some e =>
          have eq : (a,b) = (c,e) := (join d k).injective (OnePoint.coe_injective h)
          cases eq
          exact ⟨rfl,rfl⟩

def advance (r : CircleParam) (e : Chart k) : Chart (k+1) := by
  let X := L k
  let f : C(I × X,S (k+1)) := ⟨fun p => pair (e.val p.2,r.q p.1),pair_continuous.comp
    ((e.val.continuous.comp continuous_snd).prodMk (r.q.continuous.comp continuous_fst))⟩
  have m (p : I × X) : f p = ∞ ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point := by
    change pair (e.val p.2,r.q p.1) = ∞ ↔ _
    rw [pair_pole,r.pole,show e.val p.2 = ∞ ↔ p.2 = X.point from
      ⟨fun h => e.val.injective (h.trans e.property.symm),fun h => (congrArg e.val h).trans e.property⟩]
    tauto
  let g := suspDesc (X := X) (Y := based (S (k+1)) ∞) f (fun p h => (m p).mpr h)
  have b : Function.Bijective g := by
    constructor
    · intro a b
      refine Quot.inductionOn a ?_
      rintro ⟨t,x⟩
      refine Quot.inductionOn b ?_
      rintro ⟨u,y⟩ h
      change f (t,x) = f (u,y) at h
      by_cases z : f (t,x) = ∞
      · exact Quot.sound ⟨(m _).mp z,(m _).mp (h.symm.trans z)⟩
      obtain ⟨a,b⟩ := pair_inj (x := e.val x) (z := e.val y) (y := r.q t) (w := r.q u) h z
      have ht := r.unique t u b (fun h => z ((pair_pole _ _).mpr (.inr h)))
      exact congrArg (Quot.mk _) (Prod.ext ht (e.val.injective a))
    · intro y
      obtain ⟨⟨x,v⟩,h⟩ := (pair_quotient (d := k) (l := 1)).surjective y
      obtain ⟨t,rfl⟩ := r.onto v
      obtain ⟨z,rfl⟩ := e.val.surjective x
      exact ⟨suspMk X t z,h⟩
  let : CompactSpace X := e.val.symm.compactSpace
  let : CompactSpace (L (k+1)) := @Quot.compactSpace (I × X) _ _ inferInstance
  let E := Equiv.ofBijective g b
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := E) g.hom.continuous,g.point_eq⟩

def levelChart (r : CircleParam) : (k : ℕ) → Chart k
  | 0 => by
    let h : ULift.{0} Bool ≃ S 0 := {
      toFun := fun b => if b.down then ↑(0 : V 0) else ∞
      invFun := fun x => x.elim ⟨false⟩ fun _ => ⟨true⟩
      left_inv := by rintro ⟨_|_⟩ <;> rfl
      right_inv := by
        intro x
        cases x with
        | none => rfl
        | some v => exact congrArg OnePoint.some (Subsingleton.elim _ v) }
    have hh : Continuous h := continuous_of_discreteTopology
    exact ⟨hh.homeoOfEquivCompactToT2,rfl⟩
  | k+1 => advance r (levelChart r k)

lemma chart_step (r : CircleParam) (t : I) (x : L k) :
    (levelChart r (k+1)).val (suspMk (L k) t x) = pair ((levelChart r k).val x,r.q t) := by
  rw [levelChart]
  rfl
end IndexGeometry.TOP05.FramedCollapse.SequentialComparison

namespace IndexGeometry.TOP05.FramedCollapse.SequentialComparison
open BordismSpec FramedCollapseSpec Topology Set
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open scoped OnePoint unitInterval Topology.Homotopy
variable {k d n : ℕ}
open private sphereIdentityLoop_eq_point sphereIdentityLoop_fibers sphereIdentityLoop_surj_or_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
variable (r : CircleParam)

def cube (d : ℕ) : C((Fin d → I),S d) :=
  ⟨_, (levelChart r d).val.continuous.comp (sphereIdentityLoop.{0} d).val.continuous⟩

lemma cube_pole (x : Fin d → I) :
    cube r d x = ∞ ↔ x ∈ Cube.boundary (Fin d) := by
  constructor
  · intro h
    exact sphereIdentityLoop_eq_point.{0} d x
      ((levelChart r d).val.injective (h.trans (levelChart r d).property.symm))
  · intro h
    exact (congrArg (levelChart r d).val (GenLoop.boundary (sphereIdentityLoop d) x h)).trans
      (levelChart r d).property

lemma cube_fiber {x y : Fin d → I} (h : cube r d x = cube r d y) :
    x = y ∨ x ∈ Cube.boundary (Fin d) ∧ y ∈ Cube.boundary (Fin d) :=
  sphereIdentityLoop_fibers.{0} d x y ((levelChart r d).val.injective h)

lemma cube_quotient (hd : 0 < d) : IsQuotientMap (cube r d) := by
  apply (cube r d).continuous.isClosedMap.isQuotientMap (cube r d).continuous
  intro y
  obtain ⟨a,rfl⟩ := (levelChart r d).val.surjective y
  rcases sphereIdentityLoop_surj_or_point.{0} d a with rfl|⟨v,rfl⟩
  · exact ⟨0, ((cube_pole r _).mpr ⟨⟨0,hd⟩,.inl rfl⟩).trans (levelChart r d).property.symm⟩
  exact ⟨v,rfl⟩

def loop (f : Rep d k) : CubicalLoop d (L k) :=
  ⟨⟨_,(levelChart r k).val.symm.continuous.comp (f.map.continuous.comp (cube r d).continuous)⟩,
   fun v hv => by
    apply (levelChart r k).val.injective
    change (levelChart r k).val ((levelChart r k).val.symm (f.map (cube r d v))) = _
    rw [Homeomorph.apply_symm_apply,(cube_pole r v).mpr hv,f.based,(levelChart r k).property]⟩

lemma loop_apply (f : Rep d k) (v : Fin d → I) :
    (levelChart r k).val (loop r f v) = f.map (cube r d v) :=
  (levelChart r k).val.apply_symm_apply _

lemma loop_step (f : Rep d k) : loop r (suspend f 1) = suspendLoop (loop r f) := by
  apply GenLoop.ext
  intro v
  apply (levelChart r (k+1)).val.injective
  rw [loop_apply]
  change _ = (levelChart r (k+1)).val (suspMk (L k) _ _)
  have eq : cube r (d+1) v = pair (cube r d (Fin.init v),r.q (v (Fin.last d))) :=
    chart_step r (v (Fin.last d)) (sphereIdentityLoop d (Fin.init v))
  rw [chart_step,loop_apply,eq]
  exact lift_pair f _

lemma loop_surjective (hd : 0 < d) : Function.Surjective (loop (k := k) (d := d) r) := by
  intro a
  let u : C((Fin d → I), S k) := ⟨_,(levelChart r k).val.continuous.comp a.val.continuous⟩
  have hc : Function.FactorsThrough u (cube r d) := by
    intro x y h
    rcases cube_fiber r h with rfl|⟨i,j⟩
    · rfl
    exact congrArg (levelChart r k).val ((GenLoop.boundary a x i).trans (GenLoop.boundary a y j).symm)
  let f := (cube_quotient r hd).lift u hc
  have ef (v : Fin d → I) : f (cube r d v) = (levelChart r k).val (a v) :=
    ContinuousMap.congr_fun ((cube_quotient r hd).lift_comp u hc) v
  have hf : f ∞ = ∞ := by
    have m : (0 : Fin d → I) ∈ Cube.boundary (Fin d) := ⟨⟨0,hd⟩,.inl rfl⟩
    rw [← (cube_pole r _).mpr m,ef,GenLoop.boundary a _ m,(levelChart r k).property]
  refine ⟨⟨f,hf⟩,?_⟩
  apply GenLoop.ext
  intro v
  apply (levelChart r k).val.injective
  exact (loop_apply _ _ _).trans (ef v)

lemma loop_homotopy {f g : Rep d k} (hd : 0 < d) :
    GenLoop.Homotopic (loop r f) (loop r g) ↔ f.map.HomotopicRel g.map {∞} := by
  constructor
  · rintro ⟨H⟩
    let q : C(I × (Fin d → I),I × S d) :=
      ⟨fun z => (z.1,cube r d z.2),continuous_fst.prodMk ((cube r d).continuous.comp continuous_snd)⟩
    have hq : IsQuotientMap q := by
      apply q.continuous.isClosedMap.isQuotientMap q.continuous
      rintro ⟨t,x⟩
      obtain ⟨v,h⟩ := (cube_quotient r hd).surjective x
      exact ⟨(t,v),Prod.ext rfl h⟩
    let m : C(I × (Fin d → I),S k) := ⟨_,(levelChart r k).val.continuous.comp H.continuous⟩
    have fac : Function.FactorsThrough m q := by
      rintro ⟨t,x⟩ ⟨s,y⟩ h
      obtain ⟨rfl,h'⟩ := (show t = s ∧ cube r d x = cube r d y from Prod.mk.inj h)
      rcases cube_fiber r h' with rfl|⟨i,j⟩
      · rfl
      exact congrArg (levelChart r k).val (((H.eq_fst t i).trans
        (GenLoop.boundary (loop r f) x i)).trans ((H.eq_fst t j).trans
          (GenLoop.boundary (loop r f) y j)).symm)
    let F := hq.lift m fac
    have ef (t : I) (x) : F (t,cube r d x) = (levelChart r k).val (H (t,x)) :=
      ContinuousMap.congr_fun (hq.lift_comp m fac) (t,x)
    refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro x
      obtain ⟨v,rfl⟩ := (cube_quotient r hd).surjective x
      exact (ef 0 v).trans ((congrArg _ (H.apply_zero v)).trans (loop_apply r f v))
    · intro x
      obtain ⟨v,rfl⟩ := (cube_quotient r hd).surjective x
      exact (ef 1 v).trans ((congrArg _ (H.apply_one v)).trans (loop_apply r g v))
    rintro t _ rfl
    have b : (0 : Fin d → I) ∈ Cube.boundary (Fin d) := ⟨⟨0,hd⟩,.inl rfl⟩
    rw [← (cube_pole r _).mpr b]
    exact (ef t 0).trans ((congrArg _ (H.eq_fst t b)).trans (loop_apply r f 0))
  rintro ⟨H⟩
  refine ⟨{ toFun := fun p => (levelChart r k).val.symm (H (p.1,cube r d p.2)),
            continuous_toFun := (levelChart r k).val.symm.continuous.comp
              (H.continuous.comp (continuous_fst.prodMk
                ((cube r d).continuous.comp continuous_snd))),
            map_zero_left := fun x => congrArg _ (H.apply_zero _),
            map_one_left := fun x => congrArg _ (H.apply_one _),
            prop' := ?_ }⟩
  intro t x hx
  exact congrArg (levelChart r k).val.symm
    (H.eq_fst t (show cube r d x ∈ ({∞} : Set (S d)) from (cube_pole r x).mpr hx))
end IndexGeometry.TOP05.FramedCollapse.SequentialComparison

namespace IndexGeometry.TOP05.FramedCollapse.SequentialComparison
open BordismSpec FramedCollapseSpec Topology Set
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open scoped OnePoint unitInterval Topology.Homotopy
variable {k d n : ℕ}
open CategoryTheory CategoryTheory.Limits

abbrev D (n : ℕ) := stablePiDiagram sphereSpectrum.{0} n
abbrev degree (n i : ℕ) := excessDegree n + i + 2
abbrev rank (n i : ℕ) := tailStart n + i
abbrev AtStage (n i : ℕ) := Rep (degree n i) (rank n i)
abbrev SphereGroup (n : ℕ) := (stablePi sphereSpectrum.{0} n : Type)

lemma size (n i : ℕ) : degree n i = n + rank n i := by
  have h := tail_degree n i
  unfold degree rank
  omega

variable (r : CircleParam) (n i : ℕ)
def entry (f : AtStage n i) : (D n).obj i := Quotient.mk' (loop r f)
lemma entry_onto : Function.Surjective (entry r n i) := by
  intro x
  change HomotopyGroup.Pi (degree n i) (L (rank n i)) (L (rank n i)).point at x
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  obtain ⟨f,rfl⟩ := loop_surjective r (show 0 < degree n i by unfold degree; omega) a
  exact ⟨f,rfl⟩

lemma entry_eq (f g : AtStage n i) :
    entry r n i f = entry r n i g ↔ f.map.HomotopicRel g.map {∞} := by
  exact Quotient.eq.trans (loop_homotopy r (by omega))

lemma entry_step (f : AtStage n i) :
    (D n).map (homOfLE (Nat.le_succ i)) (entry r n i f) = entry r n (i+1) (suspend f 1) := by
  unfold D stablePiDiagram
  dsimp only
  rw [Functor.ofSequence_map_homOfLE_succ]
  have h : mapLoop (sphereSpectrum.structureMap (rank n i)) (suspendLoop (loop r f)) =
      loop r (suspend f 1) := by
    rw [loop_step]
    rfl
  exact congrArg Quotient.mk' h

def imageStage (f : AtStage n i) : SphereGroup n := colimit.ι (D n) i (entry r n i f)

lemma image_step (f : AtStage n i) :
    imageStage r n i f = imageStage r n (i+1) (suspend f 1) := by
  unfold imageStage
  rw [← entry_step r n i f]
  exact (colimit.w_apply _ _ _).symm

/-- Equality in the filtered colimit is witnessed at a common finite stage. -/
lemma stable_of_image {j : ℕ} (f : AtStage n i) (g : AtStage n j)
    (h : imageStage r n i f = imageStage r n j g) :
    stable (size n i) f = stable (size n j) g := by
  have m : ∀ (i j : ℕ) (a : i ⟶ j) (u : AtStage n i),
      ∃ v : AtStage n j, (D n).map a (entry r n i u) = entry r n j v ∧
        stable (size n i) u = stable (size n j) v := by
    intro i j a u
    have h := leOfHom a
    induction h with
    | refl =>
      rw [Subsingleton.elim a (𝟙 i),(D n).map_id]
      exact ⟨u,rfl,rfl⟩
    | @step j h ih =>
      obtain ⟨v,e,l⟩ := ih (homOfLE h)
      rw [Subsingleton.elim a (homOfLE h ≫ homOfLE (Nat.le_succ j)),(D n).map_comp,
        ConcreteCategory.comp_apply,e]
      exact ⟨_,entry_step r n j v,l.trans (stable_suspend v _ 1)⟩
  obtain ⟨z,a,b,e⟩ := (Concrete.colimit_rep_eq_iff_exists (D n)
    (entry r n i f) (entry r n j g)).mp h
  obtain ⟨u,h1,h2⟩ := m i z a f
  obtain ⟨v,h3,h4⟩ := m j z b g
  exact h2.trans ((Quot.sound (.path (size n z)
    ((entry_eq r n z u v).mp (h1.symm.trans (e.trans h3))))).trans h4.symm)

lemma image_onto (y : SphereGroup n) : ∃ i f, imageStage r n i f = y := by
  obtain ⟨i,x,rfl⟩ := Concrete.colimit_exists_rep (D n) y
  obtain ⟨f,rfl⟩ := entry_onto r n i x
  exact ⟨i,f,rfl⟩

lemma suspend_succ (f : Rep d k) (l : ℕ) : suspend (suspend f l) 1 = suspend f (l+1) := by
  refine susp_unique (d := d) (k := k) (l := l+1) (f := f) ?_
  intro x t
  obtain ⟨⟨v,w⟩,rfl⟩ := (join l 1).surjective t
  have eq (y : V d) : Fin.append (Fin.append y v) w = Fin.append y (join l 1 (v,w)) := by
    rw [Fin.append_assoc]
    rfl
  rw [← eq,suspend_spec,suspend_spec]
  cases f.map ↑x with
  | none => rfl
  | some y =>
    exact congrArg OnePoint.some (show Fin.append (Fin.append y v) w =
      Fin.append y (join l 1 (v,w)) by rw [Fin.append_assoc]; rfl)

lemma suspend_nil (f : Rep d k) : suspend f 0 = f := by
  symm
  refine susp_unique (d := d) (k := k) (l := 0) (f := f) (g := f) ?_
  intro x y
  have eq (m : ℕ) (x : V m) : Fin.append x y = x := by
    funext i
    exact Fin.append_left x y i
  rw [eq]
  cases f.map ↑x with
  | none => rfl
  | some v => exact congrArg OnePoint.some (eq k v).symm

def castRep {e l : ℕ} (h : d = e) (j : k = l) (f : Rep d k) : Rep e l := by
  subst e l
  exact f

lemma castRep_succ {e l : ℕ} (h : d = e) (j : k = l) (f : Rep d k) :
    castRep (congrArg Nat.succ h) (congrArg Nat.succ j) (suspend f 1) =
      suspend (castRep h j f) 1 := by subst e l; rfl

lemma castRep_path {e l : ℕ} (h : d = e) (j : k = l) (f g : Rep d k)
    (m : f.map.HomotopicRel g.map {∞}) :
    (castRep h j f).map.HomotopicRel (castRep h j g).map {∞} := by subst e l; exact m

lemma castRep_stable {e l : ℕ} (h : d = e) (j : k = l) (f : Rep d k)
    (s : d = n+k) (t : e = n+l) :
    stable t (castRep h j f) = stable s f := by subst e l; rfl

def inDiagram (h : d = n+k) (hi : k = rank n i) (f : Rep d k) : SphereGroup n :=
  imageStage r n i (castRep (by rw [size,← hi,h]) hi f)

/-- Suspending twice puts even the lowest degrees in the abelian range. -/
def compare (h : d = n+k) (f : Rep d k) : SphereGroup n :=
  inDiagram r n (k+2-tailStart n) (by omega : d+2 = n+(k+2))
    (by unfold rank tailStart; omega) (suspend f 2)

lemma compare_step (h : d = n+k) (f : Rep d k) :
    compare r n h f = compare r n (by omega : d+1 = n+(k+1)) (suspend f 1) := by
  have aux (i j : ℕ) (a : k+2 = rank n i) (b : k+1+2 = rank n j) :
      inDiagram r n i (by omega : d+2 = n+(k+2)) a (suspend f 2) =
      inDiagram r n j (by omega : d+1+2 = n+(k+1+2)) b (suspend (suspend f 1) 2) := by
    have eq : j = i+1 := by unfold rank at *; omega
    subst j
    have m : suspend (suspend f 1) 2 = suspend (suspend f 2) 1 := by
      rw [← suspend_succ (suspend f 1) 1,suspend_succ f 1]
    unfold inDiagram
    rw [m,image_step,← castRep_succ]
  exact aux _ _ _ _

lemma compare_stage (f : AtStage n i) :
    compare r n (size n i) f = imageStage r n i f := by
  have aux (j : ℕ) (a : rank n i + 2 = rank n j) :
      inDiagram r n j (by have := size n i; omega : degree n i + 2 = n+(rank n i + 2))
        a (suspend f 2) = imageStage r n i f := by
    have eq : j = i+2 := by unfold rank at *; omega
    subst j
    rw [image_step r n i,image_step r n (i+1),suspend_succ]
    rfl
  exact aux _ _

lemma compare_suspend (h : d = n+k) (f : Rep d k) (l : ℕ) :
    compare r n h f = compare r n (by omega : d+l = n+(k+l)) (suspend f l) := by
  induction l with
  | zero => rw [suspend_nil]
  | succ l ih => exact ih.trans ((compare_step r n _ (suspend f l)).trans
      (congrArg (compare r n _) (suspend_succ f l)))

lemma compare_path (h : d = n+k) {f g : Rep d k} (m : f.map.HomotopicRel g.map {∞}) :
    compare r n h f = compare r n h g := by
  unfold compare inDiagram imageStage
  exact congrArg _ ((entry_eq r n _ _ _).mpr
    (castRep_path _ _ _ _ (suspend_path m 2)))

def toGroup : Stem n → SphereGroup n :=
  Quot.lift (fun s : Stage n => compare r n s.size s.rep) (by
    intro s t h
    cases h with
    | path h m => exact compare_path r n h m
    | @susp d k l h f g m =>
      obtain rfl := susp_unique m
      exact compare_suspend r n h f l)

/-- Identify the quotient of finite framed sphere maps with the underlying
set of the sequential stable homotopy group, using its cofinal index tail. -/
def equivalence : Stem n ≃ SphereGroup n := by
  apply Equiv.ofBijective (toGroup r n)
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro a
    refine Quot.inductionOn y ?_
    intro b h
    change compare r n a.size a.rep = compare r n b.size b.rep at h
    unfold compare inDiagram at h
    have e := stable_of_image r n _ _ _ h
    rw [castRep_stable n _ _ _ (show a.d+2 = n+(a.k+2) by have := a.size; omega),
      castRep_stable n _ _ _ (show b.d+2 = n+(b.k+2) by have := b.size; omega)] at e
    exact (stable_suspend _ a.size 2).trans (e.trans (stable_suspend _ b.size 2).symm)
  intro y
  obtain ⟨i,f,h⟩ := image_onto r n y
  exact ⟨stable (size n i) f,(compare_stage r n i f).trans h⟩

end IndexGeometry.TOP05.FramedCollapse.SequentialComparison

namespace IndexGeometry.TOP05.FramedCollapse.SequentialComparison
open BordismSpec FramedCollapseSpec Topology Set
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open scoped OnePoint unitInterval Topology.Homotopy
variable {k d n : ℕ}

/-- The open Euclidean line parametrizes the open interval, and the two
endpoints give the pole. -/
def parameter : CircleParam := by
  let e : V 1 → I := Subtype.val ∘ intervalCoord
  have he : IsOpenEmbedding e := isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
    intervalCoord.isOpenEmbedding
  have m (t : I) : t ∈ range e ↔ t ∈ Ioo (0:I) 1 := by
    constructor
    · rintro ⟨x,rfl⟩
      exact (intervalCoord x).property
    · intro ht
      exact ⟨intervalCoord.symm ⟨t,ht⟩,congrArg Subtype.val
        (intervalCoord.apply_symm_apply ⟨t,ht⟩)⟩
  have h (t : I) : CollapseSpec.inverse e t = ∞ ↔ t = 0 ∨ t = 1 := by
    constructor
    · intro h
      by_contra ne
      obtain ⟨a,b⟩ := not_or.mp ne
      obtain ⟨x,rfl⟩ := (m t).mpr
        ⟨lt_of_le_of_ne (show (0:I) ≤ t from t.property.1) (Ne.symm a),
         lt_of_le_of_ne (show t ≤ (1:I) from t.property.2) b⟩
      exact OnePoint.coe_ne_infty _ ((Collapse.inside he.injective x).symm.trans h)
    · intro h
      apply Collapse.outside
      rw [m]
      rcases h with rfl|rfl <;> simp
  refine ⟨⟨_,Collapse.inverse_continuous he⟩,h,?_,?_⟩
  · intro t u eq ne
    change CollapseSpec.inverse e t = CollapseSpec.inverse e u at eq
    cases a : CollapseSpec.inverse e t with
    | infty => exact (ne a).elim
    | coe x =>
      exact ((Collapse.finite_iff he.injective t x).mp a).symm.trans
        ((Collapse.finite_iff he.injective u x).mp (eq.symm.trans a))
  intro x
  cases x with
  | none => exact ⟨0,(h 0).mpr (.inl rfl)⟩
  | some x => exact ⟨e x,Collapse.inside he.injective x⟩

end IndexGeometry.TOP05.FramedCollapse.SequentialComparison

namespace IndexGeometry.TOP05.FramedCollapse
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open FramedCollapseSpec SequentialComparison

/-- Comparison with the sequential sphere group as a set. The chart places
the new interval coordinate last, just as in the cubical suspension map. -/
def stemEquiv (n : ℕ) : Stem n ≃ (stablePi sphereSpectrum.{0} n : Type) :=
  equivalence parameter n

lemma stemEquiv_stable (n i : ℕ) (f : AtStage n i) :
    stemEquiv n (stable (size n i) f) = imageStage parameter n i f :=
  compare_stage parameter n i f

end IndexGeometry.TOP05.FramedCollapse
