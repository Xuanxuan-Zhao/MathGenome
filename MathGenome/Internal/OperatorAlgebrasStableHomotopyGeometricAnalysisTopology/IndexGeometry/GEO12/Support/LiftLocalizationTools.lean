import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalizationTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.Results
open Psi LiftApproximation LiftBundleGeometry

variable {M N : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ}

theorem entry_unique (r : Piece D T) {a : Sym M.dim} {P Q : Action D T}
    (hP : r.Realizes a P) (hQ : r.Realizes a Q) : P = Q := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  obtain ⟨p,u,hu,h⟩ := hP f
  obtain ⟨q,v,hv,g⟩ := hQ f
  by_cases hx : r.C.base x ∈ (r.C.atlas.chart (r.W.idx r.k)).source
  · apply (T.coord (r.C.center (r.W.idx r.k)) x).injective
    funext l
    have eq : (u : E M.dim → ℂ) = v := funext fun t => (hu t).trans (hv t).symm
    have hz := (r.C.atlas.chart (r.W.idx r.k)).map_source hx
    have h₁ := h l _ hz
    have h₂ := g l _ hz
    rw [Op,eq] at h₁
    rw [Op] at h₂
    have he := h₁.trans h₂.symm
    let e := r.C.atlas.chart (r.W.idx r.k)
    have hy : r.C.base.symm (e.symm (e (r.C.base x))) = x :=
      (congrArg r.C.base.symm (e.left_inv hx)).trans (r.C.base.symm_apply_apply x)
    let read := fun (s : T.sections) (z : M) => T.coord (r.C.center (r.W.idx r.k)) z (s.val z) l
    exact (congrArg (read (P f)) hy).symm.trans (he.trans (congrArg (read (Q f)) hy))
  · have hn := mt (r.W.block_subset r.k (a := r.C.base x)) hx
    exact (p x hn).trans (q x hn).symm

theorem entry_slice (slices : LiftApproximation.Spec.slices) (r : Piece D T)
    {P : Action D T} (h : r.Realizes r.uncut P) (f : D.sections) (y : E r.q) :
    ∃ u : Tests r.p, (∀ x, u x = r.η (r.axes.coord.symm (x,y)) *
        chartComponent r.C D r.j f r.b (r.axes.coord.symm (x,y))) ∧
      ∀ l x, r.axes.coord.symm (x,y) ∈ patch r.C.atlas (r.W.idx r.k) →
        chartComponent r.C T (r.W.idx r.k) (P f) l (r.axes.coord.symm (x,y)) =
          if l = r.r then r.W.outCut r.k (r.axes.coord.symm (x,y)) * Op r.a u x else 0 := by
  obtain ⟨_,v,hv,hg⟩ := h f
  obtain ⟨u,hu,hop⟩ := slices r.axes r.order (whole v) y
  refine ⟨u,fun x => (hu x).trans (hv _),?_⟩
  intro l x hx
  rw [hg l _ hx, ← hop x]
  rfl

theorem single_realizations (partialActions : LiftApproximation.Spec.partialActions)
    (hM : Closed M) (r : Piece D T) :
    ∃ (P : Action D T) (Q : ℝ → Action D T), r.Realizes r.uncut P ∧
      ∀ ε ∈ Ioo (0:ℝ) 1, r.Realizes (r.cut ε) (Q ε) := by
  obtain ⟨P,Q,hP,hQ,_⟩ := partialActions hM (fun _ : Fin 1 => r)
  exact ⟨P 0,Q 0,hP 0,hQ 0⟩


variable (d : BundleData)

theorem vertical_unique {A : Action d.V d.V'} {s : d.D.total.sections}
    {t u : d.W.total.sections}
    (ht : ∀ q, VerticalFormula d A s t q) (hu : ∀ q, VerticalFormula d A s u q) :
    t = u := by
  apply Subtype.ext
  funext m
  obtain ⟨q,y,hm⟩ : ∃ q y, d.Z.pair q y = m := ⟨_,_,d.Z.onto m⟩
  subst m
  apply (d.W.rows (d.P.π q) q y).injective
  funext k
  obtain ⟨v,hv,h⟩ := ht q (d.P.π q) k
  obtain ⟨w,hw,g⟩ := hu q (d.P.π q) k
  have e : v = w := Subtype.ext (funext fun z => (hv z).trans (hw z).symm)
  subst w
  exact (h y).symm.trans (g y)

private theorem subst_inj {X : Type} (F : X → Type) {x y : X} (e : x = y)
    (u v : F x) (h : (e ▸ u : F y) = (e ▸ v : F y)) : u = v := by
  subst y
  exact h

theorem horizontal_unique {A : Action d.E d.E'} {s : d.D.total.sections}
    {t u : d.H.total.sections} {i : Fin d.P.n}
    (ht : HorizontalFormula d A s t i) (hu : HorizontalFormula d A s u i) :
    t = u := by
  apply Subtype.ext
  funext m
  by_cases hm : m ∈ d.Z.region i
  · obtain ⟨x,hx,y,e⟩ : ∃ x ∈ d.P.U i, ∃ y, d.Z.enter i (x,y) = m :=
      ⟨_,hm,_,LiftBundleGeometry.Results.enter_leave d.Z i m hm⟩
    subst m
    apply (d.H.cols y (d.P.sec i x) y).injective
    funext l
    obtain ⟨v,hv,h⟩ := ht.2 y y l
    obtain ⟨w,hw,g⟩ := hu.2 y y l
    have e : v = w := by
      apply Subtype.ext
      funext z
      by_cases hz : z ∈ d.P.U i
      · exact (h z hz).1.trans (g z hz).1.symm
      exact (hv z hz).trans (hw z hz).symm
    subst w
    have he := (h x hx).2.trans (g x hx).2.symm
    unfold Coeff.col at he
    exact subst_inj d.E'.fiber (d.P.proj i x hx) _ _ he
  exact (ht.1 m hm).trans (hu.1 m hm).symm

theorem slice_unique {H H' : Action d.D.total d.H.total} {W W' : Action d.D.total d.W.total}
    (h : SliceLift d H W) (h' : SliceLift d H' W') : H = H' ∧ W = W' := by
  constructor
  · apply LinearMap.ext
    intro s
    obtain ⟨u,hu,fu⟩ := h.1 s
    obtain ⟨v,hv,fv⟩ := h'.1 s
    rw [hu,hv]
    exact Finset.sum_congr rfl fun i _ => horizontal_unique d (fu i) (fv i)
  exact LinearMap.ext fun s => vertical_unique d (h.2 s) (h'.2 s)



attribute [local instance] complexMul

theorem vertical_input (s : d.D.total.sections) (q : d.P.Q) (a : d.X)
    (k : Fin d.E.rank) :
    ∃ v : d.V.sections, ∀ y, v.val y = d.D.rows a q y (s.val _) k := by
  let c := d.P.π q
  have hrow (y : d.F) (u : d.D.total.fiber (d.Z.pair q y)) (b : d.F) (l : Fin d.V.rank) :
      d.V.coord b y (d.D.rows a q y u k) l =
        ∑ j, d.V.coord b y (d.D.rows c q y u j) l *
          d.E.coord a c ((d.E.coord c c).symm (Pi.single j 1)) k := by
    simp only [d.D.rectangle]
    let w := d.D.cols b q y u l
    have he : w = (d.E.coord c c).symm (d.E.coord c c w) := by simp
    change d.E.coord a c w k = _
    conv_lhs => rw [he,pi_eq_sum_univ' (d.E.coord c c w)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  refine ⟨⟨fun y => d.D.rows a q y (s.val _) k,?_⟩,fun _ => rfl⟩
  intro b l
  have hp : ContMDiff d.F.model (d.P.Q.model.prod d.F.model) ∞ (fun y : d.F => (q,y)) :=
    (contMDiff_const (c := q)).prodMk contMDiff_id
  have hf : Smooth d.F d.M (d.Z.pair q) := d.Z.smooth.comp hp
  let L := fun (y : d.F) (j : Fin d.E.rank) =>
    (LinearMap.proj l).comp ((LinearMap.proj j).comp (d.D.frame c b q y).toLinearMap)
  refine ContMDiffOn.congr (f := fun y => ∑ j, d.V.coord b y (d.D.rows c q y (s.val _) j) l *
    d.E.coord a c ((d.E.coord c c).symm (Pi.single j 1)) k) ?_ (fun y _ => hrow y _ b l)
  apply contMDiffOn_finsetSum
  intro j _
  refine ContMDiffOn.mul ?_ contMDiffOn_const
  exact smooth_read (d.Z.pair q) hf.contMDiffOn (fun y => L y j)
    (fun m u => (d.D.forward c b m u j l).comp hp.contMDiffOn
      (fun _ hy => ⟨d.E.covers c,hy.1.2,hy.2⟩)) s



theorem col_coord {K : CompactGroup} {X F : Manifold} {P : Principal K X}
    {r : BaseAction K F} {Z : Associated P r M}
    {G : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}
    (C : Coeff Z G L) (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y b : F)
    (u : C.total.fiber (Z.enter i (x,y))) (l : Fin V.rank) (a : X) (k : Fin G.rank) :
    G.coord a x (C.col i x hx y b u l) k =
      V.coord b y (C.rows a (P.sec i x) y u k) l := by
  refine Eq.trans ?_ (C.rectangle a b (P.sec i x) y u k l).symm
  have aux {z : X} (e : z = x) (v : G.fiber z) :
      G.coord a x (e ▸ v) k = G.coord a z v k := by subst z; rfl
  exact aux (P.proj i x hx) _

theorem horizontal_read (s : d.D.total.sections) (i : Fin d.P.n) (y b : d.F)
    (l : Fin d.V.rank) (a : d.X) (k : Fin d.E.rank) :
    ScalarOn d.X (d.P.U i ∩ d.E.patch a)
      (fun x => d.V.coord b y (d.D.rows a (d.P.sec i x) y (s.val _) k) l) := by
  let U := d.P.U i ∩ d.E.patch a
  let f := fun x => d.Z.enter i (x,y)
  have hp : ContMDiffOn d.X.model (d.P.Q.model.prod d.F.model) ∞
      (fun x : d.X => (d.P.sec i x,y)) U :=
    ((d.P.secSmooth i).mono inter_subset_left).prodMk contMDiffOn_const
  have hf : ContMDiffOn d.X.model d.M.model ∞ f U := d.Z.smooth.comp_contMDiffOn hp
  let L := fun (x : d.X) (j : Fin d.V.rank) =>
    (LinearMap.proj j).comp ((LinearMap.proj k).comp
      (d.D.frame a y (d.P.sec i x) y).toLinearMap)
  have hs (j) : ScalarOn d.X U (fun x => L x j (s.val (f x))) := by
    apply smooth_read f hf (fun x => L x j) _ s
    intro m u
    refine (d.D.forward a y m u k j).comp (hp.mono inter_subset_left) ?_
    intro x hx
    exact ⟨(d.P.proj i x hx.1.1).symm ▸ hx.1.2,d.V.covers y,hx.2⟩
  let A := fun v => d.V.coord b y ((d.V.coord y y).symm v) l
  refine ContMDiffOn.congr (f := fun x => ∑ j, L x j (s.val (f x)) *
    A (Pi.single j 1)) (contMDiffOn_finsetSum fun j _ =>
      (hs j).mul contMDiffOn_const) ?_
  intro x _
  let v := d.D.rows a (d.P.sec i x) y (s.val _) k
  change d.V.coord b y v l = _
  have he : d.V.coord b y v l = A (d.V.coord y y v) := by simp [A]
  rw [he]
  conv_lhs => arg 1; rw [pi_eq_sum_univ' (d.V.coord y y v)]
  simp only [A,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem horizontal_input (s : d.D.total.sections) (i : Fin d.P.n) (y b : d.F)
    (l : Fin d.V.rank) :
    ∃ v : d.E.sections, (∀ x ∉ d.P.U i, v.val x = 0) ∧
      ∀ x (hx : x ∈ d.P.U i),
        v.val x = (d.P.φ i x : ℂ) • d.D.col i x hx y b (s.val _) l := by
  classical
  let v : ∀ x, d.E.fiber x := fun x => if h : x ∈ d.P.U i then
    (d.P.φ i x : ℂ) • d.D.col i x h y b (s.val _) l else 0
  refine ⟨⟨v,?_⟩,fun x hx => dite_eq_right hx,fun x hx => dite_eq_left hx⟩
  intro a k
  apply contMDiffOn_of_locally_contMDiffOn
  intro z _
  by_cases hz : z ∈ d.P.U i
  · refine ⟨d.P.U i,d.P.opened i,hz,?_⟩
    have hφ : ScalarOn d.X univ (fun x => (d.P.φ i x : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (d.P.scalar i)
    refine ContMDiffOn.congr ((hφ.mono (subset_univ _)).mul
      ((horizontal_read d s i y b l a k).mono fun _ h => ⟨h.2,h.1.2⟩)) ?_
    intro x hx
    simp only [v,dite_eq_left hx.2,map_smul,Pi.smul_apply,smul_eq_mul,col_coord]
    rfl
  · refine ⟨(tsupport (d.P.φ i))ᶜ,(isClosed_tsupport _).isOpen_compl,
      fun h => hz (d.P.supp i h),?_⟩
    refine ContMDiffOn.congr (f := fun _ => (0 : ℂ)) contMDiffOn_const ?_
    intro x hx
    have he := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (d.P.φ i) from hx.2)
    simp [v,he]


/-- One bundle chart over each base point suffices, including for an arbitrary
equivariant smoothing remainder. -/
theorem vertical_glue (A : Action d.V d.V') (eqA : Intertwines d.L d.R A)
    (s : d.D.total.sections) (t : d.W.total.sections)
    (h : ∀ x, ∃ i, x ∈ d.P.U i ∧ VerticalFormula d A s t (d.P.sec i x)) :
    ∀ q, VerticalFormula d A s t q := by
  intro q a k
  obtain ⟨i,hi,hq⟩ := h (d.P.π q)
  obtain ⟨v,hv,hAv⟩ := hq a k
  obtain ⟨w,hw⟩ := vertical_input d s q a k
  let g := d.P.gauge i q
  have cov : Translates d.L g w v := by
    intro y
    rw [hv,hw,d.D.covariance,d.P.trivial i q hi]
  refine ⟨w,hw,?_⟩
  intro y
  apply (d.R.map g y).injective
  rw [← eqA g w v cov y,hAv,d.W.covariance,d.P.trivial i q hi]

/-- Reconstruct the outputs once their rows have been computed on local sections.
Weights are chosen on the base so that the same coefficient is used over an
entire fiber. -/
theorem vertical_sum (A : Action d.V d.V')
    (s : d.D.total.sections) (t : Fin d.P.n → d.W.total.sections)
    (h : ∀ i q a k (v : d.V.sections),
      (∀ y, v.val y = d.D.rows a q y (s.val _) k) →
      ∀ y, d.W.rows a q y ((t i).val _) k =
        ((d.P.φ i (d.P.π q) : ℂ)^2) • (A v).val y) :
    ∀ q, VerticalFormula d A s (∑ i, t i) q := by
  intro q a k
  obtain ⟨v,hv⟩ := vertical_input d s q a k
  refine ⟨v,hv,?_⟩
  intro y
  let read : d.W.total.sections →ₗ[ℂ] d.V'.fiber y :=
    (LinearMap.proj k).comp ((d.W.rows a q y).toLinearMap.comp
      ((LinearMap.proj (d.Z.pair q y)).comp d.W.total.sections.subtype))
  change (A v).val y = read (∑ i, t i)
  rw [map_sum]
  have he (i) : read (t i) = ((d.P.φ i (d.P.π q) : ℂ)^2) • (A v).val y :=
    h i q a k v hv y
  simp only [he,← Finset.sum_smul,← Complex.ofReal_pow,← Complex.ofReal_sum,
    d.P.squares,Complex.ofReal_one,one_smul]


section Columns
variable {K : CompactGroup} {X F : Manifold} {P : Principal K X}
    {r : BaseAction K F} {Z : Associated P r M}
    {G : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}
    (C : Coeff Z G L) (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y b : F)

def moveFiber (G : SmoothBundle X ℂ) {x z : X} (h : z = x) :
    G.fiber z ≃ₗ[ℂ] G.fiber x := by
  subst z
  exact LinearEquiv.refl ℂ _

def columns : C.total.fiber (Z.enter i (x,y)) ≃ₗ[ℂ] (Fin V.rank → G.fiber x) :=
  (C.cols b (P.sec i x) y).trans
    (LinearEquiv.piCongrRight fun _ => moveFiber G (P.proj i x hx))

theorem columns_apply (u : C.total.fiber (Z.enter i (x,y))) (l) :
    columns C i x hx y b u l = C.col i x hx y b u l := by
  have aux {z : X} (e : z = x) (v : G.fiber z) : moveFiber G e v = e ▸ v := by
    subst z; rfl
  exact aux (P.proj i x hx) _

theorem columns_change (u : C.total.fiber (Z.enter i (x,y))) (l : Fin V.rank) :
    columns C i x hx y b u l = ∑ j,
      V.coord b y ((V.coord y y).symm (Pi.single j 1)) l • columns C i x hx y y u j := by
  apply (G.coord x x).injective
  funext k
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    columns_apply,col_coord]
  let v := C.rows x (P.sec i x) y u k
  have e : V.coord b y v l = V.coord b y ((V.coord y y).symm (V.coord y y v)) l := by simp
  change V.coord b y v l = _
  rw [e]
  conv_lhs => rw [pi_eq_sum_univ' (V.coord y y v)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
end Columns

def horizontal_fiber (i : Fin d.P.n) (x : d.X) (hx : x ∈ d.P.U i) (y : d.F)
    (a : d.E.fiber x →ₗ[ℂ] d.E'.fiber x) :
    d.D.total.fiber (d.Z.enter i (x,y)) →ₗ[ℂ] d.H.total.fiber (d.Z.enter i (x,y)) :=
  (columns d.H i x hx y y).symm.toLinearMap.comp <|
    LinearMap.pi fun j => a.comp ((LinearMap.proj j).comp (columns d.D i x hx y y).toLinearMap)

theorem horizontal_fiber_apply (i : Fin d.P.n) (x : d.X) (hx : x ∈ d.P.U i) (y b : d.F)
    (a : d.E.fiber x →ₗ[ℂ] d.E'.fiber x) (v : d.D.total.fiber (d.Z.enter i (x,y))) (l) :
    d.H.col i x hx y b (horizontal_fiber d i x hx y a v) l =
      a (d.D.col i x hx y b v l) := by
  rw [← columns_apply,← columns_apply,columns_change d.H,columns_change d.D,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  simp only [horizontal_fiber,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.pi_apply,LinearMap.proj_apply]


theorem extend_injective {X Y : Type} {W : Y → Type} [∀ y, Zero (W y)]
    (f : X → Y) (hf : Function.Injective f) (v : ∀ x, W (f x)) :
    ∃ w : ∀ y, W y, (∀ y ∉ range f, w y = 0) ∧ ∀ x, w (f x) = v x := by
  classical
  let w := fun y => if h : y ∈ range f then (h.choose_spec ▸ v h.choose : W y) else 0
  refine ⟨w,fun y h => dite_eq_right h,?_⟩
  intro x
  have h : f x ∈ range f := ⟨x,rfl⟩
  have aux (z : X) (e : f z = f x) : (e ▸ v z : W (f x)) = v x := by
    have hz := hf e
    subst z
    rfl
  dsimp only [w]
  rw [dite_eq_left h]
  exact aux h.choose h.choose_spec

theorem extend_product (i : Fin d.P.n) {W : d.M → Type} [∀ m, Zero (W m)]
    (v : ∀ x, x ∈ d.P.U i → ∀ y, W (d.Z.enter i (x,y))) :
    ∃ w : ∀ m, W m, (∀ m ∉ d.Z.region i, w m = 0) ∧
      ∀ x (hx : x ∈ d.P.U i) y, w (d.Z.enter i (x,y)) = v x hx y := by
  let f := fun p : (d.P.U i) × d.F => d.Z.enter i (p.1.val,p.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,y⟩ ⟨⟨x',hx'⟩,y'⟩ he
    change d.Z.enter i (x,y) = d.Z.enter i (x',y') at he
    have e := congrArg d.Z.base he
    rw [LiftBundleGeometry.Results.enter_base _ _ _ hx,
      LiftBundleGeometry.Results.enter_base _ _ _ hx'] at e
    subst x'
    have ey : y = y' := d.Z.inj _ he
    subst y'
    rfl
  obtain ⟨w,hout,hin⟩ := extend_injective (W := W) f hf (fun p => v _ p.1.property p.2)
  refine ⟨w,?_,fun x hx y => hin (⟨x,hx⟩,y)⟩
  intro m hm
  apply hout
  rintro ⟨⟨⟨x,hx⟩,y⟩,rfl⟩
  apply hm
  change d.Z.base (d.Z.enter i (x,y)) ∈ d.P.U i
  rwa [LiftBundleGeometry.Results.enter_base _ _ _ hx]

theorem horizontal_symbol :
    ∃ u : Fin d.P.n → Symbol d.D.total d.H.total,
    ∀ i, (∀ m ∉ d.Z.region i, ∀ ξ, u i m ξ = 0) ∧
      ∀ x (hx : x ∈ d.P.U i) y b l ξ v,
        d.H.col i x hx y b (u i _ ξ v) l =
          ((d.P.φ i x : ℂ)^2) • zeroAxis d.α x (HorizontalCov d.Z i x y ξ)
            (d.D.col i x hx y b v l) := by
  let W := fun m : d.M => Cotangent d.M m →
    d.D.total.fiber m →ₗ[ℂ] d.H.total.fiber m
  have h (i : Fin d.P.n) := extend_product d i (W := W) fun x hx y ξ =>
    horizontal_fiber d i x hx y (((d.P.φ i x : ℂ)^2) •
      zeroAxis d.α x (HorizontalCov d.Z i x y ξ))
  choose u hu using h
  refine ⟨u,fun i => ⟨fun m hm ξ => congrFun ((hu i).1 m hm) ξ,?_⟩⟩
  intro x hx y b l ξ v
  rw [(hu i).2 x hx y]
  exact horizontal_fiber_apply d i x hx y b _ v l


theorem eval_sum {G : SmoothBundle M ℂ} {ι : Type} [Fintype ι] (a : ι → ℂ)
    (v : ι → G.sections) (x : M) :
    (∑ j, a j • v j : G.sections).val x = ∑ j, a j • (v j).val x := by
  let L : G.sections →ₗ[ℂ] G.fiber x := (LinearMap.proj x).comp G.sections.subtype
  change L (∑ j, a j • v j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul L _ _

/-- Pointwise horizontal output. Its joint smoothness is a separate obligation. -/
theorem horizontal_output (A : Action d.E d.E') (s : d.D.total.sections) (i : Fin d.P.n) :
    ∃ t : ∀ m, d.H.total.fiber m, (∀ m ∉ d.Z.region i, t m = 0) ∧
    ∀ y b l, ∃ v : d.E.sections,
      (∀ x ∉ d.P.U i, v.val x = 0) ∧ ∀ x (hx : x ∈ d.P.U i),
        v.val x = (d.P.φ i x : ℂ) • d.D.col i x hx y b (s.val _) l ∧
        d.H.col i x hx y b (t _) l = (d.P.φ i x : ℂ) • (A v).val x := by
  choose u hu gu using fun (y : d.F) (j : Fin d.V.rank) => horizontal_input d s i y y j
  obtain ⟨t,ht,gt⟩ := extend_product d i (W := d.H.total.fiber)
    (fun x hx y => (columns d.H i x hx y y).symm
      (fun j => (d.P.φ i x : ℂ) • (A (u y j)).val x))
  refine ⟨t,ht,?_⟩
  intro y b l
  let a := fun j => d.V.coord b y ((d.V.coord y y).symm (Pi.single j 1)) l
  refine ⟨∑ j, a j • u y j,?_,?_⟩
  · intro x hx
    rw [eval_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hu y j x hx,smul_zero]
  intro x hx
  constructor
  · rw [eval_sum,← columns_apply,columns_change,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [gu y j x hx,columns_apply,smul_comm]
  · rw [gt x hx y,← columns_apply,columns_change,map_sum]
    simp only [map_smul,eval_sum,LinearEquiv.apply_symm_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _

section Rows
variable {K : CompactGroup} {X F : Manifold} {P : Principal K X}
    {r : BaseAction K F} {Z : Associated P r M}
    {G : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}

theorem rows_change (C : Coeff Z G L) (q : P.Q) (a : X) (k : Fin G.rank) (y : F)
    (v : C.total.fiber (Z.pair q y)) :
    C.rows a q y v k = ∑ j,
      G.coord a (P.π q) ((G.coord (P.π q) (P.π q)).symm (Pi.single j 1)) k •
        C.rows (P.π q) q y v j := by
  apply (V.coord y y).injective
  funext l
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,C.rectangle]
  let w := C.cols y q y v l
  let e := G.coord (P.π q) (P.π q)
  have hw : w = e.symm (e w) := by simp
  change G.coord a (P.π q) w k = _
  conv_lhs => rw [hw,pi_eq_sum_univ' (e w)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
end Rows


theorem chosen_base :
    ∃ c : d.X → d.P.Q, (∀ x, d.P.π (c x) = x) ∧
      ∀ q, ∃ g, d.P.right (c (d.P.π q)) g = q := by
  choose i hi using LiftBundleGeometry.Results.covers d.P
  have hU (x) := d.P.supp (i x) (hi x)
  exact ⟨fun x => d.P.sec (i x) x, fun x => d.P.proj _ x (hU x),
    fun q => ⟨_,d.P.trivial _ q (hU _)⟩⟩

/-- Pointwise vertical output. Only the input sections are asserted smooth here. -/
theorem vertical_output (A : Action d.V d.V') (eqA : Intertwines d.L d.R A)
    (s : d.D.total.sections) :
    ∃ t : ∀ m, d.W.total.fiber m, ∀ q a k,
      ∃ v : d.V.sections, (∀ y, v.val y = d.D.rows a q y (s.val _) k) ∧
        ∀ y, (A v).val y = d.W.rows a q y (t _) k := by
  obtain ⟨c,hc,gc⟩ := chosen_base d
  let f := fun p : d.X × d.F => d.Z.pair (c p.1) p.2
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change d.Z.pair (c x) y = d.Z.pair (c x') y' at h
    have e := congrArg d.Z.base h
    rw [d.Z.proj,d.Z.proj,hc,hc] at e
    subst x'
    rw [d.Z.inj _ h]
  choose u hu using fun (x : d.X) (j : Fin d.E.rank) =>
    vertical_input d s (c x) (d.P.π (c x)) j
  obtain ⟨t,_,ht⟩ := extend_injective (W := d.W.total.fiber) f hf
    (fun p => (d.W.rows (d.P.π (c p.1)) (c p.1) p.2).symm
      (fun j => (A (u p.1 j)).val p.2))
  have hsec (x a : d.X) (k : Fin d.E.rank) :
      ∃ v : d.V.sections, (∀ y, v.val y = d.D.rows a (c x) y (s.val _) k) ∧
        ∀ y, (A v).val y = d.W.rows a (c x) y (t _) k := by
    let e := d.E.coord (d.P.π (c x)) (d.P.π (c x))
    let b := fun j => d.E.coord a (d.P.π (c x)) (e.symm (Pi.single j 1)) k
    refine ⟨∑ j, b j • u x j,?_,?_⟩
    · intro y
      rw [eval_sum,rows_change d.D]
      simp only [hu]
      rfl
    intro y
    have he : t (d.Z.pair (c x) y) = (d.W.rows (d.P.π (c x)) (c x) y).symm
        (fun j => (A (u x j)).val y) := ht (x,y)
    rw [rows_change d.W,he,map_sum]
    simp only [map_smul,eval_sum,LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨t,?_⟩
  intro q a k
  obtain ⟨g,hg⟩ := gc q
  obtain ⟨v,hv,hAv⟩ := hsec (d.P.π q) a k
  obtain ⟨w,hw⟩ := vertical_input d s q a k
  have cov : Translates d.L g w v := by
    intro y
    rw [hv,hw,d.D.covariance,hg]
  refine ⟨w,hw,?_⟩
  intro y
  apply (d.R.map g y).injective
  rw [← eqA g w v cov y,hAv,d.W.covariance,hg]


section Assembly
variable {n : ℕ} (r : Fin n → Term D T)

theorem value_eq (slices : LiftApproximation.Spec.slices) (t : Term D T)
    {A : Action t.B t.R} (ha : t.piece.Realizes t.piece.uncut A) (s : D.sections) (x : M) :
    value t s x = (t.change.act A s).val x := by
  classical
  let p := t.piece
  let i := p.W.idx p.k
  let m := t.change.e x
  let z := p.C.atlas.chart i (p.C.base m)
  let f := t.change.before s
  change _ = (t.change.after (A f)).val x
  rw [t.change.output]
  by_cases hx : p.C.base m ∈ (p.C.atlas.chart i).source
  · obtain ⟨u,hu,h⟩ := entry_slice slices p ha f (p.axes.passive z)
    have he : p.axes.coord.symm (p.axes.active z,p.axes.passive z) = z := by
      rw [← p.axes.components, p.axes.coord.symm_apply_apply]
    have hz : p.axes.coord.symm (p.axes.active z,p.axes.passive z) ∈ patch p.C.atlas i := by
      rw [he]; exact (p.C.atlas.chart i).map_source hx
    have ht : ∃ u : Tests p.p, ∀ w, u w =
        testValue t s (p.axes.coord.symm (w,p.axes.passive z)) := ⟨u,hu⟩
    have eq : (ht.choose : E p.p → ℂ) = u :=
      funext fun w => (ht.choose_spec w).trans (hu w).symm
    unfold value
    dsimp only
    rw [ite_eq_left hx,dite_eq_left ht]
    apply congrArg (t.change.left x)
    apply (t.R.coord (p.C.center i) m).injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    have hh := h l _ hz
    rw [he] at hh
    have em : p.C.base.symm ((p.C.atlas.chart i).symm z) = m :=
      (congrArg p.C.base.symm ((p.C.atlas.chart i).left_inv hx)).trans
        (p.C.base.symm_apply_apply m)
    have gg := congrArg (fun y => t.R.coord (p.C.center i) y ((A f).val y) l) em
    have H := hh.symm.trans gg
    rw [Op] at H
    rw [Op,eq]
    exact H
  · have hn : p.C.base m ∉ p.W.block p.k := fun h => hx (p.W.block_subset p.k h)
    have h0 := (ha f).1 m hn
    unfold value
    dsimp only
    rw [ite_eq_right hx,h0,map_zero]

theorem assemble (slices : LiftApproximation.Spec.slices)
    (partialActions : LiftApproximation.Spec.partialActions)
    (F : D.sections → ∀ x, T.fiber x) (σ : Symbol D T) (rapid : Prop)
    (hr : rapid → ∀ i, JointExpansions.AN19.Smoothing univ (r i).piece.a)
    (hv : ∀ s x, F s x = ∑ i, value (r i) s x)
    (hs : σ = ∑ i, (r i).change.sym (r i).limit)
    (he : FrameExpression σ (fun ε => ∑ i, (r i).change.sym ((r i).cut ε))) :
    ∃ P : Action D T, (∀ s, (P s).val = F s) ∧ LiftLocalization.LocalExpansion P σ rapid := by
  choose A Q hA hQ using fun i => single_realizations partialActions (r i).closed (r i).piece
  let P := ∑ i, (r i).change.act (A i)
  refine ⟨P,?_,n,r,hr,?_,hs,he⟩
  · intro s
    funext x
    let L : Action D T →ₗ[ℂ] T.fiber x :=
      ((LinearMap.proj x).comp T.sections.subtype).comp (LinearMap.applyₗ s)
    change L (∑ i, (r i).change.act (A i)) = _
    rw [map_sum,hv]
    exact Finset.sum_congr rfl fun i _ => (value_eq slices (r i) (hA i) s x).symm
  intro B hB
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (r i).change.act (entry_unique _ (hA i) (hB i))

end Assembly
end IndexGeometry.GEO12.LiftLocalization.Results



namespace IndexGeometry.GEO12.LiftLocalization.Results
open Psi LiftApproximation LiftBundleGeometry Bundle
variable {M N : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ}

section Frequency
variable (F : Transport D T B R)

theorem inverse_tangent (x : M) (v : Tangent N (F.e x)) :
    tangentMap N.model M.model F.e.symm (⟨F.e x,v⟩ : TangentBundle N.model N) =
      (⟨x,(mfderiv M.model N.model F.e x).inverse v⟩ : TangentBundle M.model M) := by
  let e : M ≃ₘ^∞⟮M.model,N.model⟯ N := ⟨F.e.toEquiv,F.smooth,F.inverse⟩
  let L := e.mfderivToContinuousLinearEquiv (by simp) x
  have hv : mfderiv M.model N.model F.e x ((mfderiv M.model N.model F.e x).inverse v) = v := by
    change L ((L : Tangent M x →L[ℝ] Tangent N (F.e x)).inverse v) = v
    rw [ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  let p : TangentBundle M.model M := ⟨x,(mfderiv M.model N.model F.e x).inverse v⟩
  have he : tangentMap M.model N.model F.e p = ⟨F.e x,v⟩ :=
    congrArg (fun u => (⟨F.e x,u⟩ : TangentBundle N.model N)) hv
  rw [← he]
  change (tangentMap N.model M.model F.e.symm ∘ tangentMap M.model N.model F.e) p = p
  rw [← tangentMap_comp (F.inverse.mdifferentiable (by simp))
    (F.smooth.mdifferentiable (by simp)),F.e.symm_comp_self,tangentMap_id]
  rfl

def basisSection (a : M) (j : Fin M.dim) (x : M) : TangentBundle M.model M :=
  ⟨x,chartBasis a x j⟩

set_option backward.isDefEq.respectTransparency false in
theorem basisSection_cont (a : M) (j : Fin M.dim) :
    ContinuousOn (basisSection a j) (chartDomain a) := by
  let t := trivializationAt (Model M) (TangentSpace M.model) a
  have ht (x : M) (hx : x ∈ chartDomain a) : x ∈ t.baseSet := by
    unfold t
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [chartDomain,extChartAt_source] using hx
  let u := Pi.basisFun ℝ (Fin M.dim) j
  refine (t.continuousOn_symm.comp
    (continuous_id.prodMk (continuous_const (y := u))).continuousOn ?_).congr ?_
  · intro x hx
    exact t.mem_target.mpr (ht x hx)
  intro x hx
  have hh := ht x hx
  unfold t at hh
  unfold basisSection chartBasis
  simp only [dite_eq_left hh,Module.Basis.map_apply]
  rfl

def tangentCoords (a : M) (p : TangentBundle M.model M) : Model M :=
  (trivializationAt (Model M) (TangentSpace M.model) a p).2

set_option backward.isDefEq.respectTransparency false in
theorem dualCoord_apply (a x : M) (hx : x ∈ chartDomain a) (v : Tangent M x)
    (z : Fin M.dim → ℝ) :
    dualCoord a x z v = ∑ j, tangentCoords a ⟨x,v⟩ j * z j := by
  let t := trivializationAt (Model M) (TangentSpace M.model) a
  have ht : x ∈ t.baseSet := by
    unfold t
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [chartDomain,extChartAt_source] using hx
  let L := t.continuousLinearEquivAt ℝ x ht
  have hv : (∑ j, L v j • chartBasis a x j) = v := by
    apply L.injective
    rw [map_sum]
    have he (j) : L (chartBasis a x j) = Pi.single j 1 := by
      have hh := ht
      unfold t at hh
      unfold chartBasis
      simp only [dite_eq_left hh,Module.Basis.map_apply]
      change L (L.symm (Pi.basisFun ℝ (Fin M.dim) j)) = _
      rw [L.apply_symm_apply,Pi.basisFun_apply]
    simp only [map_smul,he]
    exact (pi_eq_sum_univ' (L v)).symm
  conv_lhs => rw [← hv]
  simp only [map_sum,map_smul,dualCoord,Module.Basis.constr_basis,smul_eq_mul]
  rfl


def frequency (a : M) (b : N) (p : Samples D) : E N.dim :=
  WithLp.toLp 2 fun j => dualCoord a p.1 p.2.1
    ((mfderiv M.model N.model F.e p.1).inverse (chartBasis b (F.e p.1) j))

theorem frequency_cont (a : M) (b : N) {X : Type} [TopologicalSpace X]
    {S : Set X} {p : X → Samples D} (hp : ContinuousOn p S)
    (ha : ∀ x ∈ S, (p x).1 ∈ chartDomain a)
    (hb : ∀ x ∈ S, F.e (p x).1 ∈ chartDomain b) :
    ContinuousOn (fun x => frequency F a b (p x)) S := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin N.dim => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  let t := trivializationAt (Model M) (TangentSpace M.model) a
  let v := fun x => (mfderiv M.model N.model F.e (p x).1).inverse
    (chartBasis b (F.e (p x).1) j)
  have hc : ContinuousOn (fun x => (⟨(p x).1,v x⟩ : TangentBundle M.model M)) S := by
    refine ((F.inverse.continuous_tangentMap (by simp)).comp_continuousOn
      ((basisSection_cont b j).comp (F.e.continuous.comp_continuousOn hp.fst) hb)).congr ?_
    intro x _
    exact (inverse_tangent F _ _).symm
  have ht : ContinuousOn (fun x => tangentCoords a ⟨(p x).1,v x⟩) S := by
    refine (t.continuousOn.comp hc ?_).snd
    intro x hx
    apply t.mem_source.mpr
    unfold t
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [chartDomain,extChartAt_source] using ha x hx
  refine ContinuousOn.congr (f := fun x => ∑ k, tangentCoords a ⟨(p x).1,v x⟩ k *
    (p x).2.1 k) ?_ (fun x hx => dualCoord_apply a _ (ha x hx) _ _)
  exact continuousOn_finsetSum _ fun k _ => ((continuous_apply k).comp_continuousOn ht).mul
    ((continuous_apply k).comp_continuousOn hp.snd.fst)
end Frequency


section Frame
variable (F : Transport D T B R) (r : Piece B R) (a : M)

abbrev center (r : Piece B R) := r.C.center (r.W.idx r.k)
def chartPoint (p : Samples D) :=
  r.C.atlas.chart (r.W.idx r.k) (r.C.base (F.e p.1))

def inFrame (p : Samples D) : ℂ :=
  B.coord (center r) (F.e p.1) (F.right p.1 ((D.coord a p.1).symm p.2.2)) r.b

def outFrame (p : Samples D) : Fin T.rank → ℂ :=
  T.coord a p.1 (F.left p.1 ((R.coord (center r) (F.e p.1)).symm (Pi.single r.r 1)))

def coefficient (p : Samples D) : ℂ →L[ℂ] (Fin T.rank → ℂ) :=
  ContinuousLinearMap.toSpanSingletonLIE ℂ _ ((r.W.outCut r.k (chartPoint F r p) *
    r.η (chartPoint F r p) * inFrame F r a p) • outFrame F r a p)

theorem read_entry {b : Sym N.dim} {σ : Symbol B R} (h : EntrySymbol r b σ)
    (p : Samples D) (hp : r.C.base (F.e p.1) ∈ (r.C.atlas.chart (r.W.idx r.k)).source) :
    sample a (F.sym σ) p = coefficient F r a p
      (b (chartPoint F r p,frequency F a (center r) p)) := by
  let u := F.right p.1 ((D.coord a p.1).symm p.2.2)
  let ξ := (dualCoord a p.1 p.2.1).comp (mfderiv M.model N.model F.e p.1).inverse.toLinearMap
  let z := chartPoint F r p
  let w := frequency F a (center r) p
  let c := r.W.outCut r.k z * r.η z * inFrame F r a p
  have he : σ (F.e p.1) ξ u = (b (z,w) * c) •
      (R.coord (center r) (F.e p.1)).symm (Pi.single r.r 1) := by
    apply (R.coord (center r) (F.e p.1)).injective
    rw [map_smul,LinearEquiv.apply_symm_apply]
    funext l
    refine (h.2 _ hp ξ u l).trans ?_
    change (if l = r.r then r.W.outCut r.k z * b (z,w) * r.η z *
      inFrame F r a p else 0) = (b (z,w) * c) * ((Pi.single r.r 1 : Fin R.rank → ℂ) l)
    by_cases hl : l = r.r
    · subst l
      simp only [ite_true,Pi.single_eq_same,mul_one,c]
      ring
    simp [hl]
  change T.coord a p.1 (F.left p.1 (σ (F.e p.1) ξ u)) =
    b (z,w) • c • outFrame F r a p
  rw [he,map_smul,map_smul,mul_smul]
  rfl

variable {X : Type} [TopologicalSpace X] {p : X → Samples D} {S : Set X}

theorem inFrame_cont (hp : ContinuousOn p S)
    (ha : ∀ x ∈ S, (p x).1 ∈ D.patch a)
    (hb : ∀ x ∈ S, F.e (p x).1 ∈ B.patch (center r)) :
    ContinuousOn (fun x => inFrame F r a (p x)) S := by
  let G := fun x v => B.coord (center r) (F.e (p x).1)
    (F.right (p x).1 ((D.coord a (p x).1).symm v)) r.b
  refine ContinuousOn.congr (f := fun x => ∑ j, (p x).2.2 j * G x (Pi.single j 1)) ?_ ?_
  · exact continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn hp.snd.snd).mul
        ((F.rightSmooth a (center r) (Pi.single j 1) r.b).continuousOn.comp hp.fst
          (fun x hx => ⟨ha x hx,hb x hx⟩))
  intro x _
  change G x (p x).2.2 = _
  conv_lhs => arg 2; rw [pi_eq_sum_univ' (p x).2.2]
  simp only [G,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]


def region (x : M) := r.C.base (F.e x) ∈ (r.C.atlas.chart (r.W.idx r.k)).source

theorem point_cont (hp : ContinuousOn p S) (hs : ∀ x ∈ S, region F r (p x).1) :
    ContinuousOn (fun x => chartPoint F r (p x)) S :=
  (r.C.atlas.chart _).continuousOn.comp
    (r.C.base.continuous.comp_continuousOn (F.e.continuous.comp_continuousOn hp.fst)) hs

theorem coefficient_cont (hp : ContinuousOn p S)
    (ha : ∀ x ∈ S, (p x).1 ∈ operatorPatch D T a)
    (hs : ∀ x ∈ S, region F r (p x).1) :
    ContinuousOn (fun x => coefficient F r a (p x)) S := by
  have hdom (x) (hx : x ∈ S) : F.e (p x).1 ∈ operatorPatch B R (center r) :=
    r.C.domain _ _ (hs x hx)
  have h₁ := inFrame_cont F r a hp (fun x hx => (ha x hx).1.2)
    (fun x hx => (hdom x hx).1.2)
  have h₂ : ContinuousOn (fun x => outFrame F r a (p x)) S :=
    continuousOn_pi.mpr fun j => (F.leftSmooth a (center r) (Pi.single r.r 1) j).continuousOn.comp
      hp.fst (fun x hx => ⟨(ha x hx).2,(hdom x hx).2⟩)
  have hz := point_cont F r hp hs
  exact (ContinuousLinearMap.toSpanSingletonLIE ℂ (Fin T.rank → ℂ)).continuous.comp_continuousOn
    ((((r.W.outCut r.k).contDiff.continuous.comp_continuousOn hz).mul
      (r.η.contDiff.continuous.comp_continuousOn hz)).mul h₁ |>.smul h₂)

def block (p : X → Samples D) : Set X :=
  (fun x => r.C.base (F.e (p x).1)) ⁻¹' r.W.block r.k

omit [TopologicalSpace X] in
theorem inside (x : X) (hx : x ∈ block F r p) : region F r (p x).1 :=
  r.W.block_subset r.k hx

theorem boundary (hp : Continuous p) (x : X) (hx : region F r (p x).1)
    (hn : x ∉ interior (block F r p)) : r.W.outCut r.k (chartPoint F r (p x)) = 0 := by
  by_contra he
  apply hn
  let f := fun y => r.C.base (F.e (p y).1)
  let i := r.W.idx r.k
  have hf : Continuous f := r.C.base.continuous.comp (F.e.continuous.comp hp.fst)
  have hu : ∀ᶠ y in 𝓝 x, f y ∈ (r.C.atlas.chart i).source :=
    hf.continuousAt ((r.C.atlas.chart i).open_source.mem_nhds hx)
  have hc : ContinuousAt (fun y => r.W.outCut r.k (r.C.atlas.chart i (f y))) x :=
    (r.W.outCut r.k).contDiff.continuous.continuousAt.comp
      (((r.C.atlas.chart i).continuousAt (show f x ∈ _ from hx)).comp (f := f) (hf.continuousAt (x := x)))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hu,hc.eventually_ne he] with y hy hne
  apply r.W.out_mem
  rw [BundleCalculus.liftCut,indicator_of_mem hy]
  exact hne

theorem read_all {b : Sym N.dim} {σ : Symbol B R} (h : EntrySymbol r b σ)
    (hp : Continuous p) (x : X) :
    sample a (F.sym σ) (p x) = (block F r p).indicator
      (fun y => coefficient F r a (p y) (b (chartPoint F r (p y),
        frequency F a (center r) (p y)))) x := by
  by_cases hx : x ∈ block F r p
  · rw [indicator_of_mem hx]
    exact read_entry F r a h _ (inside F r x hx)
  rw [indicator_of_notMem hx]
  by_cases hu : region F r (p x).1
  · rw [read_entry F r a h _ hu]
    simp [coefficient,boundary F r hp x hu (fun hi => hx (interior_subset hi))]
  have hz := h.1 _ hu
  simp [sample,Transport.sym,hz]


theorem entry_expression {b : Sym r.p} (hb : PrincipalHomogeneous univ 1 r.a b)
    {σ : Symbol B R} {τ : ℝ → Symbol B R}
    (hσ : EntrySymbol r (liftSymbol r.axes.toAxes (normalized b)) σ)
    (hτ : ∀ ε ∈ Ioo (0:ℝ) 1, EntrySymbol r (liftTerm r.axes.toAxes ε (normalized b)) (τ ε)) :
    FrameExpression (F.sym σ) (fun ε => F.sym (τ ε)) := by
  intro a K hK hsub
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p : K → Samples D := Subtype.val
  have hp : Continuous p := continuous_subtype_val
  let S := block F r p
  have hS : IsCompact S :=
    ((r.W.compact r.k).isClosed.preimage
      (r.C.base.continuous.comp (F.e.continuous.comp hp.fst))).isCompact
  have ha (x : K) (_ : x ∈ S) : (p x).1 ∈ operatorPatch D T a := (hsub x.property).1
  have hr (x : K) (hx : x ∈ S) := inside F r x hx
  let L : Evaluation K (Fin T.rank → ℂ) := {
    n := N.dim
    p := r.p
    q := r.q
    A := r.axes.toAxes
    a := r.a
    b := b
    principal := hb
    support := S
    compact := hS
    base := fun x => chartPoint F r (p x)
    freq := fun x => frequency F a (center r) (p x)
    frame := fun x => coefficient F r a (p x)
    base_cont := point_cont F r hp.continuousOn hr
    freq_cont := frequency_cont F a (center r) hp.continuousOn
      (fun x hx => (ha x hx).1.1) (fun x hx => (r.C.domain _ _ (hr x hx)).1.1)
    frame_cont := coefficient_cont F r a hp.continuousOn ha hr
    vanishes := by
      intro x hx hn
      simp [coefficient,boundary F r hp x (hr x hx) hn] }
  refine ⟨1,fun _ => L,?_,?_⟩
  · intro x
    rw [Fin.sum_univ_one]
    exact read_all F r a hσ hp x
  intro ε hε x
  rw [Fin.sum_univ_one]
  exact read_all F r a (hτ ε hε) hp x
end Frame

theorem term_expression (t : Term D T) :
    FrameExpression (t.change.sym t.limit) (fun ε => t.change.sym (t.cut ε)) := by
  rcases t.leading with ⟨_,h,g⟩ | ⟨_,b,hb,h,g⟩
  · intro a K _ _
    refine ⟨0,Fin.elim0,?_,?_⟩ <;> simp [h,g,sample,Transport.sym]
  exact entry_expression t.change t.piece hb h g

theorem sample_sum {ι : Type} [Fintype ι] (a : M) (σ : ι → Symbol D T) (p : Samples D) :
    sample a (∑ i, σ i) p = ∑ i, sample a (σ i) p := by
  simp only [sample,Finset.sum_apply,LinearMap.sum_apply,map_sum]

theorem frame_sum {ι : Type} [Fintype ι] (σ : ι → Symbol D T) (τ : ι → ℝ → Symbol D T)
    (h : ∀ i, FrameExpression (σ i) (τ i)) :
    FrameExpression (∑ i, σ i) (fun ε => ∑ i, τ i ε) := by
  intro a K hK hs
  choose n L h₁ h₂ using fun i => h i a K hK hs
  let I := Σ i, Fin (n i)
  let e := (Fintype.equivFin I).symm
  let J := fun i : I => L i.1 i.2
  refine ⟨Fintype.card I,fun i => J (e i),?_,?_⟩
  · intro x
    rw [sample_sum,Equiv.sum_comp e (fun i => (J i).limit x),Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => h₁ i x
  intro ε hε x
  rw [sample_sum,Equiv.sum_comp e (fun i => (J i).approx ε x),Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h₂ i ε hε x


theorem assemble_values (slices : LiftApproximation.Spec.slices)
    (partialActions : LiftApproximation.Spec.partialActions)
    {ι : Type} [Fintype ι] (r : ι → Term D T)
    (F : D.sections → ∀ x, T.fiber x) (σ : Symbol D T) (rapid : Prop)
    (hr : rapid → ∀ i, JointExpansions.AN19.Smoothing univ (r i).piece.a)
    (hv : ∀ s x, F s x = ∑ i, value (r i) s x)
    (hs : σ = ∑ i, (r i).change.sym (r i).limit) :
    ∃ P : Action D T, (∀ s, (P s).val = F s) ∧ LiftLocalization.LocalExpansion P σ rapid := by
  let e := (Fintype.equivFin ι).symm
  apply assemble (fun i => r (e i)) slices partialActions F σ rapid (fun h i => hr h _)
  · intro s x
    exact (hv s x).trans (e.sum_comp (fun i => value (r i) s x)).symm
  · exact hs.trans (e.sum_comp (fun i => (r i).change.sym (r i).limit)).symm
  rw [hs,← e.sum_comp (fun i => (r i).change.sym (r i).limit)]
  exact frame_sum _ (fun i ε => (r (e i)).change.sym ((r (e i)).cut ε))
    (fun i => term_expression _)

theorem expansion_sum {ι : Type} [Fintype ι] {P : ι → Action D T}
    {σ : ι → Symbol D T} {rapid : Prop}
    (h : ∀ i, LiftLocalization.LocalExpansion (P i) (σ i) rapid) :
    LiftLocalization.LocalExpansion (∑ i, P i) (∑ i, σ i) rapid := by
  choose n r hr hp hs he using h
  let I := Σ i, Fin (n i)
  let e := (Fintype.equivFin I).symm
  let R := fun i : I => r i.1 i.2
  have H : (∑ i, σ i) = ∑ j, (R (e j)).change.sym (R (e j)).limit := by
    rw [e.sum_comp (fun i => (R i).change.sym (R i).limit),Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => hs i
  refine ⟨_,fun j => R (e j),fun h j => hr _ h _,?_,H,?_⟩
  · intro A hA
    let U := fun j => (R (e j)).change.act (A j)
    have h (i : I) : ∃ B : Action (R i).B (R i).R,
        (R i).piece.Realizes (R i).piece.uncut B ∧ U (e.symm i) = (R i).change.act B := by
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      exact ⟨A j,hA j,rfl⟩
    choose B hB eq using h
    change (∑ i, P i) = ∑ j, U j
    rw [← e.symm.sum_comp U,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    refine (hp i (fun j => B ⟨i,j⟩) (fun j => hB ⟨i,j⟩)).trans ?_
    exact Finset.sum_congr rfl fun j _ => (eq ⟨i,j⟩).symm
  rw [H]
  exact frame_sum _ (fun j ε => (R (e j)).change.sym ((R (e j)).cut ε))
    (fun j => term_expression _)


namespace Active
open TopologicalSpace MeasureTheory BundleProductKernel
variable {n : ℕ} {U V : Opens (E n)}

def widen (h : V ≤ U) (u : TestSpace V) : TestSpace U :=
  ⟨u,u.contDiff,u.hasCompactSupport,u.tsupport_subset.trans h⟩

theorem pair_add {f g : E n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (v : Tests n) :
    testPairing f v + testPairing g v = testPairing (fun x => f x + g x) v := by
  unfold testPairing euclideanVolume
  simp only [add_mul]
  exact (integral_add ((hf.mul v.contDiff.continuous).integrable_of_hasCompactSupport
    (v.hasCompactSupport.mul_left)) ((hg.mul v.contDiff.continuous).integrable_of_hasCompactSupport
    (v.hasCompactSupport.mul_left))).symm

variable (C : Presentation D T) {K : BundleKernel C.src C.dst} {P : Action D T}
    {i j : C.atlas.Index} (a : Fin T.rank) (b : Fin D.rank)

def Column (j : C.atlas.Index) (b : Fin D.rank) (u : TestSpace (patch C.atlas j))
    (s : D.sections) :=
  sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
    ∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ l,
      single b u l (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) l

theorem column_exists (j : C.atlas.Index) (u : TestSpace (patch C.atlas j)) :
    ∃ s, Column C j b u s := LocalCalculus.realizeTest C j b u

theorem component_pair (h : Psi.Acts C K P)
    {u : TestSpace (patch C.atlas j)} {s : D.sections} (hs : Column C j b u s)
    (v : TestSpace (patch C.atlas i)) :
    K.val i j a b (productTest v u) = testPairing (chartComponent C T i (P s) a) v := by
  rw [← action_single, h i j s hs.1 _ hs.2, Fintype.sum_eq_single a]
  · simp only [single,ite_true]
    rfl
  intro l hl
  simp [single,hl,testPairing]

theorem component_eq (hM : Closed M) (h : Psi.Acts C K P)
    {u : TestSpace (patch C.atlas j)} {s : D.sections} (hs : Column C j b u s)
    (χ : TestSpace (patch C.atlas i)) (f : E M.dim → ℂ) (hf : ContDiff ℝ ∞ f)
    (he : ∀ v : Tests M.dim, K.val i j a b (productTest (localTest χ v) u) =
      testPairing f v) :
    ∀ x ∈ patch C.atlas i, χ x * chartComponent C T i (P s) a x = f x := by
  have hg : ContDiffOn ℝ ∞ (chartComponent C T i (P s) a) (patch C.atlas i : Set _) := by
    intro x hx
    exact ((SymbolRules.coordSmooth (P s) (C.domain i _ (LocalCalculus.back_mem C i hx)).2 a).comp x
      (LocalCalculus.smoothBack C hM i hx)).contDiffAt.contDiffWithinAt
  apply BundleProductKernel.Local.test_unique (U := patch C.atlas i)
    (χ.contDiff.contDiffOn.mul hg) hf.contDiffOn
  intro v
  refine Eq.trans ?_ (he (whole v))
  rw [component_pair C a b h hs]
  unfold testPairing
  apply integral_congr_ae
  filter_upwards with x
  change χ x * chartComponent C T i (P s) a x * v x =
    chartComponent C T i (P s) a x * (v x * χ x)
  ring

theorem separated (sep : LiftApproximation.Spec.separateEntries) (hM : Closed M)
    (h : Psi.Acts C K P) (hk : BundleSmoothOffDiagonal K)
    (χ : TestSpace (patch C.atlas i)) (η : TestSpace (patch C.atlas j))
    (disj : ∀ x ∈ tsupport χ, ∀ y ∈ tsupport η,
      (C.atlas.chart i).symm x ≠ (C.atlas.chart j).symm y) :
    ∃ d : Sym M.dim, JointExpansions.AN19.Smoothing univ d ∧
      ∀ (u : Tests M.dim) (s : D.sections), Column C j b (localTest η u) s →
        ∀ x ∈ patch C.atlas i, χ x * chartComponent C T i (P s) a x = Op d u x := by
  obtain ⟨d,hd,he⟩ := sep hk a b χ η disj
  exact ⟨d,hd,fun u _ hs => component_eq C a b hM h hs χ _
    (ProperAction.smooth_op (hd 1) u) (he u)⟩

theorem smooth_diagonal (rect : LiftApproximation.Spec.smoothRectangle) (hM : Closed M)
    (h : Psi.Acts C K P) (hk : SmoothKernel K)
    (χ η : TestSpace (patch C.atlas i)) :
    ∃ d : Sym M.dim, JointExpansions.AN19.Smoothing univ d ∧
      ∀ (u : Tests M.dim) (s : D.sections), Column C i b (localTest η u) s →
        ∀ x ∈ patch C.atlas i, χ x * chartComponent C T i (P s) a x = Op d u x := by
  obtain ⟨d,hd,_,he⟩ := rect (hk.2 i a b) χ η
  refine ⟨d,hd,fun u _ hs => component_eq C a b hM h hs χ _
    (ProperAction.smooth_op (hd 1) u) ?_⟩
  intro v
  exact he u v


/-- Near each diagonal point an entry is one classical quantization and
one rapid quantization. The leading coefficient is read in the given field. -/
theorem classical_diagonal (diag : LiftApproximation.Spec.diagonalEntry) (hM : Closed M)
    (h : Psi.Acts C K P) (hk : ClassicalKernel 1 K)
    {L : BundleCalculus.Field C.atlas T.rank D.rank} (hl : Leading 1 K L)
    (x : E M.dim) (hx : x ∈ patch C.atlas i) :
    ∃ V : Opens (E M.dim), x ∈ V ∧ ∃ hV : V ≤ patch C.atlas i,
      ∀ χ η : TestSpace V, ∃ d e r : Sym M.dim,
        PrincipalHomogeneous univ 1 d e ∧ JointExpansions.AN19.Smoothing univ r ∧
        (∀ y ∈ patch C.atlas i, ∀ ξ, ξ ≠ 0 → e (y,ξ) = χ y * L i (y,ξ) a b) ∧
        ∀ (u : Tests M.dim) (s : D.sections), Column C i b (widen hV (localTest η u)) s →
          ∀ y ∈ patch C.atlas i, χ y * chartComponent C T i (P s) a y =
            Op d (whole (localTest η u)) y + Op r u y := by
  obtain ⟨V,hxV,d,⟨J,⟨hV,hJ⟩,hd⟩,ψ,c,hc⟩ := (hk.2 i a b).2 x hx
  have hp : PrincipalHomogeneous V 1 d (c 0) := ⟨ψ,c,hc,fun _ _ _ _ => rfl⟩
  refine ⟨V,hxV,hV,?_⟩
  intro χ η
  obtain ⟨r,hr,hp',he⟩ := diag hd hp χ η
  refine ⟨_,_,r,hp',hr,?_,?_⟩
  · intro y hy ξ hξ
    by_cases hyV : y ∈ V
    · have hval := (hl.2 i y hy ξ hξ a b (c 0 (y,ξ))).mp
        ⟨V,d,c 0,hyV,⟨J,⟨hV,hJ⟩,hd⟩,hp,rfl⟩
      exact congrArg (fun z => χ y * z) hval
    have hz := image_eq_zero_of_notMem_tsupport (fun h => hyV (χ.tsupport_subset h))
    simp [hz]
  intro u s hs
  obtain ⟨_,_,hc',_⟩ := hp'
  have hf := ProperAction.smooth_op hc'.1 (whole (localTest η u))
  have hg := ProperAction.smooth_op (hr 1) u
  refine component_eq C a b hM h hs (widen hV χ) _ (hf.add hg) ?_
  intro v
  refine Eq.trans ?_ ((he u v).trans (pair_add hf.continuous hg.continuous v))
  exact hJ (kernelTensor (localTest χ v) (localTest η u))

end Active


namespace Active
open BundleProductKernel ClosedDuality Fredholm BundleCalculus
variable (hM : Closed M) (C : Presentation D T) {K : BundleKernel C.src C.dst} {P : Action D T}
    {i j : C.atlas.Index} (a : Fin T.rank) (b : Fin D.rank)

def input (j : C.atlas.Index) (η : TestSpace (patch C.atlas j))
    (b : Fin D.rank) (s : D.sections) : TestSpace (patch C.atlas j) :=
  localPiece η (chartComponent C D j s b) (by
    intro x hx
    exact ((SymbolRules.coordSmooth s (C.domain j _ (LocalCalculus.back_mem C j hx)).1.2 b).comp x
      (LocalCalculus.smoothBack C hM j hx)).contDiffAt.contDiffWithinAt)

def eval (j : C.atlas.Index) (η : TestSpace (patch C.atlas j))
    (b : Fin D.rank) (d : Sym M.dim) (s : D.sections) :=
  Op d (whole (input hM C j η b s))

theorem input_aux (η : TestSpace (patch C.atlas j)) (s : D.sections) :
    input hM C j η b s = localTest η (whole (input hM C j (larger η) b s)) := by
  apply TestFunction.ext
  intro z
  change η z * chartComponent C D j s b z = larger η z * chartComponent C D j s b z * η z
  by_cases hz : z ∈ tsupport η
  · rw [larger_eq η z hz,one_mul,mul_comm]
  simp [image_eq_zero_of_notMem_tsupport hz]

theorem sum_columns {ι : Type} [Fintype ι] (j : ι → C.atlas.Index)
    (η : ∀ l, TestSpace (patch C.atlas (j l)))
    (one : ∀ x, ∑ l, liftCut C.atlas (j l) (η l) x = 1) (s : D.sections) :
    ∃ z : ι → Fin D.rank → D.sections, (∑ l, ∑ b, z l b) = s ∧
      ∀ l b, Column C (j l) b (input hM C (j l) (η l) b s) (z l b) := by
  choose z hz using fun l b => column_exists C b (j l) (input hM C (j l) (η l) b s)
  refine ⟨z,Quantize.sumInputs C j η one s z (fun l b => (hz l b).1) ?_,hz⟩
  intro l b x hx
  funext c
  rw [← (hz l b).2 x hx c]
  by_cases hc : c = b
  · subst c
    simp only [single,ite_true,Pi.single_eq_same]
    let t := C.atlas.chart (j l) (C.base x)
    change η l t * D.coord (C.center (j l)) (LocalCalculus.backPoint C (j l) t)
      (s.val _) b = _
    unfold t
    rw [LocalCalculus.back_chart C (j l) hx]
  simp [single,hc]

/-- Split the input into the column in the near chart and finitely many
separated columns. Each separated coefficient has one fixed rapid symbol. -/
theorem split_input (sep : LiftApproximation.Spec.separateEntries)
    (h : Psi.Acts C K P) (hk : BundleSmoothOffDiagonal K)
    (χ β : TestSpace (patch C.atlas i))
    (hb : ∀ x ∈ tsupport χ, ∀ᶠ z in 𝓝 x, β z = 1) :
    ∃ (n : ℕ) (j : Fin n → C.atlas.Index) (η : ∀ l, TestSpace (patch C.atlas (j l)))
      (d : Fin n → Fin D.rank → Sym M.dim),
      (∀ l b, JointExpansions.AN19.Smoothing univ (d l b)) ∧
      ∀ s : D.sections, ∃ z : Fin D.rank → D.sections,
        (∀ b, Column C i b (input hM C i β b s) (z b)) ∧
        ∀ y ∈ patch C.atlas i, χ y * chartComponent C T i (P s) a y =
          (∑ b, χ y * chartComponent C T i (P (z b)) a y) +
          ∑ l, ∑ b, eval hM C (j l) (η l) b (d l b) s y := by
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨L⟩ := ClosedDuality.localization C.atlas
  let j : Option (Fin L.count) → C.atlas.Index := fun l => l.elim i L.idx
  let η : ∀ l, TestSpace (patch C.atlas (j l))
    | none => β
    | some l => subtractCut (L.cut l) β
  have one (x) : ∑ l, liftCut C.atlas (j l) (η l) x = 1 := by
    rw [Fintype.sum_option]
    change liftCut C.atlas i β x +
      ∑ l, liftCut C.atlas (L.idx l) (subtractCut (L.cut l) β) x = 1
    simp_rw [lift_subtract,← Finset.sum_mul]
    rw [show ∑ l, liftCut C.atlas (L.idx l) (L.cut l) x = 1 from L.unity x]
    ring
  choose d hd he using fun l b => separated C a b sep hM h hk χ
    (η (some l)) (separated_subtract (L.cut l) χ β hb)
  refine ⟨L.count,L.idx,fun l => larger (η (some l)),d,hd,?_⟩
  intro s
  obtain ⟨z,hz,hcol⟩ := sum_columns hM C j η one s
  refine ⟨z none,hcol none,?_⟩
  intro y hy
  let Y : D.sections →ₗ[ℂ] ℂ :=
    (χ y) • ((LinearMap.proj a).comp ((T.coord (C.center i)
      (LocalCalculus.backPoint C i y)).toLinearMap.comp
        ((LinearMap.proj _).comp (T.sections.subtype.comp P))))
  change Y s = (∑ b, Y (z none b)) + _
  conv_lhs => rw [← hz]
  simp only [map_add,map_sum,Fintype.sum_option]
  apply congrArg (fun w => (∑ b, Y (z none b)) + w)
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro b _
  have hc := hcol (some l) b
  rw [input_aux] at hc
  exact he l b _ _ hc y hy


def RapidRow (P : Action D T) (i : C.atlas.Index) (a : Fin T.rank)
    (χ : E M.dim → ℂ) : Prop :=
  ∃ (n : ℕ) (j : Fin n → C.atlas.Index) (η : ∀ l, TestSpace (patch C.atlas (j l)))
      (d : Fin n → Fin D.rank → Sym M.dim),
      (∀ l b, JointExpansions.AN19.Smoothing univ (d l b)) ∧
      ∀ (s : D.sections) y, y ∈ patch C.atlas i →
        χ y * chartComponent C T i (P s) a y =
          ∑ l, ∑ b, eval hM C (j l) (η l) b (d l b) s y

theorem smooth_row (sep : LiftApproximation.Spec.separateEntries)
    (rect : LiftApproximation.Spec.smoothRectangle)
    (h : Psi.Acts C K P) (hk : SmoothKernel K) (χ : TestSpace (patch C.atlas i)) :
    RapidRow hM C P i a χ := by
  obtain ⟨β,hβ⟩ := ProperAction.compact_cutoff (U := patch C.atlas i)
    χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨n,j,η,d,hd,hs⟩ := split_input hM C a sep h hk.1 χ β hβ
  choose r hr he using fun b => smooth_diagonal C a b rect hM h hk χ β
  let I := Option (Fin n)
  let e := (Fintype.equivFin I).symm
  let J : I → C.atlas.Index := fun l => l.elim i j
  let H : ∀ l, TestSpace (patch C.atlas (J l))
    | none => larger β
    | some l => η l
  let G : I → Fin D.rank → Sym M.dim := fun l => l.elim r d
  refine ⟨_,J ∘ e,fun l => H (e l),G ∘ e,?_,?_⟩
  · intro l b
    change JointExpansions.AN19.Smoothing univ (G (e l) b)
    cases e l with
    | none => exact hr b
    | some k => exact hd k b
  intro s y hy
  obtain ⟨z,hz,eq⟩ := hs s
  let Y := fun l : I => ∑ b, eval hM C (J l) (H l) b (G l b) s y
  change _ = ∑ l, Y (e l)
  rw [eq y hy,e.sum_comp Y,Fintype.sum_option]
  apply congrArg (fun w => w + ∑ l, Y (some l))
  apply Finset.sum_congr rfl
  intro b _
  have hc := hz b
  rw [input_aux] at hc
  exact he b _ _ hc y hy

def ClassicalRow (P : Action D T) (i : C.atlas.Index) (a : Fin T.rank)
    (L : Field C.atlas T.rank D.rank) (χ : E M.dim → ℂ) : Prop :=
  ∃ (β : TestSpace (patch C.atlas i))
      (d e r : Fin D.rank → Sym M.dim)
      (n : ℕ) (j : Fin n → C.atlas.Index) (η : ∀ l, TestSpace (patch C.atlas (j l)))
      (g : Fin n → Fin D.rank → Sym M.dim),
      (∀ y ∈ tsupport χ, β y = 1) ∧
      (∀ b, PrincipalHomogeneous univ 1 (d b) (e b)) ∧
      (∀ b, JointExpansions.AN19.Smoothing univ (r b)) ∧
      (∀ l b, JointExpansions.AN19.Smoothing univ (g l b)) ∧
      (∀ b y, y ∈ patch C.atlas i → ∀ ξ, ξ ≠ 0 → e b (y,ξ) = χ y * L i (y,ξ) a b) ∧
      ∀ (s : D.sections) y, y ∈ patch C.atlas i →
        χ y * chartComponent C T i (P s) a y =
          (∑ b, (eval hM C i β b (d b) s y + eval hM C i (larger β) b (r b) s y)) +
          ∑ l, ∑ b, eval hM C (j l) (η l) b (g l b) s y

theorem classical_row (sep : LiftApproximation.Spec.separateEntries)
    (diag : LiftApproximation.Spec.diagonalEntry) (h : Psi.Acts C K P)
    (hk : ClassicalKernel 1 K)
    {L : Field C.atlas T.rank D.rank} (hl : Leading 1 K L)
    (x : E M.dim) (hx : x ∈ patch C.atlas i) :
    ∃ W : TopologicalSpace.Opens (E M.dim), x ∈ W ∧ W ≤ patch C.atlas i ∧
    ∀ χ : TestSpace W, ClassicalRow hM C P i a L χ := by
  choose V hxV sub formulas using fun b => classical_diagonal C a b diag hM h hk hl x hx
  let W : TopologicalSpace.Opens (E M.dim) :=
    ⟨(patch C.atlas i : Set _) ∩ ⋂ b, (V b : Set _),
      (patch C.atlas i).isOpen.inter (isOpen_iInter_of_finite fun b => (V b).isOpen)⟩
  have hw : W ≤ patch C.atlas i := fun _ h => h.1
  have hw' (b) : W ≤ V b := fun _ h => mem_iInter.mp h.2 b
  refine ⟨W,⟨hx,mem_iInter.mpr hxV⟩,hw,?_⟩
  intro χ
  obtain ⟨β,hβ⟩ := ProperAction.compact_cutoff (U := W) χ.hasCompactSupport χ.tsupport_subset
  let B := widen hw β
  obtain ⟨n,j,η,g,hg,hs⟩ := split_input hM C a sep h hk.1 (widen hw χ) B hβ
  choose d e r hd hr he hp using fun b =>
    formulas b (widen (hw' b) χ) (widen (hw' b) β)
  refine ⟨B,d,e,r,n,j,η,g,fun y hy => (hβ y hy).self_of_nhds,hd,hr,hg,he,?_⟩
  intro s y hy
  obtain ⟨z,hz,eq⟩ := hs s
  refine (eq y hy).trans (congrArg (fun w => w +
    ∑ l, ∑ b, eval hM C (j l) (η l) b (g l b) s y) ?_)
  apply Finset.sum_congr rfl
  intro b _
  have hc := hz b
  rw [input_aux] at hc
  have hv := hp b (whole (input hM C i (larger B) b s)) (z b) hc y hy
  unfold eval
  rw [input_aux hM C b B s]
  exact hv

end Active


namespace Active
open BundleCalculus LocalCalculus TopologicalSpace
variable (hM : Closed M) (C : Presentation D T)

include hM in
theorem output_cut (i : C.atlas.Index) (V : Opens (E M.dim))
    (f : M → ℝ) (hf : ScalarOn M univ f) (hn : ∀ x, 0 ≤ f x)
    (hs : ∀ x ∈ tsupport f, C.base x ∈ (C.atlas.chart i).source ∧
      C.atlas.chart i (C.base x) ∈ V) :
    ∃ χ : TestSpace (patch C.atlas i), tsupport χ ⊆ V ∧
      (∀ z, (χ z).im = 0 ∧ 0 ≤ (χ z).re) ∧
      ∀ x, liftCut C.atlas i χ (C.base x) = (f x : ℂ) := by
  classical
  let := hM.1
  let e := C.atlas.chart i
  let g := e.target.indicator (fun t => (f (backPoint C i t) : ℂ))
  let A := (fun x => e (C.base x)) '' tsupport f
  have hc : IsCompact A := (isClosed_tsupport f).isCompact.image_of_continuousOn
    (e.continuousOn.comp C.base.continuous.continuousOn (fun x hx => (hs x hx).1))
  have ht : tsupport g ⊆ A := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    change g z ≠ 0 at hz
    by_cases h : z ∈ e.target
    · unfold g at hz
      rw [indicator_of_mem h] at hz
      refine ⟨backPoint C i z,subset_tsupport f (Complex.ofReal_ne_zero.mp hz),?_⟩
      unfold backPoint
      change e (C.base (C.base.symm (e.symm z))) = z
      rw [C.base.apply_symm_apply,e.right_inv h]
    exact (hz (indicator_of_notMem h _)).elim
  have ht' : tsupport g ⊆ e.target :=
    ht.trans (image_subset_iff.mpr fun x hx => e.map_source (hs x hx).1)
  have hg : ContDiff ℝ ∞ g := by
    rw [← contMDiff_iff_contDiff]
    refine contMDiff_of_tsupport fun z hz => ?_
    have hh := (contMDiffOn_univ.mp hf).contMDiffAt.comp z (smoothBack C hM i (ht' hz))
    apply (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp z hh).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (ht' hz)] with t h
    exact indicator_of_mem h _
  refine ⟨⟨g,hg,hc.of_isClosed_subset (isClosed_tsupport _) ht,ht'⟩,
    ht.trans (image_subset_iff.mpr fun x hx => (hs x hx).2),?_,?_⟩
  · intro z
    change (g z).im = 0 ∧ 0 ≤ (g z).re
    by_cases h : z ∈ e.target <;> simp [g,h,hn]
  intro x
  change e.source.indicator (fun y => g (e y)) (C.base x) = _
  by_cases hx : C.base x ∈ e.source
  · rw [indicator_of_mem hx]
    unfold g
    rw [indicator_of_mem (e.map_source hx),back_chart C i hx]
  rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport f from fun h => hx (hs x h).1),Complex.ofReal_zero]

include hM in
theorem output_partition
    (R : ∀ i : C.atlas.Index, Fin T.rank → TestSpace (patch C.atlas i) → Prop)
    (good : ∀ i a z, z ∈ patch C.atlas i → ∃ V : Opens (E M.dim), z ∈ V ∧
      V ≤ patch C.atlas i ∧ ∀ χ : TestSpace V, ∀ h : V ≤ patch C.atlas i, R i a (widen h χ)) :
    ∃ J : FiniteLocalization C.atlas, ∀ k a, R (J.idx k) a (J.cut k) := by
  classical
  choose i hi using fun x : M => C.atlas.cover (C.base x)
  let z := fun x => C.atlas.chart (i x) (C.base x)
  have aux (x : M) (a : Fin T.rank) : ∃ V : Opens (E M.dim), z x ∈ V ∧
      V ≤ patch C.atlas (i x) ∧ ∀ χ : TestSpace V, ∀ h : V ≤ patch C.atlas (i x),
        R (i x) a (widen h χ) :=
    good (i x) a (z x) ((C.atlas.chart (i x)).map_source (hi x))
  choose V hz hv hr using aux
  let W := fun x : M => (⟨⋂ a : Fin T.rank, (V x a : Set (E M.dim)),
    isOpen_iInter_of_finite fun a => (V x a).isOpen⟩ : Opens (E M.dim))
  let U := fun x => C.base ⁻¹' ((C.atlas.chart (i x)).source ∩
    (C.atlas.chart (i x)) ⁻¹' (W x : Set _))
  have ho (x) : IsOpen (U x) :=
    ((C.atlas.chart (i x)).isOpen_inter_preimage (W x).isOpen).preimage C.base.continuous
  obtain ⟨J⟩ := LiftBundleGeometry.Results.refinement hM U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hi x,mem_iInter.mpr (hz x)⟩)
  choose χ hs hn he using fun k => output_cut hM C (i (J.idx k)) (W (J.idx k))
    (J.cut k) (J.smooth k) (J.nonneg k) (fun _ hx => J.sub k hx)
  refine ⟨⟨J.n,fun k => i (J.idx k),χ,hn,?_⟩,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := C.base.surjective y
    change ∑ k, liftCut C.atlas (i (J.idx k)) (χ k) (C.base x) = 1
    simp only [he,← Complex.ofReal_sum,J.unity,Complex.ofReal_one]
  intro k a
  exact hr (J.idx k) a
    ⟨χ k,(χ k).contDiff,(χ k).hasCompactSupport,
      fun _ h => mem_iInter.mp (hs k h) a⟩ (hv (J.idx k) a)


theorem active_classical (sep : LiftApproximation.Spec.separateEntries)
    (diag : LiftApproximation.Spec.diagonalEntry) {P : Action D T}
    {σ : Symbol D T} (hp : PrincipalSymbol 1 P σ) :
    ∃ (A : Presentation D T) (L : Field A.atlas T.rank D.rank)
      (J : FiniteLocalization A.atlas), Represents A L σ ∧
      ∀ k a, ClassicalRow hM A P (J.idx k) a L (J.cut k) := by
  obtain ⟨A,K,L,h,hk,hl,hσ⟩ := hp
  have aux (i : A.atlas.Index) a z (hz : z ∈ patch A.atlas i) :=
    classical_row hM A a sep diag h hk hl z hz
  obtain ⟨J,hJ⟩ := output_partition hM A
    (fun i a χ => ClassicalRow hM A P i a L χ) (by
      intro i a z hz
      obtain ⟨V,hv,hs,hr⟩ := aux i a z hz
      exact ⟨V,hv,hs,fun χ _ => hr χ⟩)
  exact ⟨A,L,J,hσ,hJ⟩

theorem active_smoothing (sep : LiftApproximation.Spec.separateEntries)
    (rect : LiftApproximation.Spec.smoothRectangle) {P : Action D T}
    (hp : Psi.Smoothing P) :
    ∃ (A : Presentation D T) (J : FiniteLocalization A.atlas),
      ∀ k a, RapidRow hM A P (J.idx k) a (J.cut k) := by
  obtain ⟨A,K,h,hk⟩ := hp
  let := hM.1
  let : CompactSpace A.atlas.Base := A.base.compactSpace
  obtain ⟨J⟩ := ClosedDuality.localization A.atlas
  exact ⟨A,J,fun k a => smooth_row hM A a sep rect h hk _⟩
end Active


namespace Spatial
variable {G H : SmoothBundle M ℂ}

namespace Map
variable (F : Map D T)

def matrix (a x : M) : Matrix (Fin T.rank) (Fin D.rank) ℂ :=
  fun i j => T.coord a x (F.val x ((D.coord a x).symm (Pi.single j 1))) i

theorem matrix_apply (a x : M) (u : D.fiber x) (i : Fin T.rank) :
    T.coord a x (F.val x u) i = ∑ j, F.matrix a x i j * D.coord a x u j := by
  conv_lhs =>
    rw [← (D.coord a x).symm_apply_apply u,pi_eq_sum_univ' (D.coord a x u)]
  simp only [map_sum,map_smul,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
def differential : DifferentialOperator D T 0 where
  act := F.act
  coeff a x _ _ := F.matrix a x
  smooth a _ _ _ i j :=
    (F.smooth a a (Pi.single j 1) i).mono (fun _ h => ⟨h.2,h.1.2⟩)
  formula := by
    intro a x hx s i
    simpa [SymbolRules.jetZero hx.1.1] using! F.matrix_apply a x (s.val x) i

theorem principal (hM : Closed M) : PrincipalSymbol 0 F.act (fun x _ => F.val x) := by
  have h := LocalCalculus.differential hM F.differential
  have he : F.differential.symbol = fun x _ => F.val x := by
    funext x ξ
    apply LinearMap.ext
    intro v
    apply (T.coord x x).injective
    funext i
    rw [F.matrix_apply x x v i]
    simp [DifferentialOperator.symbol,DifferentialOperator.symbolMatrix,differential,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct,RCLike.re_to_complex,RCLike.im_to_complex]
  rw [he,Nat.cast_zero] at h
  exact h

theorem classical (hM : Closed M) : IsClassical 0 F.act := by
  obtain ⟨C,K,_,h,hk,_⟩ := F.principal hM
  exact ⟨C,K,h,hk⟩

theorem bounded (hM : Closed M) {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {J : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model δ I s) (Y : Sobolev.Scale.Model δ J s) :
    ∃ L, ExtendsAction ν X Y F.act L := by
  have h := Quantize.mapping hM (F.classical hM) ν (B := J) X
  rw [sub_zero] at h
  exact h Y
end Map

theorem smoothing_iff (hM : Closed M) (P : Action D T) :
    Psi.Smoothing P ↔ ∀ m, IsClassical m P := by
  constructor
  · rintro ⟨C,K,h,hk⟩ m
    exact ⟨C,K,h,hk.1,fun i a b => (Bolker.smooth_classical (hk.2 i a b) m).1⟩
  intro h
  obtain ⟨C,K,hp,_⟩ := h 0
  refine ⟨C,K,hp,(BundleCalculus.smoothing K).mp ?_⟩
  intro m
  obtain ⟨L,_,_,hl,hk,_⟩ := LocalCalculus.transport hM (h m) C
  obtain rfl := LocalCalculus.kernel_unique C hp hl
  exact ⟨hk.1,fun i a b => (hk.2 i a b).1⟩

theorem sandwich (hM : Closed M) (A : Map D G) (B : Map H T)
    {P : Action G H} {σ : Symbol G H} {m : ℝ} (hp : PrincipalSymbol m P σ) :
    PrincipalSymbol m (B.act.comp (P.comp A.act))
      (fun x ξ => (B.val x).comp ((σ x ξ).comp (A.val x))) := by
  have h := LocalCalculus.composition hM
    (LocalCalculus.composition hM (A.principal hM) hp) (B.principal hM)
  rwa [add_zero,zero_add] at h


theorem sandwich_smooth (hM : Closed M) (A : Map D G) (B : Map H T)
    {P : Action G H} (hp : Psi.Smoothing P) :
    Psi.Smoothing (B.act.comp (P.comp A.act)) := by
  apply (smoothing_iff hM _).mpr
  intro m
  obtain ⟨σ,hσ⟩ := LocalCalculus.principal_exists hM ((smoothing_iff hM P).mp hp m)
  obtain ⟨C,K,_,h,hk,_⟩ := sandwich hM A B hσ
  exact ⟨C,K,h,hk⟩

def sameBase (A : Map D G) (B : Map H T) : Transport D T G H where
  e := Homeomorph.refl M
  smooth := contMDiff_id
  inverse := contMDiff_id
  left := B.val
  right := A.val
  leftSmooth := B.smooth
  rightSmooth a b u j := (A.smooth b a u j).mono fun _ h => ⟨h.2,h.1⟩
  before := A.act
  after := B.act
  input _ _ := rfl
  output _ _ := rfl

theorem sameBase_compatible (hM : Closed M) (A : Map D G) (B : Map H T) :
    (sameBase A B).Compatible := by
  refine ⟨?_,fun _ hp => sandwich_smooth hM A B hp,?_⟩
  · intro P σ hp
    have hs : (sameBase A B).sym σ = fun x ξ => (B.val x).comp ((σ x ξ).comp (A.val x)) := by
      funext x ξ
      change (B.val x).comp ((σ x (ξ.comp
        (mfderiv M.model M.model (@id M) x).inverse.toLinearMap)).comp (A.val x)) = _
      rw [mfderiv_id,ContinuousLinearMap.inverse_id]
      rfl
    rw [hs]
    exact sandwich hM A B hp
  intro δ ν I O s t X Y
  obtain ⟨J⟩ := (Sobolev.Scale.comparison M hM ℂ G δ).1
  obtain ⟨K⟩ := (Sobolev.Scale.comparison M hM ℂ H δ).1
  obtain ⟨U⟩ := Sobolev.Scale.model_exists (d := δ) hM J s
  obtain ⟨V⟩ := Sobolev.Scale.model_exists (d := δ) hM K t
  obtain ⟨L,hL⟩ := A.bounded hM ν X U
  obtain ⟨Z,hZ⟩ := B.bounded hM ν V Y
  exact ⟨δ,ν,J,K,U,V,L,Z,hL,hZ⟩


theorem factors_compatible (hM : Closed M) (F : Transport G H B R) (hf : F.Compatible)
    (A : Map D G) (Z : Map H T) : (factors F A Z).Compatible := by
  have ha (P : Action B R) : (factors F A Z).act P = Z.act.comp ((F.act P).comp A.act) := by
    apply LinearMap.ext
    intro s
    rfl
  have hs (σ : Symbol B R) : (factors F A Z).sym σ =
      fun x ξ => (Z.val x).comp ((F.sym σ x ξ).comp (A.val x)) := by
    funext x ξ
    apply LinearMap.ext
    intro v
    rfl
  refine ⟨?_,?_,?_⟩
  · intro P σ hp
    rw [ha,hs]
    exact sandwich hM A Z (hf.1 P σ hp)
  · intro P hp
    rw [ha]
    exact sandwich_smooth hM A Z (hf.2.1 P hp)
  intro δ ν I O s t X Y
  obtain ⟨J⟩ := (Sobolev.Scale.comparison M hM ℂ G δ).1
  obtain ⟨K⟩ := (Sobolev.Scale.comparison M hM ℂ H δ).1
  obtain ⟨U⟩ := Sobolev.Scale.model_exists (d := δ) hM J s
  obtain ⟨V⟩ := Sobolev.Scale.model_exists (d := δ) hM K t
  obtain ⟨L,hL⟩ := A.bounded hM ν X U
  obtain ⟨Q,hQ⟩ := Z.bounded hM ν V Y
  obtain ⟨γ,μ,J',K',U',V',L',Q',hL',hQ'⟩ := hf.2.2 ν U V
  exact ⟨γ,μ,J',K',U',V',L'.comp L,Q.comp Q',
    fun f x hx => hL' _ _ (hL f x hx),fun f y hy => hQ _ _ (hQ' f y hy)⟩
end Spatial



section Vertical
variable (d : BundleData)

theorem vertical_change (q : d.P.Q) (g : d.K.G) (y : d.F)
    (ξ : ∀ m, Cotangent d.M m) :
    VerticalCov d.Z (d.P.right q g) y (ξ _) =
      (VerticalCov d.Z q (d.r.act g y) (ξ _)).comp
        (mfderiv d.F.model d.F.model (d.r.act g) y).toLinearMap := by
  have hq : Smooth d.F d.M (d.Z.pair q) :=
    d.Z.smooth.comp ((contMDiff_const (c := q)).prodMk contMDiff_id)
  have hg : Smooth d.F d.F (d.r.act g) :=
    d.r.smooth.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
  have he : d.Z.pair (d.P.right q g) = d.Z.pair q ∘ d.r.act g := funext (d.Z.orbit q g)
  unfold VerticalCov
  rw [he,mfderiv_comp y (hq.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)]
  rfl

def vertical_fiber (q : d.P.Q) (y : d.F) (b : d.V.fiber y →ₗ[ℂ] d.V'.fiber y) :
    d.D.total.fiber (d.Z.pair q y) →ₗ[ℂ] d.W.total.fiber (d.Z.pair q y) :=
  (d.W.rows (d.P.π q) q y).symm.toLinearMap.comp
    (LinearMap.pi fun k => b.comp ((LinearMap.proj k).comp
      (d.D.rows (d.P.π q) q y).toLinearMap))

theorem vertical_fiber_apply (q : d.P.Q) (y : d.F) (b : d.V.fiber y →ₗ[ℂ] d.V'.fiber y)
    (v : d.D.total.fiber (d.Z.pair q y)) (a : d.X) (k : Fin d.E.rank) :
    d.W.rows a q y (vertical_fiber d q y b v) k = b (d.D.rows a q y v k) := by
  rw [rows_change d.W,rows_change d.D,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  simp only [vertical_fiber,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.pi_apply,LinearMap.proj_apply]

theorem vertical_symbol (hb : FiberCovariance d) :
    ∃ w : Symbol d.D.total d.W.total,
      ∀ q y a k ξ v, d.W.rows a q y (w _ ξ v) k =
        zeroAxis d.β y (VerticalCov d.Z q y ξ) (d.D.rows a q y v k) := by
  classical
  obtain ⟨c,hc,gc⟩ := chosen_base d
  let f := fun p : d.X × d.F => d.Z.pair (c p.1) p.2
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change d.Z.pair (c x) y = d.Z.pair (c x') y' at h
    have e := congrArg d.Z.base h
    rw [d.Z.proj,d.Z.proj,hc,hc] at e
    subst x'
    rw [d.Z.inj _ h]
  let W := fun m : d.M => Cotangent d.M m →
    d.D.total.fiber m →ₗ[ℂ] d.W.total.fiber m
  obtain ⟨w,_,hw⟩ := extend_injective (W := W) f hf fun p ξ =>
    vertical_fiber d (c p.1) p.2 (zeroAxis d.β p.2 (VerticalCov d.Z (c p.1) p.2 ξ))
  have sec (x : d.X) (y : d.F) (a : d.X) (k : Fin d.E.rank)
      (ξ : ∀ m, Cotangent d.M m) (s : ∀ m, d.D.total.fiber m) :
      d.W.rows a (c x) y (w _ (ξ _) (s _)) k =
        zeroAxis d.β y (VerticalCov d.Z (c x) y (ξ _)) (d.D.rows a (c x) y (s _) k) := by
    have he : w (d.Z.pair (c x) y) = fun η =>
        vertical_fiber d (c x) y (zeroAxis d.β y (VerticalCov d.Z (c x) y η)) := hw (x,y)
    rw [he]
    exact vertical_fiber_apply d _ _ _ _ _ _
  have all (q : d.P.Q) (y : d.F) (a : d.X) (k : Fin d.E.rank)
      (ξ : ∀ m, Cotangent d.M m) (s : ∀ m, d.D.total.fiber m) :
      d.W.rows a q y (w _ (ξ _) (s _)) k =
        zeroAxis d.β y (VerticalCov d.Z q y (ξ _)) (d.D.rows a q y (s _) k) := by
    obtain ⟨g,hg⟩ := gc q
    let t := fun m => w m (ξ m) (s m)
    have e := sec (d.P.π q) (d.r.act g y) a k ξ s
    rw [d.W.covariance a _ g y t k,d.D.covariance,← hb,← vertical_change,hg] at e
    exact (d.R.map g y).injective e
  refine ⟨w,?_⟩
  intro q y a k ξ v
  simpa only [Pi.single_eq_same] using all q y a k
    (Pi.single (d.Z.pair q y) ξ) (Pi.single (d.Z.pair q y) v)

theorem lifted_symbols (hb : FiberCovariance d) : ∃ h w, LiftedSymbol d h w := by
  obtain ⟨u,hu⟩ := horizontal_symbol d
  obtain ⟨w,hw⟩ := vertical_symbol d hb
  exact ⟨_,w,⟨u,rfl,hu⟩,hw⟩
end Vertical
end IndexGeometry.GEO12.LiftLocalization.Results


namespace IndexGeometry.GEO12.LiftLocalization.Results.Active
open Psi LiftApproximation LiftBundleGeometry
open BundleCalculus ClosedDuality
variable {M : Manifold} {D T : SmoothBundle M ℂ} (hM : Closed M)
    (C : Presentation D T)

variable {C} {i : C.atlas.Index}


theorem Coefficient.read_eq (c : Coefficient C i) (s : D.sections) :
    c.read hM s = eval hM C c.j c.η c.b c.d s := rfl

theorem Coefficient.principal_eq (c : Coefficient C i) (x : M) (ξ : Cotangent M x)
    (v : D.fiber x) :
    c.principal x ξ v =
      let y := C.atlas.chart i (C.base x)
      normalized c.e (y,LocalCalculus.covector C i x ξ) * c.η y *
        D.coord (C.center i) x v c.b := rfl

def rapidCoeff (i j : C.atlas.Index) (η : TestSpace (patch C.atlas j)) (b : Fin D.rank)
    (d : Sym M.dim) (hd : JointExpansions.AN19.Smoothing univ d) : Coefficient C i :=
  ⟨j,η,b,d,hd 1,0,Or.inl ⟨hd,rfl⟩⟩

theorem rapid_zero (i j : C.atlas.Index) (η : TestSpace (patch C.atlas j)) (b : Fin D.rank)
    (d : Sym M.dim) (hd : JointExpansions.AN19.Smoothing univ d)
    (x : M) (ξ : Cotangent M x) (v : D.fiber x) :
    (rapidCoeff (C := C) i j η b d hd).principal x ξ v = 0 := by
  simp [Coefficient.principal,rapidCoeff,normalized]

theorem rapid_coefficients {P : Action D T} {a : Fin T.rank} {χ : TestSpace (patch C.atlas i)}
    (h : RapidRow hM C P i a χ) : Row (C := C) hM P 0 True i a χ := by
  obtain ⟨n,j,η,d,hd,he⟩ := h
  refine ⟨Fin n × Fin D.rank,inferInstance,
    fun l => rapidCoeff i (j l.1) (η l.1) l.2 (d l.1 l.2) (hd l.1 l.2),
    fun _ l => hd _ _,?_,?_⟩
  · intro s y hy
    rw [Fintype.sum_prod_type]
    exact he s y hy
  intro x hx ξ v
  simp [zeroAxis,rapid_zero]

theorem classical_coefficients {P : Action D T} {a : Fin T.rank}
    {χ : TestSpace (patch C.atlas i)} {L : Field C.atlas T.rank D.rank}
    {σ : Psi.Symbol D T} (hσ : Represents C L σ) (h : ClassicalRow hM C P i a L χ) :
    Row (C := C) hM P σ False i a χ := by
  obtain ⟨β,d,e,r,n,j,η,g,hβ,hd,hr,hg,he,hp⟩ := h
  have order (b) : IsSymbol univ 1 (d b) := by
    obtain ⟨_,_,hc,_⟩ := hd b
    exact hc.1
  let main : Fin D.rank → Coefficient C i := fun b =>
    ⟨i,β,b,d b,order b,e b,Or.inr ⟨rfl,hd b⟩⟩
  let rem : Fin D.rank → Coefficient C i := fun b => rapidCoeff i i (larger β) b (r b) (hr b)
  let off : Fin n × Fin D.rank → Coefficient C i := fun l =>
    rapidCoeff i (j l.1) (η l.1) l.2 (g l.1 l.2) (hg l.1 l.2)
  refine ⟨(Fin D.rank ⊕ Fin D.rank) ⊕ (Fin n × Fin D.rank),inferInstance,
    Sum.elim (Sum.elim main rem) off,False.elim,?_,?_⟩
  · intro s y hy
    rw [hp s y hy,Finset.sum_add_distrib,Fintype.sum_sum_type,
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    rfl
  intro x hx ξ v
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,rem,off,rapid_zero,Finset.sum_const_zero,add_zero]
  let y := C.atlas.chart i (C.base x)
  by_cases hξ : ξ = 0
  · subst ξ
    have h0 : LocalCalculus.covector C i x 0 = 0 := rfl
    simp [zeroAxis,main,Coefficient.principal_eq,normalized,h0]
  have hn := LocalCalculus.covector_ne C i hξ
  rw [zeroAxis,ite_eq_right hξ,hσ i x hx ξ hξ v]
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change χ y * (L i (y,LocalCalculus.covector C i x ξ) a b * D.coord (C.center i) x v b) =
    normalized (e b) (y,LocalCalculus.covector C i x ξ) * β y * D.coord (C.center i) x v b
  rw [normalized,ite_eq_right hn,he b y ((C.atlas.chart i).map_source hx) _ hn]
  by_cases hy : y ∈ tsupport χ
  · rw [hβ y hy,mul_one,mul_assoc]
  simp [image_eq_zero_of_notMem_tsupport hy]


/-- The partition and all coefficients are fixed independently of the section
and of the covector. -/
theorem finite_rows (sep : LiftApproximation.Spec.separateEntries)
    (diag : LiftApproximation.Spec.diagonalEntry) (rect : LiftApproximation.Spec.smoothRectangle)
    {P : Action D T} {σ : Psi.Symbol D T} {rapid : Prop}
    (h : (PrincipalSymbol 1 P σ ∧ ¬ rapid) ∨ (Psi.Smoothing P ∧ σ = 0)) :
    ∃ (A : Presentation D T) (J : FiniteLocalization A.atlas),
      ∀ k a, Row (C := A) hM P σ rapid (J.idx k) a (J.cut k) := by
  rcases h with ⟨hp,hf⟩ | ⟨hp,rfl⟩
  · obtain ⟨A,L,J,hσ,hJ⟩ := active_classical hM sep diag hp
    refine ⟨A,J,?_⟩
    rw [propext (iff_false_intro hf)]
    exact fun k a => classical_coefficients hM hσ (hJ k a)
  obtain ⟨A,J,hJ⟩ := active_smoothing hM sep rect hp
  refine ⟨A,J,?_⟩
  intro k a
  obtain ⟨ι,I,c,hr,ha,hs⟩ := rapid_coefficients hM (hJ k a)
  exact ⟨ι,I,c,fun _ => hr trivial,ha,hs⟩

/-- Reassemble at one point in the original fiber. The row data need only
hold inside the corresponding output chart. -/
theorem reconstruct (J : FiniteLocalization C.atlas) (x : M) (v : T.fiber x)
    (w : Fin J.count → Fin T.rank → ℂ)
    (hw : ∀ k, C.base x ∈ (C.atlas.chart (J.idx k)).source →
      ∀ a, w k a = J.cut k (C.atlas.chart (J.idx k) (C.base x)) *
        T.coord (C.center (J.idx k)) x v a) :
    v = ∑ k, (C.atlas.chart (J.idx k)).source.indicator
      (fun _ => (T.coord (C.center (J.idx k)) x).symm (w k)) (C.base x) := by
  have eq (k) : (C.atlas.chart (J.idx k)).source.indicator
      (fun _ => (T.coord (C.center (J.idx k)) x).symm (w k)) (C.base x) =
      liftCut C.atlas (J.idx k) (J.cut k) (C.base x) • v := by
    unfold liftCut
    by_cases hx : C.base x ∈ (C.atlas.chart (J.idx k)).source
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      apply (T.coord (C.center (J.idx k)) x).injective
      rw [LinearEquiv.apply_symm_apply,map_smul]
      exact funext (hw k hx)
    rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_smul]
  simp_rw [eq]
  rw [← Finset.sum_smul,show ∑ k, liftCut C.atlas (J.idx k) (J.cut k) (C.base x) = 1
    from J.unity (C.base x),one_smul]

end IndexGeometry.GEO12.LiftLocalization.Results.Active


namespace IndexGeometry.GEO12.LiftLocalization.Results.Equivariance
open Psi LiftBundleGeometry LocalCalculus SymbolRules TopologicalSpace P102.U4 Coordinate
variable {K : CompactGroup} {M : Manifold} {r : BaseAction K M}
    {D T : SmoothBundle M ℂ}

def diffeo (r : BaseAction K M) (g : K.G) : M ≃ₘ^∞⟮M.model,M.model⟯ M where
  toFun := r.act g
  invFun := r.act g⁻¹
  left_inv y := by rw [← r.mul, inv_mul_cancel, r.one]
  right_inv y := by rw [← r.mul, mul_inv_cancel, r.one]
  contMDiff_toFun := r.smooth.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
  contMDiff_invFun := r.smooth.comp ((contMDiff_const (c := g⁻¹)).prodMk contMDiff_id)

variable (v w : View D T) (e : M ≃ₘ^∞⟮M.model,M.model⟯ M)

def region : Opens (E M.dim) :=
  ⟨v.chart.target ∩ v.chart.symm ⁻¹' (e ⁻¹' w.chart.source),
    v.chart.continuousOn_symm.isOpen_inter_preimage v.chart.open_target
      (w.chart.open_source.preimage e.continuous)⟩

def move (t : E M.dim) := w.chart (e (v.chart.symm t))

lemma move_mem : MapsTo (move v w e) (region v w e) (region w v e.symm) := by
  intro t ht
  refine ⟨w.chart.map_source ht.2,?_⟩
  change e.symm (w.chart.symm (w.chart (e (v.chart.symm t)))) ∈ v.chart.source
  rw [w.chart.left_inv ht.2,e.symm_apply_apply]
  exact v.chart.map_target ht.1

lemma move_inv (t) (ht : t ∈ region v w e) : move w v e.symm (move v w e t) = t := by
  unfold move
  rw [w.chart.left_inv ht.2,e.symm_apply_apply,v.chart.right_inv ht.1]

lemma move_smooth : ContDiffOn ℝ ∞ (move v w e) (region v w e) := by
  intro t ht
  exact ((w.forward ht.2).comp t (e.contMDiff.contMDiffAt.comp t
    (v.inverse t ht.1))).contDiffAt.contDiffWithinAt

def overlapChart : SmoothChart (region w v e.symm) (region v w e) :=
  ⟨move v w e,move w v e.symm,move_mem v w e,move_mem w v e.symm,
   move_inv v w e,move_inv w v e.symm,move_smooth v w e,move_smooth w v e.symm⟩

def matrix {B : SmoothBundle M ℂ} (L : LinearAction r B) (g : K.G) (t : E M.dim) :
    Mat B.rank B.rank :=
  let x := v.chart.symm t
  LinearMap.toMatrix' (((B.coord v.center x).symm.trans
    ((L.map g x).trans (B.coord w.center _))).toLinearMap)

lemma matrix_apply {B : SmoothBundle M ℂ} (L : LinearAction r B) (g : K.G)
    (t : E M.dim) (u : B.fiber (v.chart.symm t)) :
    Matrix.toLin' (matrix v w L g t) (B.coord v.center _ u) =
      B.coord w.center _ (L.map g _ u) := by
  simp [matrix]


lemma frames {B : SmoothBundle M ℂ} (L : LinearAction r B) (g : K.G)
    (hv : ∀ x ∈ v.chart.source, x ∈ B.patch v.center)
    (hw : ∀ x ∈ w.chart.source, x ∈ B.patch w.center) :
    Change.Frames (region v w (diffeo r g)) (matrix v w L g) := by
  constructor
  · intro i j t ht
    have hf := (L.smooth v.center w.center (Pi.single j 1) i).contMDiffAt
      ((((B.opened v.center).preimage continuous_snd).inter
        ((B.opened w.center).preimage r.smooth.continuous)).mem_nhds
          (x := (g,v.chart.symm t)) ⟨hv _ (v.chart.map_target ht.1),hw _ ht.2⟩)
    simp only [matrix,LinearMap.toMatrix'_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply]
    exact (hf.comp t ((contMDiffAt_const (c := g)).prodMk (v.inverse t ht.1))).contDiffAt.contDiffWithinAt
  · intro t _
    unfold matrix
    dsimp only
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' _).ne_zero

open private lp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus

set_option backward.isDefEq.respectTransparency false in
lemma inverse_basis (hM : Closed M) {x : M} (hx : x ∈ v.chart.source) (l : Fin M.dim) :
    (mfderiv 𝓘(ℝ, E M.dim) M.model v.chart.symm (v.chart x)
      (EuclideanSpace.single l 1) : Model M) = chartBasis v.center x l := by
  let I := extChartAt M.model v.center
  let J := extChartAt M.model x
  have ha := (v.domain x hx).1.1
  have hp : v.chart x = lp M (I x) := by ext j; exact v.eq x hx j
  have hj := chartSmooth (mem_extChartAt_source (I := M.model) x)
  have he : J ∘ v.chart.symm =ᶠ[𝓝 (v.chart x)] (J ∘ I.symm) ∘ (lp M).symm := by
    filter_upwards [v.chart.open_target.mem_nhds (v.chart.map_source hx)] with t ht
    have eq : t = lp M (I (v.chart.symm t)) :=
      (v.chart.right_inv ht).symm.trans (by ext j; exact v.eq _ (v.chart.map_target ht) j)
    have h : (lp M).symm t = I (v.chart.symm t) :=
      (congrArg (lp M).symm eq).trans ((lp M).symm_apply_apply _)
    simp only [Function.comp_apply,h,I.left_inv (v.domain _ (v.chart.map_target ht)).1.1]
  have hc := mfderiv_comp_apply_of_eq (v.chart x) (hj.mdifferentiableAt (by simp))
    ((v.inverse _ (v.chart.map_source hx)).mdifferentiableAt (by simp))
    (v.chart.left_inv hx) (EuclideanSpace.single l 1)
  rw [mfderiv_extChartAt_self,mfderiv_eq_fderiv] at hc
  have hd : DifferentiableAt ℝ (J ∘ I.symm) ((lp M).symm (v.chart x)) := by
    rw [hp,ContinuousLinearEquiv.symm_apply_apply]
    exact (inChart hM ha hj).differentiableAt (by simp)
  rw [basisDerivative hM ha]
  refine hc.symm.trans ?_
  change fderiv ℝ (J ∘ v.chart.symm) (v.chart x) (EuclideanSpace.single l 1) = _
  rw [he.fderiv_eq,fderiv_comp _ hd (lp M).symm.differentiableAt,
    hp,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.fderiv]
  rfl


def backD (t : E M.dim) : E M.dim →L[ℝ] Model M :=
  mfderiv 𝓘(ℝ, E M.dim) M.model v.chart.symm t

lemma move_at {x : M} (hx : x ∈ v.chart.source) :
    move v w e (v.chart x) = w.chart (e x) := by
  rw [move,v.chart.left_inv hx]

lemma region_at {x : M} (hx : x ∈ v.chart.source) (hy : e x ∈ w.chart.source) :
    v.chart x ∈ region v w e := by
  refine ⟨v.chart.map_source hx,?_⟩
  change e (v.chart.symm (v.chart x)) ∈ w.chart.source
  rwa [v.chart.left_inv hx]

set_option backward.isDefEq.respectTransparency false in
lemma move_derivative {x : M} (hx : x ∈ v.chart.source) (hy : e x ∈ w.chart.source)
    (z : E M.dim) :
    backD w (w.chart (e x)) (fderiv ℝ (move v w e) (v.chart x) z) =
      mfderiv M.model M.model e x (backD v (v.chart x) z) := by
  have ht := region_at v w e hx hy
  have he : w.chart.symm ∘ move v w e =ᶠ[𝓝 (v.chart x)] e ∘ v.chart.symm := by
    filter_upwards [(region v w e).isOpen.mem_nhds ht] with s hs
    exact w.chart.left_inv hs.2
  have hd := congrArg (fun L : E M.dim →L[ℝ] Model M => L z)
    (he.mfderiv_eq (I := 𝓘(ℝ, E M.dim)) (I' := M.model))
  change mfderiv 𝓘(ℝ, E M.dim) M.model (w.chart.symm ∘ move v w e) (v.chart x) z =
    mfderiv 𝓘(ℝ, E M.dim) M.model (e ∘ v.chart.symm) (v.chart x) z at hd
  have hm := ((move_smooth v w e).contDiffAt
    ((region v w e).isOpen.mem_nhds ht)).contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply_of_eq _ ((w.inverse _ (w.chart.map_source hy)).mdifferentiableAt
    (by simp)) hm (move_at v w e hx), mfderiv_comp_apply_of_eq _
    (e.contMDiff.mdifferentiable (by simp) x)
    ((v.inverse _ ht.1).mdifferentiableAt (by simp)) (v.chart.left_inv hx),
    mfderiv_eq_fderiv] at hd
  exact hd

def freq (x : M) (ξ : Cotangent M x) : E M.dim :=
  WithLp.toLp 2 (fun j => ξ (chartBasis v.center x j))

lemma dual_move (hM : Closed M) {x : M} (hx : x ∈ v.chart.source)
    (hy : e x ∈ w.chart.source) (η : Cotangent M (e x)) :
    dualInv (fderiv ℝ (move v w e) (v.chart x))
      (freq v x (η.comp (mfderiv M.model M.model e x).toLinearMap)) = freq w (e x) η := by
  let A := fderiv ℝ (move v w e) (v.chart x)
  obtain ⟨g,hg⟩ := adjoint_equiv A ((overlapChart v w e).symm.inv_det_ne_zero
    (region_at v w e hx hy))
  unfold dualInv
  rw [← hg,ContinuousLinearMap.inverse_equiv]
  apply g.symm_apply_eq.mpr
  change _ = g.toContinuousLinearMap _
  rw [hg]
  ext l
  have he := ContinuousLinearMap.adjoint_inner_right A (EuclideanSpace.single l 1)
    (freq w (e x) η)
  rw [EuclideanSpace.inner_single_left,map_one,one_mul,PiLp.inner_apply] at he
  refine Eq.trans ?_ he.symm
  let z := A (EuclideanSpace.single l 1)
  have hz : z = ∑ j, z j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin M.dim) ℝ).sum_repr z).symm
  change η (mfderiv M.model M.model e x (chartBasis v.center x l)) = _
  rw [← inverse_basis v hM hx l]
  refine (congrArg η (move_derivative v w e hx hy (EuclideanSpace.single l 1))).symm.trans ?_
  change η (backD w (w.chart (e x)) z) = _
  let etaLin : Model M →ₗ[ℝ] ℝ := η
  change etaLin (backD w (w.chart (e x)) z) = _
  conv_lhs => rw [hz]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,Real.inner_apply]
  change z j * η (backD w (w.chart (e x)) (EuclideanSpace.single j 1)) =
    z j * η (chartBasis w.center (e x) j)
  exact congrArg (fun a : Model M => z j * etaLin a) (inverse_basis w hM hy j)


variable (C : Presentation D T) (hM : Closed M)
  (L : LinearAction r D) (R : LinearAction r T)
  (g : K.G) (i j : C.atlas.Index)

def subKernel (P : BundleKernel C.src C.dst) (i : C.atlas.Index)
    (U : Opens (E M.dim)) (h : U ≤ patch C.atlas i) : MatrixKernel U T.rank D.rank :=
  fun a b => Change.restrictK (diagonalKernel P i a b) h

include hM in
def Conjugacy (P : BundleKernel C.src C.dst) :=
  let v := view C hM i
  let w := view C hM j
  let e := diffeo r g
  Change.Conjugate false (overlapChart v w e) (matrix v w R g) (matrix v w L g)
    (subKernel C P j (region w v e.symm) fun _ h => h.1)
    (subKernel C P i (region v w e) fun _ h => h.1)


lemma matrix_at {B : SmoothBundle M ℂ} (U : LinearAction r B) (x : M)
    (hx : x ∈ v.chart.source) (u : B.fiber x) :
    Matrix.toLin' (matrix v w U g (v.chart x)) (B.coord v.center x u) =
      B.coord w.center _ (U.map g x u) := by
  unfold matrix
  rw [v.chart.left_inv hx]
  simp

set_option maxHeartbeats 800000 in
theorem symbol_change {P : BundleKernel C.src C.dst}
    {a : BundleCalculus.Field C.atlas T.rank D.rank} {σ : Symbol D T}
    (hp : ClassicalKernel 1 P) (ha : Leading 1 P a) (hs : Represents C a σ)
    (hc : Conjugacy C hM L R g i j P) (x : M)
    (hi : C.base x ∈ (C.atlas.chart i).source)
    (hj : C.base (r.act g x) ∈ (C.atlas.chart j).source)
    (η : Cotangent M (r.act g x)) (u : D.fiber x) :
    R.map g x (zeroAxis σ x (η.comp (mfderiv M.model M.model (r.act g) x).toLinearMap) u) =
      zeroAxis σ (r.act g x) η (L.map g x u) := by
  let v := view C hM i
  let w := view C hM j
  let e := diffeo r g
  let ξ := η.comp (mfderiv M.model M.model (r.act g) x).toLinearMap
  have ht := region_at v w e hi hj
  have ht' := move_mem v w e ht
  rw [move_at v w e hi] at ht'
  have hdual := dual_move v w e hM hi hj η
  by_cases hy : η = 0
  · subst η
    simp [zeroAxis]
  change dualInv _ (freq v x ξ) = _ at hdual
  have hx : ξ ≠ 0 := by
    intro h
    apply covector_ne C j hy
    change dualInv _ (freq v x ξ) = _ at hdual
    rw [h,show freq v x 0 = 0 by ext; rfl,map_zero] at hdual
    exact hdual.symm
  change R.map g x (zeroAxis σ x ξ u) = _
  simp only [zeroAxis,ite_eq_right hy,ite_eq_right hx]
  have hr := frames v w R g (fun y h => (v.domain y h).2) (fun y h => (w.domain y h).2)
  have hl := frames v w L g (fun y h => (v.domain y h).1.2) (fun y h => (w.domain y h).1.2)
  obtain ⟨A,hA⟩ := Change.framePrincipal (overlapChart v w e) hr hl false 1 _ _
    (fun c b => Change.classical_restrict (hp.2 j c b)
      (show region w v e.symm ≤ patch C.atlas j from fun _ h => h.1))
    hc (v.chart x) ht (freq v x ξ) (covector_ne C i hx)
  have eq : A = a j (w.chart (e x),freq w (e x) η) := by
    ext c b : 1
    symm
    apply ((hA c b).1 _).mp
    change Change.PrincipalAt _ _ (move v w e (v.chart x))
      (dualInv (fderiv ℝ (move v w e) (v.chart x)) (freq v x ξ)) _
    rw [move_at v w e hi,hdual]
    exact Change.principal_restrict ((ha.2 j _ ht'.1 _ (covector_ne C j hy) c b _).mpr rfl) _ ht'
  have eq' : a i (v.chart x,freq v x ξ) =
      (matrix v w R g (v.chart x))⁻¹ * A * matrix v w L g (v.chart x) := by
    ext c b : 1
    exact ((hA c b).2 _).mp (Change.principal_restrict
      ((ha.2 i _ ht.1 _ (covector_ne C i hx) c b _).mpr rfl) _ ht)
  have H := congrArg (fun m : Mat T.rank D.rank => matrix v w R g (v.chart x) * m) eq'
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (hr.2 _ ht)),Matrix.one_mul,eq] at H
  have h := congrArg (fun m => Matrix.toLin' m (D.coord v.center x u)) H
  simp only [Matrix.toLin'_mul,LinearMap.comp_apply] at h
  rw [matrix_at v w g L x hi] at h
  apply (T.coord (C.center j) (r.act g x)).injective
  refine (matrix_at v w g R x hi (σ x ξ u)).symm.trans ?_
  change Matrix.toLin' _ (T.coord (C.center i) x (σ x ξ u)) = _
  rw [hs i x hi ξ hx u,hs j _ hj η hy]
  exact h


section Tests
open BundleProductKernel MeasureTheory
variable {n p q : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
  {A : E n → Mat p p} {B : E n → Mat q q}

def pushOut (ha : Change.Frames V A) (a c : Fin p) (v : TestSpace V) : TestSpace U :=
  F.transportTest (localPiece v _ (inverse_smooth ha.1 ha.2 a c))

def pushIn (hb : Change.Frames V B) (b d : Fin q) (u : TestSpace V) : TestSpace U :=
  F.transportTest (localPiece u _ ((hb.1 d b).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn F.symm.inverseJacobian_smooth)))

lemma pushOut_apply (ha : Change.Frames V A) (a c : Fin p) (v : TestSpace V)
    {y} (hy : y ∈ U) :
    pushOut F ha a c v y =
      (A (F.invFun y))⁻¹ a c * v (F.invFun y) * F.inverseJacobian y := by
  rw [pushOut,SmoothChart.transportTest_apply,SmoothChart.transportFunction,
    indicator_of_mem hy,Complex.real_smul]
  change (F.inverseJacobian y : ℂ) * (v (F.invFun y) * (A (F.invFun y))⁻¹ a c) = _
  ring

lemma pushIn_apply (hb : Change.Frames V B) (b d : Fin q) (u : TestSpace V)
    {y} (hy : y ∈ U) :
    pushIn F hb b d u y = B (F.invFun y) d b * u (F.invFun y) := by
  rw [pushIn,SmoothChart.transportTest_apply,SmoothChart.transportFunction,
    indicator_of_mem hy,Complex.real_smul]
  have he : (F.inverseJacobian y : ℂ) * F.symm.inverseJacobian (F.invFun y) = 1 := by
    rw [← Complex.ofReal_mul,show F.inverseJacobian y * F.symm.inverseJacobian (F.invFun y) = 1
      from Change.jac_inv F.symm hy,Complex.ofReal_one]
  change (F.inverseJacobian y : ℂ) * (u (F.invFun y) *
    (B (F.invFun y) d b * F.symm.inverseJacobian (F.invFun y))) = _
  linear_combination B (F.invFun y) d b * u (F.invFun y) * he

lemma pushOut_pair (ha : Change.Frames V A) (a c : Fin p) (v : TestSpace V)
    (f : E n → ℂ) :
    testPairing f (pushOut F ha a c v) =
      testPairing (fun x => (A x)⁻¹ a c * f (F.toFun x)) v := by
  let H := fun x => (A x)⁻¹ a c * f (F.toFun x) * v x
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    U.isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn H
  rw [F.inv_image] at hcov
  change (∫ y, f y * pushOut F ha a c v y) = ∫ x, H x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set _))
    (f := H) (by intro x hx; simp [H,v.zero_on_compl hx]),hcov]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set _))
    (f := fun y => f y * pushOut F ha a c v y)
    (by intro y hy; rw [(pushOut F ha a c v).zero_on_compl hy,Pi.zero_apply,mul_zero])]
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro y hy
  change f y * pushOut F ha a c v y = F.inverseJacobian y • H (F.invFun y)
  rw [pushOut_apply F ha a c v hy,Complex.real_smul]
  unfold H
  rw [F.right_inv y hy]
  ring


lemma conjugate_of_pairs (ha : Change.Frames V A) (hb : Change.Frames V B)
    (P : MatrixKernel U p q) (Q : MatrixKernel V p q)
    (he : ∀ a b (u v : TestSpace V), kernelAction (Q a b) u v =
      ∑ c, ∑ d, kernelAction (P c d) (pushIn F hb b d u) (pushOut F ha a c v)) :
    Change.Conjugate false F A B P Q := by
  obtain ⟨J,hJ⟩ := Change.conjugate_exists F false ha hb P
  suffices Q = J by rwa [this]
  funext a b
  apply Change.tensorDetermines n
  intro u v
  obtain ⟨ψ,hψ,h⟩ := hJ a b (kernelTensor v u)
  rw [he,kernelAction,h]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (P c d)
  apply DFunLike.ext
  intro z
  by_cases hz : z ∈ kernelDomain U
  · change pushOut F ha a c v z.1 * pushIn F hb b d u z.2 = ψ c d z
    rw [hψ,indicator_of_mem hz,pushOut_apply F ha a c v hz.1,pushIn_apply F hb b d u hz.2]
    change _ = (A (F.invFun z.1))⁻¹ a c * B (F.invFun z.2) d b *
      (v (F.invFun z.1) * u (F.invFun z.2)) * F.inverseJacobian z.1
    ring
  · exact ((kernelTensor _ _).zero_on_compl hz).trans ((ψ c d).zero_on_compl hz).symm

lemma pushOut_sum (ha : Change.Frames V A) (a : Fin p) (v : TestSpace V)
    (f : Fin p → E n → ℂ) (hf : ∀ c, ContDiffOn ℝ ∞ (f c) U)
    (h : E n → ℂ)
    (he : ∀ t ∈ V, Matrix.toLin' (A t)⁻¹ (fun c => f c (F.toFun t)) a = h t) :
    testPairing h v = ∑ c, testPairing (f c) (pushOut F ha a c v) := by
  simp_rw [pushOut_pair]
  unfold testPairing JointExpansions.AN19.euclideanVolume
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ V
    · rw [← he t ht,← Finset.sum_mul]; rfl
    · simp [v.zero_on_compl ht]
  · intro c _
    let z := localPiece v _ ((inverse_smooth ha.1 ha.2 a c).mul
      ((hf c).comp F.smooth F.mapsTo))
    apply (z.contDiff.continuous.integrable_of_hasCompactSupport z.hasCompactSupport).congr
    filter_upwards with t
    exact mul_comm _ _
end Tests

open private translate_smooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
open LiftBundleGeometry.Results

lemma translate (s : D.sections) : ∃ t, Translates L g s t := by
  let e := diffeo r g

  have ex (y : M) : ∃ v : D.fiber y, ∀ x, e x = y → HEq v (L.map g x (s.val x)) := by
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨L.map g x (s.val x),?_⟩
    intro z hz
    rw [e.injective hz]
    rfl
  choose f hf using ex
  have ht (x) : f (r.act g x) = L.map g x (s.val x) := eq_of_heq (hf _ x rfl)
  exact ⟨⟨f,translate_smooth L g s f ht⟩,ht⟩

open BundleProductKernel LiftApproximation

def domain (i j : C.atlas.Index) (e : M ≃ₘ^∞⟮M.model,M.model⟯ M) :=
  region (view C hM i) (view C hM j) e

lemma sub (e : M ≃ₘ^∞⟮M.model,M.model⟯ M) :
    domain C hM i j e ≤ patch C.atlas i := fun _ h => h.1

lemma column_support (b : Fin D.rank) (u : TestSpace (domain C hM i j (diffeo r g)))
    (s t : D.sections) (hs : Active.Column C i b
      (Active.widen (sub C hM i j (diffeo r g)) u) s) (ht : Translates L g s t) :
    sectionSupport t ⊆ (view C hM j).chart.source ∩
      (diffeo r g).symm ⁻¹' (view C hM i).chart.source := by
  let v := view C hM i
  let w := view C hM j
  let e := diffeo r g
  have hsub : tsupport u ⊆ v.chart.target := u.tsupport_subset.trans (sub C hM i j e)
  have hcompact := u.hasCompactSupport.image_of_continuousOn
    (e.continuous.comp_continuousOn (v.chart.continuousOn_symm.mono hsub))
  apply Subset.trans (b := (e ∘ v.chart.symm) '' tsupport u)
  · apply closure_minimal _ hcompact.isClosed
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : s.val x ≠ 0 := by
      intro h
      apply hy
      exact (ht x).trans (by rw [h,map_zero]; rfl)
    have hv : x ∈ v.chart.source := hs.1 (subset_closure hx)
    refine ⟨v.chart x,?_,congrArg e (v.chart.left_inv hv)⟩
    by_contra hn
    apply hx
    apply (D.coord (C.center i) x).injective
    rw [map_zero]
    funext l
    rw [← hs.2 x hv l]
    have hz : Active.widen (sub C hM i j e) u (C.atlas.chart i (C.base x)) = 0 :=
      image_eq_zero_of_notMem_tsupport hn
    by_cases h : l = b
    · simpa only [single,ite_eq_left h,Pi.zero_apply] using hz
    · simp [single,h]
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨(u.tsupport_subset hz).2,?_⟩
    change e.symm (e (v.chart.symm z)) ∈ v.chart.source
    rw [e.symm_apply_apply]
    exact v.chart.map_target (hsub hz)

lemma matrix_section {B : SmoothBundle M ℂ} (U : LinearAction r B) (s t : B.sections)
    (ht : Translates U g s t) (z : E M.dim)
    (hz : z ∈ domain C hM i j (diffeo r g)) :
    Matrix.toLin' (matrix (view C hM i) (view C hM j) U g z)
      (fun b => chartComponent C B i s b z) =
    fun b => chartComponent C B j t b
      (move (view C hM i) (view C hM j) (diffeo r g) z) := by
  let v := view C hM i
  let w := view C hM j
  let x := v.chart.symm z
  change Matrix.toLin' (matrix v w U g z) (B.coord v.center x (s.val x)) =
    B.coord w.center (w.chart.symm (w.chart (r.act g x))) (t.val _)
  rw [w.chart.left_inv (show r.act g x ∈ w.chart.source from hz.2),ht x]
  exact matrix_apply v w U g z _


local notation "vi" => view C hM i
local notation "vj" => view C hM j
local notation "eg" => diffeo r g
local notation "Φ" => overlapChart vi vj eg
local notation "domI" => domain C hM i j eg
local notation "domJ" => domain C hM j i (Diffeomorph.symm eg)

lemma input_column (b : Fin D.rank) (u : TestSpace domI) (s t : D.sections)
    (hs : Active.Column C i b (Active.widen (sub C hM i j eg) u) s)
    (ht : Translates L g s t) (hl : Change.Frames domI (matrix vi vj L g))
    (y : M) (hy : C.base y ∈ (C.atlas.chart j).source) (d : Fin D.rank) :
    pushIn Φ hl b d u ((vj).chart y) = D.coord (C.center j) y (t.val y) d := by
  by_cases h : (vj).chart y ∈ domJ
  · let z := (Φ).invFun ((vj).chart y)
    have hz := (Φ).inv_mapsTo h
    have he := matrix_section C hM g i j L s t ht z hz
    change Matrix.toLin' _ _ = fun l => chartComponent C D j t l ((Φ).toFun z) at he
    rw [show (Φ).toFun z = (vj).chart y from (Φ).right_inv _ h] at he
    have hu : (fun l => chartComponent C D i s l z) = Pi.single b (u z) := by
      funext l
      have he' := hs.2 _ (back_mem C i hz.1) l
      rw [chart_back C i hz.1] at he'
      change D.coord _ (backPoint C i z) (s.val _) l = _
      rw [← he']
      by_cases h' : l = b
      · subst l
        simp [single,Active.widen,z]
      · simp [single,h']
    rw [hu,Matrix.toLin'_apply,Matrix.mulVec_single] at he
    have hd := congrFun he d
    change matrix vi vj L g z d b * u z =
      D.coord (C.center j) (backPoint C j (C.atlas.chart j (C.base y))) (t.val _) d at hd
    rw [back_chart C j hy] at hd
    rw [pushIn_apply Φ hl b d u h]
    exact hd
  · have hz : t.val y = 0 := by
      by_contra hn
      exact h (region_at vj vi (eg).symm hy
        (column_support C hM L g i j b u s t hs ht (subset_closure hn)).2)
    rw [(pushIn Φ hl b d u).zero_on_compl h,hz,map_zero]
    rfl

lemma output_pair (a : Fin T.rank) (v : TestSpace domI) (s t : T.sections)
    (ht : Translates R g s t) (hr : Change.Frames domI (matrix vi vj R g)) :
    testPairing (chartComponent C T i s a) v =
      ∑ c, testPairing (chartComponent C T j t c) (pushOut Φ hr a c v) := by
  apply pushOut_sum Φ hr a v (chartComponent C T j t)
  · intro c z hz
    exact ((coordSmooth t (C.domain j _ (back_mem C j hz.1)).2 c).comp z
      (smoothBack C hM j hz.1)).contDiffAt.contDiffWithinAt
  · intro z hz
    change Matrix.toLin' _ (fun c => chartComponent C T j t c (move vi vj eg z)) a = _
    rw [← matrix_section C hM g i j R s t ht z hz,← LinearMap.comp_apply,← Matrix.toLin'_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hr.2 _ hz)),Matrix.toLin'_one]
    rfl

set_option maxHeartbeats 800000 in
lemma conjugacy {P : BundleKernel C.src C.dst} {B : Action D T}
    (h : Psi.Acts C P B) (he : Intertwines L R B) : Conjugacy C hM L R g i j P := by
  have hr := frames vi vj R g (fun y h => ((vi).domain y h).2) (fun y h => ((vj).domain y h).2)
  have hl := frames vi vj L g (fun y h => ((vi).domain y h).1.2) (fun y h => ((vj).domain y h).1.2)
  apply conjugate_of_pairs Φ hr hl
  intro a b u v
  obtain ⟨s,hs⟩ := Active.column_exists C b i (Active.widen (sub C hM i j eg) u)
  obtain ⟨t,ht⟩ := translate L g s
  let U := fun d => Active.widen (sub C hM j i (eg).symm) (pushIn Φ hl b d u)
  let V := fun c => Active.widen (sub C hM j i (eg).symm) (pushOut Φ hr a c v)
  have hsup := column_support C hM L g i j b u s t hs ht
  have hv := h j j t (fun _ hz => (hsup hz).1) U
    (input_column C hM L g i j b u s t hs ht hl) V
  refine Eq.trans (Change.restrictK_apply (diagonalKernel P i a b) (sub C hM i j eg) (kernelTensor v u)) ?_
  refine Eq.trans (b := bundleKernelAction P j j U V) ?_ ?_
  · change P.val i i a b (productTest (Active.widen (sub C hM i j eg) v) (Active.widen (sub C hM i j eg) u)) = _
    rw [Active.component_pair C a b h hs,hv]
    exact output_pair C hM R g i j a v (B s) (B t) (he g s t ht) hr
  · apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    exact (Change.restrictK_apply (diagonalKernel P j c d) (sub C hM j i (eg).symm)
      (kernelTensor (pushOut Φ hr a c v) (pushIn Φ hl b d u))).symm

theorem covariance (d : LiftBundleGeometry.BundleData) : FiberCovariance d := by
  obtain ⟨C,P,a,h,hp,ha,hs⟩ := d.pb
  intro g x η u
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  obtain ⟨j,hj⟩ := C.atlas.cover (C.base (d.r.act g x))
  exact symbol_change C d.hF d.L d.R g i j hp ha hs
    (conjugacy C d.hF d.L d.R g i j h d.equiv) x hi hj η u

end IndexGeometry.GEO12.LiftLocalization.Results.Equivariance

namespace IndexGeometry.GEO12.LiftLocalization.Results
open LiftBundleGeometry
theorem symbols (d : BundleData) : ∃ h w, LiftedSymbol d h w :=
  lifted_symbols d (Equivariance.covariance d)
end IndexGeometry.GEO12.LiftLocalization.Results


namespace IndexGeometry.GEO12.LiftLocalization.Results.Active
open Psi LiftApproximation BundleCalculus TopologicalSpace
variable {M N X : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ}
  {G H : SmoothBundle X ℂ}

variable {n p q : ℕ} {U : Opens (E p)} {V : Opens (E q)} {W : Opens (E n)}

theorem tensorTest_slice (A : ProductChart n p q) (u : TestSpace U) (v : TestSpace V)
    (h : A.coord.symm '' (tsupport u ×ˢ tsupport v) ⊆ W) (z : E p) (y : E q) :
    tensorTest A u v h (A.coord.symm (z,y)) = u z * v y := by
  have e := (A.components (A.coord.symm (z,y))).symm.trans (A.coord.apply_symm_apply _)
  exact congrArg (fun t : E p × E q => u t.1 * v t.2) e

variable {C : Presentation G H} {i : C.atlas.Index} (c : Coefficient C i)

namespace Placement
variable {c} (f : Placement c D T B R q)

def term : Term D T := f.termValue

end Placement
end IndexGeometry.GEO12.LiftLocalization.Results.Active
