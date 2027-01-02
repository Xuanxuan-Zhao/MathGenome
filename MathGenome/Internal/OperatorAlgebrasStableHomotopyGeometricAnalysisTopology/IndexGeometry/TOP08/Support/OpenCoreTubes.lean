import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreMeridian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreNormalTurn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreRimThickening
import Mathlib.Analysis.Complex.Tietze
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OpenCoreArcs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreTubes

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec NormalSpec NormalMapSpec OpenCoreSpec OpenCoreArcSpec
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
variable {k n m q r j : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A} {O : Set R.M}

namespace Reduction
open RelativeCore
abbrev Radius := Set.Ioc (0 : ℝ) 1

def restrictFace (s : Radius) : C(Face q r, Face q r) :=
  ⟨fun p => (p.1,shrink r (⟨s.val,s.property.1.le,s.property.2⟩,p.2)),
    continuous_fst.prodMk ((shrink r).continuous.comp
      (continuous_const.prodMk continuous_snd))⟩

lemma restrict_inj (s : Radius) : Function.Injective (restrictFace (q := q) (r := r) s) := by
  intro x y h
  exact Prod.ext (show (restrictFace s x).1 = (restrictFace s y).1 from congrArg Prod.fst h)
    (Subtype.ext (smul_right_injective (E r) s.property.1.ne'
      (congrArg (fun p : Face q r => p.2.val) h)))

lemma restrict_center (s : Radius) (x : Sphere q) :
    restrictFace s (x,center r) = (x,center r) :=
  Prod.ext rfl (Subtype.ext (smul_zero s.val))

variable {M : Manifold}

lemma scale_derivative (a : Tube M q r) (s : Radius) (p : Face q r)
    (u : E q) (v : E r) :
    mfderiv 𝓘(ℝ,E q × E r) M.model (a.ext ∘ scale q r s.val)
      (p.1.val,p.2.val) (u,v) =
    mfderiv 𝓘(ℝ,E q × E r) M.model a.ext
      ((restrictFace s p).1.val,(restrictFace s p).2.val) (u,s.val • v) := by
  have h : ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ a.ext
      (scale q r s.val (p.1.val,p.2.val)) := a.regular (restrictFace s p)
  rw [mfderiv_comp _ (h.mdifferentiableAt (by simp))
    (((scale q r s.val).contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, (scale q r s.val).hasFDerivAt.fderiv]
  rfl

def reduceTube (a : Tube M q r) (s : Radius) : Tube M q r where
  ext := a.ext ∘ scale q r s.val
  regular p := (a.regular (restrictFace s p)).comp (f := scale q r s.val)
    _ (scale q r s.val).contMDiff.contMDiffAt
  embedded := (a.embedded.continuous.comp (restrictFace s).continuous).isClosedEmbedding
    (a.embedded.injective.comp (restrict_inj s)) |>.isEmbedding
  inside p := a.inside (restrictFace s p)
  immersion p u v h hz := by
    rw [scale_derivative] at hz
    obtain ⟨hu,hv⟩ := a.immersion (restrictFace s p) u (s.val • v) h hz
    exact ⟨hu,(smul_eq_zero.mp hv).resolve_left s.property.1.ne'⟩

def scaleColumns (q r j : ℕ) (s : Radius) :
    ((E q × E r) × V j) ≃ₗ[ℝ] ((E q × E r) × V j) :=
  ((LinearEquiv.refl ℝ (E q)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ (E r) s.val s.property.1.ne')).prodCongr
    (LinearEquiv.refl ℝ _)

variable {c : ClassData R q} {D : Triv (target R) c.g j} {a : Tube R.M q r}

def reduceExtension (e : Extension c D a) (s : Radius) :
    Extension c D (reduceTube a s) where
  H := e.H.comp ((ContinuousMap.id Time).prodMap (restrictFace s))
  start p := e.start (restrictFace s p)
  finish p := e.finish (restrictFace s p)
  transport := reindex e.transport (fun z : Time × Face q r => (z.1,restrictFace s z.2))
    (continuous_fst.prodMk ((restrictFace s).continuous.comp continuous_snd))
  initial p := e.initial (restrictFace s p)
  last := reindex e.last (restrictFace s) (restrictFace s).continuous
  terminal p := e.terminal (restrictFace s p)
  L t p := (scaleColumns q r j s).trans (e.L t (restrictFace s p))
  continuous := e.continuous.comp ((continuous_fst.fst.prodMk
    ((restrictFace s).continuous.comp continuous_fst.snd)).prodMk
      ((scaleColumns q r j s).toLinearMap.continuous_of_finiteDimensional.comp continuous_snd))
  constant p p' := by rw [e.constant (restrictFace s p) (restrictFace s p')]
  boundary p u v w := by
    change e.L 1 (restrictFace s p) ((u,s.val • v),w) = _
    rw [e.boundary]
    exact congrArg (fun z => (-inner ℝ p.1.val u,
      derivative R.M R.b.emb (attach a (restrictFace s p)) z +
        ((R.b.iso (attach a (restrictFace s p))).symm
          (e.last.coord (restrictFace s p) w)).val))
      (scale_derivative a s p (u - inner ℝ p.1.val u • p.1.val) v).symm

lemma unchanged (a : Tube M q r) (s : Radius) (x : Sphere q) :
    attach (reduceTube a s) (x,center _) = attach a (x,center _) :=
  congrArg (attach a) (restrict_center s x)

lemma recast {Y : Type} [TopologicalSpace Y] {x y y' z : Y}
    {f : Path x y} {g : Path x y'} (p : Path y z) (d : Path x z)
    (h : p.Homotopic (f.symm.trans d)) (hy : y' = y)
    (hg : ∀ t, g t = f t) :
    (p.cast hy rfl).Homotopic (g.symm.trans d) := by
  subst y'
  have : g = f := Path.ext (funext hg)
  subst g
  exact h

variable {u : Fin m → Request R O k} {l : Fin m → ℕ}
    {B : ∀ i, Triv (target R) (u i).c.g (l i)}
    {b : Fin m → Tube R.M (k+1) (k+1)}
    {e : ∀ i, Extension (u i).c (B i) (b i)}

def reduceArcs (d : ArcData u b e) (s : Fin m → Radius) :
    ArcData u (fun i => reduceTube (b i) (s i))
      (fun i => reduceExtension (e i) (s i)) where
  z := d.z
  outgoing := d.outgoing
  patch := d.patch
  small := d.small
  localPath := d.localPath
  δ := d.δ
  localδ := d.localδ
  arc := d.arc
  smooth := d.smooth
  intrinsic := d.intrinsic
  interior := d.interior
  joint := d.joint
  avoid i j t x ht := by rw [unchanged]; exact d.avoid i j t x ht
  path i := (d.path i).cast (unchanged (b i) (s i) _) rfl
  track := d.track
  prescribed i := by
    apply recast _ _ (d.prescribed i)
    intro t
    exact congrArg (fun p => (e i).H (t,p)) (restrict_center (s i) (u i).pole)
  initial i := by
    obtain ⟨w,v,ε,hw,hv,hε,h⟩ := d.initial i
    refine ⟨w,v/(s i).val,ε,hw,div_pos hv (s i).property.1,hε,?_⟩
    intro t ht
    rw [h t ht]
    change _ = (b i).ext (_, (s i).val • ((v/(s i).val*t) • w))
    rw [smul_smul, ← mul_assoc, mul_div_cancel₀ _ (s i).property.1.ne']
    rfl
  U := d.U
  terminal := d.terminal
  separate := d.separate

lemma reduceJoint (s : Fin m → Radius)
    (inj : Function.Injective (fun p : Fin m × Face (k+1) (k+1) => attach (b p.1) p.2)) :
    Function.Injective (fun p : Fin m × Face (k+1) (k+1) =>
      attach (reduceTube (b p.1) (s p.1)) p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hh := inj (a₁ := (i,restrictFace (s i) x)) (a₂ := (j,restrictFace (s j) y)) h
  have hij : i = j := congrArg Prod.fst hh
  subst j
  exact Prod.ext rfl (restrict_inj (s i) (congrArg Prod.snd hh))


open Set
def spine (d : ArcData u b e) (i : Fin m) : Set R.M :=
  range (fun x => attach (b i) (x,center _)) ∪ range (d.path i)

lemma spine_compact (d : ArcData u b e) (i : Fin m) : IsCompact (spine d i) :=
  (isCompact_range ((b i).embedded.continuous.comp
    (continuous_id.prodMk continuous_const))).union (isCompact_range (d.path i).continuous)

lemma spine_separation (d : ArcData u b e)
    (inj : Function.Injective (fun p : Fin m × Face (k+1) (k+1) => attach (b p.1) p.2)) :
    ∃ U : Fin m → Set R.M, (∀ i, IsOpen (U i) ∧ spine d i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have distinct (i j : Fin m) (h : i ≠ j) (x y : Sphere (k+1)) :
      attach (b i) (x,center _) ≠ attach (b j) (y,center _) := by
    intro eq
    exact h (congrArg Prod.fst
      (inj (a₁ := (i,x,center _)) (a₂ := (j,y,center _)) eq))
  have miss (i j : Fin m) (h : i ≠ j) (t : Time) (x : Sphere (k+1)) :
      d.path i t ≠ attach (b j) (x,center _) := by
    rcases t.property.1.eq_or_lt with he|ht
    · have ht' : t = 0 := Subtype.ext he.symm
      rw [ht',Path.source]
      exact distinct i j h _ _
    rw [d.track]
    exact d.avoid i j t.val x ⟨ht,t.property.2⟩
  have hd : Pairwise (fun i j => Disjoint (𝓝ˢ (spine d i)) (𝓝ˢ (spine d j))) := by
    intro i j h
    apply SeparatedNhds.disjoint_nhdsSet
    apply SeparatedNhds.of_isCompact_isCompact (spine_compact d i) (spine_compact d j)
    rw [disjoint_left]
    rintro _ (⟨x,rfl⟩|⟨t,rfl⟩) (⟨y,hy⟩|⟨s,hs⟩)
    · exact distinct j i h.symm y x hy
    · exact miss j i h.symm s x hs
    · exact miss i j h t y hy.symm
    · rw [d.track,d.track] at hs
      exact h.symm (congrArg Prod.fst (d.joint (a₁ := (j,s)) (a₂ := (i,t)) hs))
  exact hd.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (spine d i))


/-- The remaining local construction works in any open neighborhood of
one sphere and its joining path. The extension need not participate in it. -/
structure LocalOpening (d : ArcData u b e) (i : Fin m) (U : Set R.M) where
  s : Radius
  h : Handle R O k
  tube : C(Time × Sphere (k+1),R.M)
  start : ∀ x, tube (0,x) = attach (b i) (x,center _)
  finish : ∀ x, tube (1,x) = opened h x
  track : ∀ t : Time, tube (t,(u i).pole) = d.arc i t.val
  endpoint : d.arc i 1 = cap h 0
  retained : ∀ x : Sphere (k+1), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
    h.disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) =
      attach (reduceTube (b i) s) (x,v)
  diskSmooth : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ h.disk (region k)
  chartSmooth : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ h.chart (box k)
  N : Neighborhood h
  support : N.support ⊆ U

def localStatement : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} (k : ℕ), 3 ≤ k →
    ∀ (R : Representative (2*k+1) A) (O : Set R.M),
    O ⊆ bd R.M → IsClosed (bd R.M \ O) →
    ∀ m (u : Fin m → Request R O k) (j : Fin m → ℕ)
      (D : ∀ i, Triv (target R) (u i).c.g (j i))
      (a : Fin m → Tube R.M (k+1) (k+1))
      (e : ∀ i, Extension (u i).c (D i) (a i))
      (d : ArcData u a e) (i : Fin m) (U : Set R.M),
      IsOpen U → spine d i ⊆ U → Nonempty (LocalOpening d i U)

theorem simultaneous (build : localStatement) : tubesStatement := by
  intro X A k hk R O Z ho hc hz m u j D a e inj
  obtain ⟨d⟩ := OpenCoreArcs.realization k hk R O Z ho hc hz m u j D a e inj
  obtain ⟨U,hu,hd⟩ := spine_separation d inj
  let w := fun i => (build k hk R O ho hc m u j D a e d i (U i) (hu i).1 (hu i).2).some
  let s := fun i => (w i).s
  refine ⟨fun i => reduceTube (a i) (s i),fun i => reduceExtension (e i) (s i),
    reduceJoint s inj,⟨reduceArcs d s,fun i => (w i).h,fun i => (w i).tube,?_,
      fun i => (w i).finish,fun i => (w i).track,fun i => (w i).endpoint,
      fun i => (w i).retained,fun i => (w i).diskSmooth,fun i => (w i).chartSmooth,
      fun i => (w i).N,fun i l h => (hd h).mono (w i).support (w l).support⟩⟩
  intro i x
  exact ((w i).start x).trans (unchanged (a i) (s i) x).symm


namespace Collar
open Metric
def wide (k : ℕ) (δ : ℝ) : Set (Coord k) :=
  closedBall 0 1 ×ˢ closedBall 0 (1+δ)

def band (k : ℕ) (s δ : ℝ) : Set (Coord k) :=
  ball 0 s ×ˢ ball 0 (1+δ)

def ray (δ : ℝ) (z : Time × Wall k) : Coord k :=
  (z.2.1.val,(1+δ*z.1.val) • z.2.2.val)

variable {δ : ℝ}

lemma ray_norm (hd : 0 < δ) (z : Time × Wall k) :
    ‖(ray δ z).2‖ = 1+δ*z.1.val := by
  change ‖(1+δ*z.1.val) • z.2.2.val‖ = _
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by have := z.1.property.1; positivity),
    mem_sphere_zero_iff_norm.mp z.2.2.property,mul_one]

lemma ray_mem (hd : 0 < δ) (z : Time × Wall k) : ray δ z ∈ wide k δ := by
  refine ⟨z.2.1.property,?_⟩
  rw [mem_closedBall,dist_zero_right,ray_norm hd]
  exact add_le_add_right (mul_le_of_le_one_right hd.le z.1.property.2) _

lemma ray_inj (hd : 0 < δ) : Function.Injective (ray (k := k) δ) := by
  rintro ⟨t,x,y⟩ ⟨u,a,b⟩ h
  have he := congrArg (fun z : Coord k => ‖z.2‖) h
  change ‖(ray δ (t,x,y)).2‖ = ‖(ray δ (u,a,b)).2‖ at he
  rw [ray_norm hd,ray_norm hd] at he
  have ht : t = u := Subtype.ext (mul_left_cancel₀ hd.ne' (add_left_cancel he))
  subst u
  have hp : 0 < 1+δ*t.val := by have := t.property.1; positivity
  exact Prod.ext rfl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (smul_right_injective (E (k+1)) hp.ne' (congrArg Prod.snd h))))

lemma wide_union (hd : 0 < δ) :
    wide k δ ⊆ range (pos (k := k)) ∪ range (ray (k := k) δ) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change y ∈ closedBall (0 : E (k+1)) (1+δ) at hy
  rw [mem_closedBall,dist_zero_right] at hy
  by_cases h : ‖y‖ ≤ 1
  · exact Or.inl ⟨(⟨x,hx⟩,⟨y,mem_closedBall_zero_iff.mpr h⟩),rfl⟩
  have hp : 0 < ‖y‖ := by linarith
  let t : Time := ⟨(‖y‖-1)/δ,div_nonneg (by linarith) hd.le,
    (div_le_one hd).mpr (by linarith)⟩
  have ht : 1+δ*t.val = ‖y‖ := by
    dsimp [t]
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  refine Or.inr ⟨(t,⟨x,hx⟩,⟨‖y‖⁻¹ • y,mem_sphere_zero_iff_norm.mpr ?_⟩),?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · exact Prod.ext rfl (show (1+δ*t.val) • (‖y‖⁻¹ • y) = y by
      rw [ht,smul_smul,mul_inv_cancel₀ hp.ne',one_smul])


lemma pos_mem (hd : 0 < δ) (p : Block k) : pos p ∈ wide k δ :=
  ⟨p.1.property,closedBall_subset_closedBall (le_add_of_nonneg_right hd.le) p.2.property⟩

/-- A longer embedding in the normal direction supplies the entire wall,
including its intersection condition with the original block. -/
def outside (h : Handle R O k) (P : Coord k → R.M) (V : Set R.M)
    {r s : ℝ} (hd : 0 < δ) (small : 0 < r ∧ r < s ∧ s < 1)
    (cont : ContinuousOn P (wide k δ)) (inj : InjOn P (wide k δ))
    (agree : ∀ p, P (pos p) = blockMap h p)
    (op : IsOpen (P '' band k s δ))
    (endPart : ∀ p ∈ wide k δ, r ≤ ‖p.1‖ → P p ∈ V)
    (caps : ∀ x : Disk k, cap h x.val ∈ V)
    (off : Disjoint (bd R.M) (P '' band k s δ)) :
    Outside h (P '' band k s δ) V where
  r := r
  s := s
  small := small
  a := ⟨P ∘ ray δ, cont.comp_continuous (by unfold ray; fun_prop) (ray_mem hd)⟩
  start x := by
    change P (ray δ (0,x)) = _
    rw [show ray δ (0,x) = pos (wall k x) by
      exact Prod.ext rfl (show (1+δ*(0:ℝ)) • x.2.val = x.2.val by simp)]
    exact agree _
  inj := fun x y e => ray_inj hd (inj (ray_mem hd x) (ray_mem hd y) e)
  only t x y e := by
    have eq := inj (ray_mem hd (t,x)) (pos_mem hd y) (e.trans (agree y).symm)
    have hn := ray_norm hd (t,x)
    rw [eq] at hn
    have hy := mem_closedBall_zero_iff.mp y.2.property
    change ‖y.2.val‖ = 1+δ*t.val at hn
    exact Subtype.ext (le_antisymm (le_of_mul_le_mul_left (by change δ*t.val ≤ δ*0; rw [mul_zero]; linarith) hd)
      t.property.1)
  openedSet := op
  cover := by
    rintro _ ⟨p,⟨hx,hy⟩,rfl⟩
    have hw : p ∈ wide k δ :=
      ⟨ball_subset_closedBall (ball_subset_ball small.2.2.le hx),ball_subset_closedBall hy⟩
    rcases wide_union hd hw with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact Or.inl ⟨x,(agree x).symm⟩
    · exact Or.inr ⟨x,rfl⟩
  inner p hp := ⟨pos p,⟨mem_ball_zero_iff.mpr hp,
    closedBall_subset_ball (lt_add_of_pos_right _ hd) p.2.property⟩,agree p⟩
  band t ht x hx := by
    refine ⟨ray δ (t,x),⟨mem_ball_zero_iff.mpr hx,?_⟩,rfl⟩
    rw [mem_ball,dist_zero_right,ray_norm hd]
    exact add_lt_add_right (mul_lt_of_lt_one_right hd
      (lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he)))) _
  annulus p hp := (agree p) ▸ endPart _ (pos_mem hd p) hp
  outer t x hx := endPart _ (ray_mem hd (t,x)) (small.2.1.le.trans hx)
  caps := caps
  protect x := by
    have hx := mem_closedBall_zero_iff.mp x.property
    have hm : (0,x.val,(0 : E k)) ∈ box k :=
      ⟨le_rfl,by norm_num,by dsimp; linarith,by simp⟩
    exact disjoint_left.mp off ((h.boundary _ hm).1.mpr rfl)


theorem neighborhood (h : Handle R O k) (P : Coord k → R.M) {V W U : Set R.M}
    (chart : EndChart R O V W k) (round : ∀ p ∈ box k, h.chart p ∈ V)
    {r s : ℝ} (hd : 0 < δ) (small : 0 < r ∧ r < s ∧ s < 1)
    (cont : ContinuousOn P (wide k δ)) (inj : InjOn P (wide k δ))
    (agree : ∀ p, P (pos p) = blockMap h p)
    (op : IsOpen (P '' band k s δ))
    (endPart : ∀ p ∈ wide k δ, r ≤ ‖p.1‖ → P p ∈ V)
    (caps : ∀ x : Disk k, cap h x.val ∈ V)
    (off : Disjoint (bd R.M) (P '' band k s δ))
    (avoid : ∀ p ∈ box k, h.chart p ∉ P '' band k s δ)
    (safe : Disjoint (bd R.M \ O) U)
    (inP : P '' wide k δ ⊆ U) (inQ : range chart.q ⊆ U) :
    ∃ N : Neighborhood h, N.support ⊆ U := by
  haveI : CompactSpace chart.S := isCompact_iff_compactSpace.mp chart.compact
  have cp : IsCompact (P '' wide k δ) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn cont
  have cq := isCompact_range chart.q.continuous
  let S := P '' wide k δ ∪ range chart.q
  have sub : S ⊆ U := union_subset inP inQ
  refine ⟨⟨S,(cp.union cq).isClosed,safe.mono_right sub,?_,V,W,chart,
    chart.cover.trans subset_union_right,round,P '' band k s δ,
    outside h P V hd small cont inj agree op endPart caps off,?_,off,avoid⟩,sub⟩
  · rintro _ ⟨p,rfl⟩
    exact Or.inl ⟨pos p,pos_mem hd p,agree p⟩
  · rintro _ ⟨p,⟨hx,hy⟩,rfl⟩
    exact Or.inl ⟨p,⟨ball_subset_closedBall (ball_subset_ball small.2.2.le hx),
      ball_subset_closedBall hy⟩,rfl⟩

end Collar

namespace North

def point (y : E k) : E (k+1) :=
  WithLp.toLp 2 (Fin.cons ((1-4*‖y‖^2)/(1+4*‖y‖^2))
    (fun i => 4*y i/(1+4*‖y‖^2)))

lemma point_mem (y : E k) : point y ∈ Metric.sphere (0 : E (k+1)) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp only [point,PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,div_pow,mul_pow,
    ← Finset.sum_div,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  have h : 0 < 1 + 4*‖y‖^2 := by positivity
  field_simp
  ring

def coord (x : Sphere (k+1)) := ((2 * (1+x.val 0))⁻¹ : ℝ) • polar x

lemma coord_sq (x : Sphere (k+1)) (hx : 0 ≤ x.val 0) :
    4 * ‖coord x‖^2 = (1-x.val 0)/(1+x.val 0) := by
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,one_pow,Fin.sum_univ_succ] at h
  have hp : ‖polar x‖^2 = 1-x.val 0^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact eq_sub_of_add_eq' h.symm
  rw [coord,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hp]
  field_simp
  ring

lemma coord_bound (x : Sphere (k+1)) (hx : 0 ≤ x.val 0) : ‖coord x‖ ≤ 1/2 := by
  have h : 4 * ‖coord x‖^2 ≤ 1 := by
    rw [coord_sq x hx,div_le_one (by positivity)]
    linarith
  nlinarith

lemma inverse (x : Sphere (k+1)) (hx : 0 ≤ x.val 0) : point (coord x) = x.val := by
  have hd : 1+4*‖coord x‖^2 = 2/(1+x.val 0) := by
    rw [coord_sq x hx]
    field_simp
    ring
  ext i
  cases i using Fin.cases with
  | zero =>
    change (point (coord x)) 0 = _
    simp only [point,PiLp.toLp_apply,Fin.cons_zero,coord_sq x hx]
    field_simp
    ring
  | succ i =>
    simp only [point,PiLp.toLp_apply,Fin.cons_succ,hd]
    change 4*((2*(1+x.val 0))⁻¹ * x.val i.succ) / (2/(1+x.val 0)) = _
    field_simp
    ring

lemma retained (a : Tube R.M (k+1) (k+1)) (h : Handle R O k)
    (agree : ∀ y : E k, ‖y‖ ≤ 1/2 → ∀ v : Disk (k+1),
      h.disk (y,v.val) = a.ext (point y,v.val)) (x : Sphere (k+1)) (hx : 0 ≤ x.val 0)
    (v : Disk (k+1)) : h.disk (coord x,v.val) = attach a (x,v) := by
  rw [agree _ (coord_bound x hx),inverse x hx]
  rfl

end North

lemma spine_safe (d : ArcData u b e) (i : Fin m) :
    Disjoint (bd R.M \ O) (spine d i) := by
  have inside (x : Sphere (k+1)) : attach (b i) (x,center _) ∉ bd R.M :=
    (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp ((b i).inside (x,center _))
  rw [disjoint_left]
  rintro _ ⟨hb,ho⟩ (⟨x,rfl⟩|⟨t,rfl⟩)
  · exact inside x hb
  rcases t.property.1.eq_or_lt with ht|ht
  · have he : t = 0 := Subtype.ext ht.symm
    rw [he,Path.source] at hb
    exact inside _ hb
  rcases t.property.2.eq_or_lt with he|he
  · have he' : t = 1 := Subtype.ext he
    rw [he',Path.target] at ho
    exact ho (d.outgoing i)
  rw [d.track] at hb
  exact d.interior i _ ⟨ht,he⟩ hb


namespace Collapse
open scoped Classical

/-- Keep a map on a closed region and fill its complement in an absolute
extensor. Only the prescribed values meeting the complement must land there. -/
lemma fill {Y Z : Type} [TopologicalSpace Y] [NormalSpace Y] [TopologicalSpace Z]
    {D L : Set Y} (hd : IsClosed D) (hl : IsClosed L) (cover : D ∪ L = univ)
    (f : Y → Z) (hf : ContinuousOn f D)
    (W : Set Z) [TietzeExtension.{0,0} W] (hw : MapsTo f (D ∩ L) W) :
    ∃ g : C(Y,Z), EqOn g f D := by
  let a : C(↥(D ∩ L),W) :=
    ⟨fun x => ⟨f x.val,hw x.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_left)).subtype_mk _⟩
  obtain ⟨b,hb⟩ := a.exists_restrict_eq (hd.inter hl)
  let g := fun x => if x ∈ D then f x else (b x).val
  have eg : EqOn g f D := fun _ hx => if_pos hx
  have el : EqOn g (fun x => (b x).val) L := by
    intro x hx
    by_cases h : x ∈ D
    · exact (eg h).trans (congrArg Subtype.val
        (DFunLike.congr_fun hb (⟨x,h,hx⟩ : ↥(D ∩ L)))).symm
    · exact if_neg h
  have cg : ContinuousOn g (D ∪ L) :=
    (hf.congr eg).union_of_isClosed (b.continuous.subtype_val.continuousOn.congr el) hd hl
  rw [cover,continuousOn_univ] at cg
  exact ⟨⟨g,cg⟩,eg⟩

lemma polar_identity (x : Sphere (k+1)) : x.val 0 ^ 2 + ‖polar x‖ ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,one_pow,Fin.sum_univ_succ] at h
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h.symm

lemma polar_le (x : Sphere (k+1)) : ‖polar x‖ ≤ 1 := by
  nlinarith [polar_identity x,sq_nonneg (x.val 0)]

lemma polar_equator (x : Sphere (k+1)) (hx : x.val 0 = 0) : ‖polar x‖ = 1 := by
  nlinarith [polar_identity x,norm_nonneg (polar x)]

lemma polar_pole (x : Sphere (k+1)) (hx : south x) : polar x = 0 := by
  unfold south at hx
  rw [← norm_eq_zero]
  nlinarith [polar_identity x]

lemma polar_cont : Continuous (polar (k := k)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val

lemma height_cont : Continuous (fun x : Sphere (k+1) => x.val 0) :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

lemma axis_cont (h : Handle R O k) :
    ContinuousOn (fun y => h.disk (y,0)) (Metric.closedBall (0 : E k) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.smooth.2.1.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk
    (fun y : Disk k => (show (y.val,(0 : E (k+1))) ∈ region k from
      ⟨y.property,Metric.mem_closedBall_self zero_le_one⟩)))

lemma equator (h : Handle R O k) (y : E k) (hy : ‖y‖ = 1) :
    h.disk (y,0) = cap h y := by
  obtain ⟨r,_,hr,hs⟩ := h.standard
  let p : Block k := (⟨y,mem_closedBall_zero_iff.mpr hy.le⟩,center _)
  have he : roundAt p = (0,y,0) := by
    norm_num [roundAt,p,CoreSpec.center,hy]
    <;> ext i <;> simp
  exact (hs p (hr.trans_eq hy.symm)).trans (congrArg h.chart he)

lemma opened_cont (h : Handle R O k) : Continuous (opened h) := by
  have cd : Continuous (fun x => h.disk (polar x,0)) :=
    (axis_cont h).comp_continuous polar_cont (fun x => mem_closedBall_zero_iff.mpr (polar_le x))
  have cc : Continuous (fun x => cap h (polar x)) := by
    have hm : ∀ x : Sphere (k+1), ((0:ℝ),polar x,(0 : E k)) ∈ box k := by
      intro x
      exact ⟨le_rfl,by norm_num,(polar_le x).trans_lt (by norm_num),by simp⟩
    exact h.coordinates.2.1.continuous.comp
      ((continuous_const.prodMk (polar_cont.prodMk continuous_const)).subtype_mk hm)
  exact cd.if_le cc continuous_const height_cont
    (fun x hx => equator h _ (polar_equator x hx.symm))


abbrev Cylinder (k : ℕ) := Time × Sphere (k+1)

/-- On the upper half, interpolate from stereographic coordinates of radius
one half to the orthogonal projection used by the opened sphere. -/
def slide (z : Cylinder k) : E k :=
  ((1-z.1.val)/(2*(1+max 0 (z.2.val 0))) + z.1.val) • polar z.2

lemma slide_cont : Continuous (slide (k := k)) := by
  have h := (height_cont (k := k)).comp (continuous_snd (X := Time))
  unfold slide
  exact (((continuous_const.sub continuous_fst.subtype_val).div
    (continuous_const.mul (continuous_const.add (continuous_const.max h)))
    (fun x => by dsimp; positivity)).add continuous_fst.subtype_val).smul
      (polar_cont.comp continuous_snd)

lemma slide_zero (x : Sphere (k+1)) (hx : 0 ≤ x.val 0) :
    slide (0,x) = North.coord x := by
  simp [slide,North.coord,max_eq_right hx,one_div]

lemma slide_one (x : Sphere (k+1)) : slide (1,x) = polar x := by simp [slide]

def innerPart (k : ℕ) : Set (Cylinder k) :=
  {z | 0 ≤ z.2.val 0} ∩ {z | ‖slide z‖ ≤ 1/2}

def outerPart (k : ℕ) : Set (Cylinder k) :=
  {z | z.2.val 0 ≤ 0} ∪ {z | 1/2 ≤ ‖slide z‖}

lemma inner_closed : IsClosed (innerPart k) :=
  (isClosed_le continuous_const (height_cont.comp continuous_snd)).inter
    (isClosed_le slide_cont.norm continuous_const)

lemma outer_closed : IsClosed (outerPart k) :=
  (isClosed_le (height_cont.comp continuous_snd) continuous_const).union
    (isClosed_le continuous_const slide_cont.norm)

lemma parts : innerPart k ∪ outerPart k = univ := by
  apply eq_univ_of_forall
  intro z
  rcases le_total (z.2.val 0) 0 with h|h
  · exact Or.inr (Or.inl h)
  rcases le_total ‖slide z‖ (1/2) with g|g
  · exact Or.inl ⟨h,g⟩
  · exact Or.inr (Or.inr g)

lemma seam {z : Cylinder k} (hi : z ∈ innerPart k) (ho : z ∈ outerPart k) :
    ‖slide z‖ = 1/2 := by
  apply le_antisymm hi.2
  rcases ho with he|he
  · have hz : z.2.val 0 = 0 := le_antisymm he hi.1
    rw [slide,norm_smul,Real.norm_eq_abs,polar_equator _ hz,hz,max_self,mul_one]
    exact le_trans (by linarith [z.1.property.1]) (le_abs_self _)
  exact he

lemma outer_start {x : Sphere (k+1)} (h : (0,x) ∈ outerPart k) : x.val 0 ≤ 0 := by
  rcases h with h|h
  · exact h
  by_contra! hx
  change (1:ℝ)/2 ≤ ‖slide (0,x)‖ at h
  rw [slide_zero x hx.le] at h
  have h' := North.coord_sq x hx.le
  have hl : (1-x.val 0)/(1+x.val 0) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith


/-- Extend four compatible pieces. Imposing the line over the pole as
part of the closed data preserves its parametrization exactly. -/
lemma fill_cylinder {Y : Type} [TopologicalSpace Y] (W : Set Y)
    [TietzeExtension.{0,0} W] (p : Sphere (k+1)) (hp : south p)
    (a b : Sphere (k+1) → Y) (c : Time → Y) (f : Cylinder k → Y)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (cf : ContinuousOn f (innerPart k))
    (ha : c 0 = a p) (hb : c 1 = b p)
    (fa : ∀ x, (0,x) ∈ innerPart k → f (0,x) = a x)
    (fb : ∀ x, (1,x) ∈ innerPart k → f (1,x) = b x)
    (wa : ∀ x, (0,x) ∈ outerPart k → a x ∈ W)
    (wb : ∀ x, (1,x) ∈ outerPart k → b x ∈ W)
    (wc : ∀ t, c t ∈ W)
    (wf : ∀ z ∈ innerPart k, z ∈ outerPart k → f z ∈ W) :
    ∃ H : C(Cylinder k,Y), (∀ x, H (0,x) = a x) ∧ (∀ x, H (1,x) = b x) ∧
      ∀ t, H (t,p) = c t := by
  let A : Set (Cylinder k) := {z | z.1 = 0}
  let B : Set (Cylinder k) := {z | z.1 = 1}
  let C : Set (Cylinder k) := {z | z.2 = p}
  have hA : IsClosed A := isClosed_eq continuous_fst continuous_const
  have hB : IsClosed B := isClosed_eq continuous_fst continuous_const
  have hC : IsClosed C := isClosed_eq continuous_snd continuous_const
  let F : Cylinder k → Y := fun z =>
    if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else if z.2 = p then c z.1 else f z
  have eA (x) : F (0,x) = a x := by simp [F]
  have eB (x) : F (1,x) = b x := by simp [F]
  have eC (t) : F (t,p) = c t := by
    by_cases h : t = 0
    · subst t; exact (eA p).trans ha.symm
    by_cases h' : t = 1
    · subst t; exact (eB p).trans hb.symm
    simp [F,h,h']
  have eF : EqOn F f (innerPart k) := by
    rintro ⟨t,x⟩ hx
    by_cases h : t = 0
    · subst t; exact (eA x).trans (fa x hx).symm
    by_cases h' : t = 1
    · subst t; exact (eB x).trans (fb x hx).symm
    have hn : x ≠ p := by
      rintro rfl
      have ht : 0 ≤ x.val 0 := hx.1
      unfold south at hp
      linarith
    simp [F,h,h',hn]
  have cA : ContinuousOn F A := by
    apply (ca.comp continuous_snd).continuousOn.congr
    rintro ⟨t,x⟩ (ht : t = 0)
    subst t; exact eA x
  have cB : ContinuousOn F B := by
    apply (cb.comp continuous_snd).continuousOn.congr
    rintro ⟨t,x⟩ (ht : t = 1)
    subst t; exact eB x
  have cC : ContinuousOn F C := by
    apply (cc.comp continuous_fst).continuousOn.congr
    rintro ⟨t,x⟩ (hx : x = p)
    subst x; exact eC t
  have cD := (((cA.union_of_isClosed cB hA hB).union_of_isClosed cC
    (hA.union hB) hC).union_of_isClosed (cf.congr eF) ((hA.union hB).union hC) inner_closed)
  have cover : (A ∪ B ∪ C ∪ innerPart k) ∪ outerPart k = univ := by
    rw [union_assoc,parts,union_univ]
  have hw : MapsTo F ((A ∪ B ∪ C ∪ innerPart k) ∩ outerPart k) W := by
    rintro ⟨t,x⟩ ⟨(((h|h)|h)|h),ho⟩
    · change t = 0 at h
      subst t; rw [eA]; exact wa x ho
    · change t = 1 at h
      subst t; rw [eB]; exact wb x ho
    · change x = p at h
      subst x; rw [eC]; exact wc t
    · rw [eF h]; exact wf _ h ho
  obtain ⟨H,hH⟩ := fill (((hA.union hB).union hC).union inner_closed)
    outer_closed cover F cD W hw
  exact ⟨H,fun x => (hH (show (0,x) ∈ _ from Or.inl (Or.inl (Or.inl rfl)))).trans (eA x),
    fun x => (hH (show (1,x) ∈ _ from Or.inl (Or.inl (Or.inr rfl)))).trans (eB x),
    fun t => (hH (show (t,p) ∈ _ from Or.inl (Or.inr rfl))).trans (eC t)⟩


/-- A coordinate neighborhood of the southern disk and joining arc can
also contain the annulus and end cap. No specific meridian parametrization
of the annulus is needed for the homotopy. -/
structure Patch (a : Tube R.M (k+1) (k+1)) (h : Handle R O k) (c : Time → R.M) where
  W : Set R.M
  extend : TietzeExtension.{0,0} W
  southDisk : ∀ x : Sphere (k+1), x.val 0 ≤ 0 → attach a (x,CoreSpec.center _) ∈ W
  annulus : ∀ y : E k, 1/2 ≤ ‖y‖ → ‖y‖ ≤ 1 → h.disk (y,0) ∈ W
  endDisk : ∀ y : E k, ‖y‖ ≤ 1 → cap h y ∈ W
  path : ∀ t, c t ∈ W

theorem collapse (a : Tube R.M (k+1) (k+1)) (h : Handle R O k)
    (p : Sphere (k+1)) (hp : south p) (c : Time → R.M) (cc : Continuous c)
    (start : c 0 = attach a (p,CoreSpec.center _)) (finish : c 1 = cap h 0)
    (retain : ∀ x : Sphere (k+1), 0 ≤ x.val 0 →
      h.disk (North.coord x,0) = attach a (x,CoreSpec.center _))
    (P : Patch a h c) :
    ∃ H : C(Cylinder k,R.M), (∀ x, H (0,x) = attach a (x,CoreSpec.center _)) ∧
      (∀ x, H (1,x) = opened h x) ∧ ∀ t, H (t,p) = c t := by
  haveI := P.extend
  refine fill_cylinder P.W p hp _ _ c (fun z => h.disk (slide z,0))
    (a.embedded.continuous.comp (continuous_id.prodMk continuous_const))
    (opened_cont h) cc ?_ start ?_ ?_ ?_ ?_ ?_ P.path ?_
  · exact (axis_cont h).comp slide_cont.continuousOn (fun z hz =>
      mem_closedBall_zero_iff.mpr (le_trans hz.2 (by norm_num)))
  · rw [opened,if_neg (show ¬0 ≤ p.val 0 by unfold south at hp; linarith),
      polar_pole p hp,finish]
  · intro x hx
    have hh : 0 ≤ x.val 0 := hx.1
    rw [slide_zero x hh,retain x hh]
  · intro x hx
    rw [slide_one,opened,if_pos (show 0 ≤ x.val 0 from hx.1)]
  · exact fun x hx => P.southDisk x (outer_start hx)
  · intro x hx
    unfold opened
    split
    · rename_i h0
      apply P.annulus _ _ (polar_le _)
      rcases hx with hx|hx
      · have he : x.val 0 = 0 := le_antisymm hx h0
        rw [polar_equator _ he]
        norm_num
      · change 1/2 ≤ ‖slide (1,x)‖ at hx
        rwa [slide_one] at hx
    · exact P.endDisk _ (polar_le _)
  · intro z hi ho
    exact P.annulus _ (seam hi ho).ge ((seam hi ho).le.trans (by norm_num))

theorem local_of_patch (d : ArcData u b e) (i : Fin m) (U : Set R.M)
    (s : Radius) (h : Handle R O k)
    (endpt : d.z i = cap h 0)
    (agree : ∀ y : E k, ‖y‖ ≤ 1/2 → ∀ v : Disk (k+1),
      h.disk (y,v.val) = (reduceTube (b i) s).ext (North.point y,v.val))
    (diskSmooth : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ h.disk (region k))
    (chartSmooth : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ h.chart (box k))
    (N : Neighborhood h) (sub : N.support ⊆ U)
    (P : Patch (b i) h (d.path i)) : Nonempty (LocalOpening d i U) := by
  have retain := North.retained (reduceTube (b i) s) h agree
  obtain ⟨H,h0,h1,ht⟩ := collapse (b i) h (u i).pole (u i).mark (d.path i)
    (d.path i).continuous (d.path i).source ((d.path i).target.trans endpt)
    (fun x hx => (retain x hx (CoreSpec.center _)).trans (unchanged (b i) s x)) P
  exact ⟨⟨s,h,H,h0,h1,fun t => (ht t).trans (d.track i t),
    (d.track i 1).symm.trans ((d.path i).target.trans endpt),
    retain,diskSmooth,chartSmooth,N,sub⟩⟩


section Union
variable {Y Z : Type} [TopologicalSpace Y] [NormalSpace Y] [TopologicalSpace Z]

lemma extend_into {K : Set Z} [TietzeExtension.{0,0} K] {D : Set Y}
    (hd : IsClosed D) {f : Y → Z} (cf : ContinuousOn f D) (hm : MapsTo f D K) :
    ∃ g : C(Y,Z), EqOn g f D ∧ ∀ x, g x ∈ K := by
  let a : C(D,K) := ⟨fun x => ⟨f x.val,hm x.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp cf).subtype_mk _⟩
  obtain ⟨b,hb⟩ := a.exists_restrict_eq hd
  exact ⟨⟨fun x => (b x).val,b.continuous.subtype_val⟩,
    fun x hx => congrArg Subtype.val (DFunLike.congr_fun hb (⟨x,hx⟩ : D)),
    fun x => (b x).property⟩

lemma extend_side {K : Set Z} [TietzeExtension.{0,0} K] {D T : Set Y}
    (hd : IsClosed D) (ht : IsClosed T)
    {f : Y → Z} (cf : ContinuousOn f D) (hm : MapsTo f D K)
    {g : C(Y,Z)} (hg : ∀ x, g x ∈ K) (eq : EqOn g f (D ∩ T)) :
    ∃ b : C(Y,Z), EqOn b f D ∧ EqOn b g T ∧ ∀ x, b x ∈ K := by
  let u : Y → Z := fun x => if x ∈ D then f x else g x
  have e : EqOn u f D := fun _ hx => if_pos hx
  have e' : EqOn u g T := by
    intro x hx
    by_cases h : x ∈ D
    · exact (e h).trans (eq ⟨h,hx⟩).symm
    · exact if_neg h
  have h := (cf.congr e).union_of_isClosed (g.continuous.continuousOn.congr e') hd ht
  have mem : MapsTo u (D ∪ T) K := by
    rintro x (hx|hx)
    · rw [e hx]; exact hm hx
    · rw [e' hx]; exact hg x
  obtain ⟨b,hb,hk⟩ := extend_into (hd.union ht) h mem
  exact ⟨b,fun _ hx => (hb (Or.inl hx)).trans (e hx),
    fun _ hx => (hb (Or.inr hx)).trans (e' hx),hk⟩

/-- Glue two absolute extensors along a closed common absolute extensor.
The sign of a scalar extension chooses the side. Both side extensions
are prescribed on its zero set. -/
lemma union_extension {K L : Set Z} [TietzeExtension.{0,0} K]
    [TietzeExtension.{0,0} L] [TietzeExtension.{0,0} ↥(K ∩ L)]
    [Nonempty Z] (s : C(Z,ℝ)) (hk : ∀ z ∈ K ∪ L, s z ≤ 0 → z ∈ K)
    (hl : ∀ z ∈ K ∪ L, 0 ≤ s z → z ∈ L) : TietzeExtension.{0,0} ↥(K ∪ L) := by
  constructor
  intro Y _ _ D hd f
  let a : C(D,Z) := ⟨fun x => (f x).val,f.continuous.subtype_val⟩
  obtain ⟨t,ht⟩ := (s.comp a).exists_restrict_eq hd
  let v : Y → Z := fun x => if h : x ∈ D then a ⟨x,h⟩ else Classical.arbitrary Z
  have ev (x : D) : v x = a x := dif_pos x.property
  have cv : ContinuousOn v D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact a.continuous.congr (fun x => (ev x).symm)
  have hv {x} (hx : x ∈ D) : v x ∈ K ∪ L := by
    rw [show v x = a ⟨x,hx⟩ from ev ⟨x,hx⟩]
    exact (f ⟨x,hx⟩).property
  have et {x} (hx : x ∈ D) : t x = s (v x) := by
    rw [show v x = a ⟨x,hx⟩ from ev ⟨x,hx⟩]
    exact DFunLike.congr_fun ht ⟨x,hx⟩
  let T := {x | t x = 0}
  let A := {x | t x ≤ 0}
  let B := {x | 0 ≤ t x}
  have hT : IsClosed T := isClosed_eq t.continuous continuous_const
  have hA : IsClosed A := isClosed_le t.continuous continuous_const
  have hB : IsClosed B := isClosed_le continuous_const t.continuous
  have ma : MapsTo v (D ∩ A) K := fun x hx =>
    hk _ (hv hx.1) (by rw [← et hx.1]; exact hx.2)
  have mb : MapsTo v (D ∩ B) L := fun x hx =>
    hl _ (hv hx.1) (by rw [← et hx.1]; exact hx.2)
  have mt : MapsTo v (D ∩ T) (K ∩ L) := by
    rintro x ⟨hx,(h : t x = 0)⟩
    exact ⟨ma ⟨hx,h.le⟩,mb ⟨hx,h.ge⟩⟩
  obtain ⟨g,eg,mg⟩ := extend_into (hd.inter hT) (cv.mono inter_subset_left) mt
  obtain ⟨l,el,lt',ml⟩ := extend_side (hd.inter hA) hT (cv.mono inter_subset_left)
    ma (g := g) (fun x => (mg x).1) (fun _ hx => eg ⟨hx.1.1,hx.2⟩)
  obtain ⟨r,er,rt,mr⟩ := extend_side (hd.inter hB) hT (cv.mono inter_subset_left)
    mb (g := g) (fun x => (mg x).2) (fun _ hx => eg ⟨hx.1.1,hx.2⟩)
  let F := fun x => if t x ≤ 0 then l x else r x
  have cF : Continuous F := l.continuous.if_le r.continuous t.continuous continuous_const
    (fun x h => (lt' h).trans (rt h).symm)
  have mF (x) : F x ∈ K ∪ L := by
    unfold F; split
    · exact Or.inl (ml x)
    · exact Or.inr (mr x)
  refine ⟨⟨fun x => ⟨F x,mF x⟩,cF.subtype_mk _⟩,?_⟩
  ext1 x
  apply Subtype.ext
  change F x.val = a x
  rw [← ev x]
  unfold F
  split
  · rename_i h; exact el ⟨x.property,h⟩
  · rename_i h; exact er ⟨x.property,(le_of_not_ge h)⟩
end Union


lemma union_compact {Z : Type} [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z]
    {K L : Set Z} [TietzeExtension.{0,0} K] [TietzeExtension.{0,0} L]
    [TietzeExtension.{0,0} ↥(K ∩ L)] (hk : IsCompact K) (hl : IsCompact L)
    (kn : K.Nonempty) (ln : L.Nonempty) : TietzeExtension.{0,0} ↥(K ∪ L) := by
  letI : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  letI : Nonempty Z := ⟨kn.choose⟩
  let s : C(Z,ℝ) := ⟨fun x => Metric.infDist x K - Metric.infDist x L,
    (Metric.continuous_infDist_pt K).sub (Metric.continuous_infDist_pt L)⟩
  apply union_extension s
  · rintro x (hx|hx) he
    · exact hx
    change Metric.infDist x K - Metric.infDist x L ≤ 0 at he
    rw [Metric.infDist_zero_of_mem hx,sub_zero] at he
    exact (hk.isClosed.mem_iff_infDist_zero kn).mpr (le_antisymm he Metric.infDist_nonneg)
  · rintro x (hx|hx) he
    · change 0 ≤ Metric.infDist x K - Metric.infDist x L at he
      rw [Metric.infDist_zero_of_mem hx,sub_nonneg] at he
      exact (hl.isClosed.mem_iff_infDist_zero ln).mpr (le_antisymm he Metric.infDist_nonneg)
    · exact hx

lemma range_extension {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TietzeExtension.{0,0} Y] {f : Y → Z} (h : Topology.IsEmbedding f) :
    TietzeExtension.{0,0} ↥(range f) :=
  .of_homeo h.toHomeomorph.symm

lemma disk_extension (k : ℕ) : TietzeExtension.{0,0} (Disk k) :=
  Set.instTietzeExtensionUnitClosedBall (𝕜 := ℝ)

def lower (k : ℕ) : C(Disk k,Sphere (k+1)) where
  toFun y := ⟨WithLp.toLp 2 (Fin.cons (-Real.sqrt (1-‖y.val‖^2)) (fun i => y.val i)),by
    have h := mem_closedBall_zero_iff.mp y.property
    have hh : 0 ≤ 1-‖y.val‖^2 := by nlinarith [norm_nonneg y.val]
    rw [Metric.mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,neg_sq,Real.sq_sqrt hh]
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      fun_prop
    | succ i =>
      exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

lemma lower_polar (y : Disk k) : polar (lower k y) = y.val := by
  ext i
  simp [polar,lower]

lemma lower_surj (x : Sphere (k+1)) (hx : x.val 0 ≤ 0) :
    ∃ y, lower k y = x := by
  let y : Disk k := ⟨polar x,mem_closedBall_zero_iff.mpr (polar_le x)⟩
  refine ⟨y,Subtype.ext ?_⟩
  ext i
  cases i using Fin.cases with
  | zero =>
    change -Real.sqrt (1-‖polar x‖^2) = x.val 0
    rw [show 1-‖polar x‖^2 = x.val 0^2 by linarith [polar_identity x],
      Real.sqrt_sq_eq_abs,abs_of_nonpos hx,neg_neg]
  | succ i => exact congrArg (fun u : E k => u i) (lower_polar y)

def southMap (a : Tube R.M (k+1) (k+1)) : C(Disk k,R.M) :=
  ⟨fun y => attach a (lower k y,CoreSpec.center _),
    a.embedded.continuous.comp ((lower k).continuous.prodMk continuous_const)⟩

lemma south_embedding (a : Tube R.M (k+1) (k+1)) :
    Topology.IsEmbedding (southMap a) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply (southMap a).continuous.isClosedEmbedding
  intro x y e
  have eq : lower k x = lower k y := congrArg Prod.fst (a.embedded.injective
    (a₁ := (lower k x,CoreSpec.center _)) (a₂ := (lower k y,CoreSpec.center _)) e)
  exact Subtype.ext ((lower_polar x).symm.trans ((congrArg polar eq).trans (lower_polar y)))


/-- Only the central (k+1)-dimensional sheet of the arc coordinates is
needed. Its initial face may be a small subdisk of the southern half. -/
theorem patch_of_sheet (a : Tube R.M (k+1) (k+1)) (h : Handle R O k)
    (c : Time → R.M) (F : C(Time × Disk k,R.M)) (inj : Function.Injective F)
    (base : ∀ x, F (0,x) ∈ range (southMap a))
    (miss : ∀ t x, F (t,x) ∈ range (southMap a) → t = 0)
    (axis_eq : ∀ t, F (t,CoreSpec.center _) = c t)
    (top : ∀ x : Disk k, F (1,x) = cap h x.val)
    (ann : ∀ y : E k, 1/2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
      h.disk (y,0) ∈ range (southMap a) ∪ range F) :
    Nonempty (Patch a h c) := by
  let f : C(Disk k,R.M) := ⟨fun x => F (0,x),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have fi : Function.Injective f := fun x y e =>
    congrArg Prod.snd (inj (a₁ := (0,x)) (a₂ := (0,y)) e)
  have eq : range (southMap a) ∩ range F = range f := by
    ext y
    constructor
    · rintro ⟨hy,⟨⟨t,x⟩,rfl⟩⟩
      have ht := miss t x hy
      subst t
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨base x,⟨(0,x),rfl⟩⟩
  letI : TopologicalSpace.MetrizableSpace R.M := R.b.regular.2.1.metrizableSpace
  letI := disk_extension k
  letI : TietzeExtension.{0,0} Time := unitInterval.instTietzeExtension
  letI := range_extension (south_embedding a)
  letI := range_extension (F.continuous.isClosedEmbedding inj).isEmbedding
  haveI : TietzeExtension.{0,0} ↥(range (southMap a) ∩ range F) := by
    rw [eq]
    exact range_extension (f.continuous.isClosedEmbedding fi).isEmbedding
  have ue := union_compact (isCompact_range (southMap a).continuous)
    (isCompact_range F.continuous) (range_nonempty _) (range_nonempty _)
  refine ⟨⟨_,ue,?_,ann,?_,fun t => Or.inr ⟨(t,CoreSpec.center _),axis_eq t⟩⟩⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := lower_surj x hx
    exact Or.inl ⟨y,rfl⟩
  · intro y hy
    let x : Disk k := ⟨y,mem_closedBall_zero_iff.mpr hy⟩
    exact Or.inr ⟨(1,x),top x⟩

end Collapse

namespace North

lemma point_smooth : ContDiff ℝ ∞ (point (k := k)) := by
  rw [contDiff_euclidean]
  intro i
  have hd : ContDiff ℝ ∞ (fun y : E k => 1 + 4*‖y‖^2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hn (y : E k) : 1 + 4*‖y‖^2 ≠ 0 := by positivity
  cases i using Fin.cases with
  | zero =>
    simp only [point,PiLp.toLp_apply,Fin.cons_zero]
    exact (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ))).div hd hn
  | succ i =>
    simp only [point,PiLp.toLp_apply,Fin.cons_succ]
    exact (contDiff_const.mul (contDiff_piLp_apply 2)).div hd hn

def decode (x : E (k+1)) : E k :=
  WithLp.toLp 2 (fun i => x i.succ / (2*(1+x 0)))

lemma point_height (y : E k) : 1+point y 0 = 2/(1+4*‖y‖^2) := by
  simp only [point,PiLp.toLp_apply,Fin.cons_zero]
  have hd : 0 < 1 + 4*‖y‖^2 := by positivity
  field_simp
  ring

lemma decode_point : Function.LeftInverse (decode (k := k)) point := by
  intro y
  ext i
  simp only [decode,PiLp.toLp_apply,point_height]
  simp only [point,PiLp.toLp_apply,Fin.cons_succ]
  have hd : 0 < 1 + 4*‖y‖^2 := by positivity
  field_simp
  <;> ring

lemma point_rank (y : E k) : Function.Injective (fderiv ℝ point y) := by
  have cd : ContDiffAt ℝ ∞ decode (point y) := by
    rw [contDiffAt_euclidean]
    intro i
    simp only [decode,PiLp.toLp_apply]
    apply (contDiffAt_piLp_apply 2).div
      (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_piLp_apply 2)))
    simp only [point_height]
    positivity
  have e := fderiv_comp y (cd.differentiableAt (by simp))
    (point_smooth.differentiable (by simp) y)
  rw [show decode ∘ point = @id (E k) from funext decode_point,fderiv_id] at e
  intro u v eq
  exact (DFunLike.congr_fun e u).trans
    ((congrArg (fderiv ℝ decode (point y)) eq).trans (DFunLike.congr_fun e v).symm)

lemma point_tangent (y u : E k) : inner ℝ (point y) (fderiv ℝ point y u) = 0 := by
  have h := (hasStrictFDerivAt_norm_sq (point y)).hasFDerivAt.comp y
    (point_smooth.differentiable (by simp) y).hasFDerivAt
  have e := h.fderiv
  rw [show (fun x : E (k+1) => ‖x‖^2) ∘ point = (fun _ : E k => (1:ℝ)) from
    funext (fun x => by simp [mem_sphere_zero_iff_norm.mp (point_mem x)]),fderiv_const_apply] at e
  have eq := DFunLike.congr_fun e u
  simp only [zero_apply,ContinuousLinearMap.comp_apply,
    two_smul,add_apply,innerSL_apply_apply] at eq
  linarith

def lift (z : Coord k) : E (k+1) × E (k+1) := (point z.1,z.2)

lemma smooth_lift : ContDiff ℝ ∞ (lift (k := k)) :=
  (point_smooth.comp contDiff_fst).prodMk contDiff_snd

lemma deriv_lift (z u : Coord k) :
    fderiv ℝ lift z u = (fderiv ℝ point z.1 u.1,u.2) := by
  have h := ((point_smooth.differentiable (by simp) z.1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ (E k) (E (k+1))).hasFDerivAt).prodMk
    (ContinuousLinearMap.snd ℝ (E k) (E (k+1))).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv u

def face (y : E k) (v : Disk (k+1)) : Face (k+1) (k+1) := (⟨point y,point_mem y⟩,v)

def chart (a : Tube M (k+1) (k+1)) : Coord k → M := a.ext ∘ lift

lemma chart_smooth (a : Tube M (k+1) (k+1)) (z : Coord k)
    (h : ‖z.2‖ ≤ 1) : ContMDiffAt 𝓘(ℝ,Coord k) M.model ∞ (chart a) z :=
  (a.regular (face z.1 ⟨z.2,mem_closedBall_zero_iff.mpr h⟩)).comp
    (f := lift) z smooth_lift.contMDiff.contMDiffAt

lemma chart_inj (a : Tube M (k+1) (k+1)) :
    InjOn (chart a) {z | ‖z.2‖ ≤ 1} := by
  intro z hz w hw eq
  have e := a.embedded.injective
    (a₁ := face z.1 ⟨z.2,mem_closedBall_zero_iff.mpr hz⟩)
    (a₂ := face w.1 ⟨w.2,mem_closedBall_zero_iff.mpr hw⟩) eq
  exact Prod.ext (decode_point.injective (congrArg (fun x => x.1.val) e))
    (congrArg (fun x => x.2.val) e)

lemma chart_rank (a : Tube M (k+1) (k+1)) (z : Coord k)
    (h : ‖z.2‖ ≤ 1) : Function.Injective (mfderiv 𝓘(ℝ,Coord k) M.model (chart a) z) := by
  let p := face z.1 ⟨z.2,mem_closedBall_zero_iff.mpr h⟩
  have ha : ContMDiffAt 𝓘(ℝ,E (k+1) × E (k+1)) M.model ∞ a.ext (lift z) := a.regular p
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  unfold chart at hu
  rw [mfderiv_comp z (ha.mdifferentiableAt (by simp))
    (smooth_lift.contMDiff.mdifferentiable (by simp) z),mfderiv_eq_fderiv] at hu
  change mfderiv 𝓘(ℝ,E (k+1) × E (k+1)) M.model a.ext (lift z)
    (fderiv ℝ lift z u) = 0 at hu
  have hz := (congrArg (fun v : E (k+1) × E (k+1) =>
    mfderiv 𝓘(ℝ,E (k+1) × E (k+1)) M.model a.ext (lift z) v) (deriv_lift z u).symm).trans hu
  obtain ⟨h₁,h₂⟩ := a.immersion p (fderiv ℝ point z.1 u.1) u.2 (point_tangent z.1 u.1) hz
  exact Prod.ext (point_rank z.1 (h₁.trans (map_zero _).symm)) h₂


lemma southern_part (a : Tube R.M (k+1) (k+1)) (y : E k) (hy : 1/2 ≤ ‖y‖) :
    chart a (y,0) ∈ range (Collapse.southMap a) := by
  let x : Sphere (k+1) := ⟨point y,point_mem y⟩
  have hx : x.val 0 ≤ 0 := by
    change point y 0 ≤ 0
    simp only [point,PiLp.toLp_apply,Fin.cons_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  obtain ⟨v,hv⟩ := Collapse.lower_surj x hx
  refine ⟨v,?_⟩
  change attach a (Collapse.lower k v,CoreSpec.center _) = attach a (x,CoreSpec.center _)
  rw [hv]

end North

namespace Outgoing
open Metric Filter

/-- Complete one prescribed column in a hyperplane splitting. -/
lemma complete_axis {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (l : G →ₗ[ℝ] ℝ) (w : G) (hw : l w ≠ 0)
    (dim : Module.finrank ℝ G = Module.finrank ℝ H + 1) :
    ∃ L : (ℝ × H) ≃L[ℝ] G, (∀ t : ℝ, L (t,0) = t • w) ∧
      ∀ p, l (L p) = p.1 * l w := by
  have sur : Function.Surjective l := by
    intro r
    exact ⟨(r / l w) • w,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]⟩
  have hk := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self] at hk
  let J : H ≃ₗ[ℝ] LinearMap.ker l := LinearEquiv.ofFinrankEq _ _ (by omega)
  let F : (ℝ × H) →ₗ[ℝ] G :=
    { toFun := fun p => p.1 • w + (J p.2).val
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,map_add,Submodule.coe_add,add_smul]
        abel
      map_smul' := by
        intro a b
        simp [smul_add,smul_smul] }
  have proj (p) : l (F p) = p.1 * l w := by
    change l (p.1 • w + (J p.2).val) = _
    rw [map_add,map_smul,smul_eq_mul,LinearMap.mem_ker.mp (J p.2).property,add_zero]
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨t,x⟩ h
    have ht : t * l w = 0 := (proj (t,x)).symm.trans (by rw [h,map_zero])
    obtain rfl := (mul_eq_zero.mp ht).resolve_right hw
    change (0:ℝ) • w + (J x).val = 0 at h
    rw [zero_smul,zero_add] at h
    exact Prod.ext rfl (J.injective ((show J x = 0 from Subtype.ext h).trans (map_zero _).symm))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (ℝ × H) = Module.finrank ℝ G by
      rw [Module.finrank_prod,Module.finrank_self]; omega) (f := F)).mp hi
  refine ⟨(LinearEquiv.ofBijective F ⟨hi,hs⟩).toContinuousLinearEquiv,?_,proj⟩
  intro t
  change t • w + (J 0).val = _
  simp

lemma boundary_frame {d : ℕ} (l : Fin d) (v : ℝ) (hv : 0 < v) (dim : d = 2*k+1) :
    ∃ L : Box k ≃L[ℝ] (Fin d → ℝ),
      (∀ t : ℝ, L (t,0,0) = Pi.single l (v*t)) ∧ ∀ p, L p l = v*p.1 := by
  let w : Fin d → ℝ := Pi.single l v
  let ev : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj l
  have ew : ev w = v := by change w l = v; simp [w]
  obtain ⟨L,axis,proj⟩ := complete_axis (H := E k × E k) ev w (ew.symm ▸ hv.ne')
    (by simp [E,Module.finrank_prod]; omega)
  refine ⟨L,?_,fun p => (proj p).trans (by rw [ew,mul_comm])⟩
  intro t
  rw [show ((t,(0 : E k),(0 : E k)) : Box k) = (t,0) from rfl,axis]
  ext i
  by_cases he : i = l
  · subst i; simp [w,mul_comm]
  · simp [w,Pi.single_eq_of_ne he]

lemma regular_of_inverse {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {S : Set D} {f : D → R.M} (hS : UniqueDiffOn ℝ S)
    (hf : ContMDiffOn 𝓘(ℝ,D) R.M.model ∞ f S)
    (he : Topology.IsEmbedding (S.domRestrict f))
    (g : R.M → D) (hg : ∀ x ∈ S, ContMDiffAt R.M.model 𝓘(ℝ,D) ∞ g (f x))
    (eg : ∀ x ∈ S, g (f x) = x) : regular R f S := by
  refine ⟨contMDiffOn_iff_contDiffOn.mp (R.b.regular.1.comp_contMDiffOn hf),he,?_⟩
  intro x hx
  have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (hS x hx)
  have hd := (hf x hx).mdifferentiableWithinAt (by simp)
  have e := mfderiv_comp_mfderivWithin x (R.b.regular.1.mdifferentiable (by simp) _) hd hu
  have eg' := mfderiv_comp_mfderivWithin x ((hg x hx).mdifferentiableAt (by simp)) hd hu
  rw [mfderivWithin_eq_fderivWithin] at e
  rw [mfderivWithin_eq_fderivWithin,
    fderivWithin_congr (f := id) (f₁ := g ∘ f) eg (eg _ hx),fderivWithin_id (hS x hx)] at eg'
  intro a b eq
  have heq := R.b.regular.2.2 (f x)
    ((DFunLike.congr_fun e a).symm.trans (eq.trans (DFunLike.congr_fun e b)))
  exact (DFunLike.congr_fun eg' a).trans
    ((congrArg (mfderiv R.M.model 𝓘(ℝ,D) g (f x)) heq).trans (DFunLike.congr_fun eg' b).symm)

def half (k : ℕ) (r : ℝ) : Set (Box k) := {x | 0 ≤ x.1} ∩ closedBall 0 r
def core (k : ℕ) (r : ℝ) : Set (Box k) := {x | 0 ≤ x.1} ∩ ball 0 r

lemma half_compact (k : ℕ) (r : ℝ) : IsCompact (half k r) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_fst)

lemma half_radial {x : Box k} {r : ℝ} (hx : x ∈ half k r) (t : Time) :
    t.val • x ∈ half k r := by
  refine ⟨mul_nonneg t.property.1 hx.1,mem_closedBall_zero_iff.mpr ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
    (mem_closedBall_zero_iff.mp hx.2)

lemma box_eq (k : ℕ) : box k = core k 2 := by
  ext x
  simp [box,core,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,
    abs_lt]
  intros; linarith

lemma unique_box (k : ℕ) : UniqueDiffOn ℝ (box k) := by
  rw [box_eq]
  have hc : Convex ℝ {p : Box k | 0 ≤ p.1} := by
    intro a ha b hb s t hs ht _
    exact add_nonneg (mul_nonneg hs (show 0 ≤ a.1 from ha)) (mul_nonneg ht (show 0 ≤ b.1 from hb))
  apply uniqueDiffOn_convex (hc.inter (convex_ball _ _))
  refine ⟨(1,0,0),mem_interior_iff_mem_nhds.mpr ?_⟩
  apply inter_mem
  · exact mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show ((1,0,0) : Box k) ∈ {x | (0 : ℝ) < x.1} from (zero_lt_one : (0:ℝ) < 1)))
      (fun y h => (show 0 ≤ y.1 from (show 0 < y.1 from h).le))
  · exact isOpen_ball.mem_nhds (by norm_num [mem_ball_zero_iff,Prod.norm_def])

/-- Coordinates normalized by the given speed of approach to the face. -/
structure Model (R : Representative n A) (O U : Set R.M) (γ : ℝ → R.M) (k : ℕ) where
  r : ℝ
  pos : 0 < r
  short : r < 1
  f : Box k → R.M
  back : R.M → Box k
  inv : ∀ p ∈ half k r, back (f p) = p
  smooth : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ f (half k r)
  inverseSmooth : ∀ p ∈ half k r, ContMDiffAt R.M.model 𝓘(ℝ,Box k) ∞ back (f p)
  inside : MapsTo f (half k r) U
  face : ∀ p ∈ half k r, (f p ∈ bd R.M ↔ p.1 = 0) ∧ (f p ∈ O ↔ p.1 = 0)
  opened : ∀ V : Set (Box k), IsOpen V → V ⊆ ball 0 r →
    IsOpen (f '' ({p | 0 ≤ p.1} ∩ V))
  trace : ∀ t ∈ Icc (0:ℝ) r, f (t,0,0) = γ (1-t)

lemma model_exists (R : Representative (2*k+1) A) {O U : Set R.M}
    (ho : O ⊆ bd R.M) {z : R.M} (hz : z ∈ O) {γ : ℝ → R.M} {W : Set R.M}
    (ht : Terminal (R := R) (O := O) z W γ) (hu : IsOpen U) (hzu : z ∈ U) :
    Nonempty (Model R O U γ k) := by
  obtain ⟨hw,hwz,hs,hface,l,v,ε,hl,hzero,hv,hε,hγ⟩ := ht
  obtain ⟨j,hj,hr,hb⟩ := OpenCoreArcs.boundaryCoord R.M z (ho hz)
  have ej : j = l := Fin.ext (by omega)
  subst j
  obtain ⟨L,axis,proj⟩ := boundary_frame (k := k) l v hv R.dim
  let c := extChartAt R.M.model z
  let F : Box k → (Fin R.M.dim → ℝ) := fun p => c z + L p
  let G : (Fin R.M.dim → ℝ) → Box k := fun y => L.symm (y - c z)
  have fz : F 0 = c z := by simp [F]
  have fg (x) : F (G x) = x := by simp [F,G]
  have gf (x) : G (F x) = x := by simp [F,G]
  have cf : ContDiff ℝ ∞ F := contDiff_const.add L.contDiff
  have cg : ContDiff ℝ ∞ G := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have level (p) : F p l = v * p.1 := by
    change c z l + L p l = _
    rw [show c z l = 0 from hzero,zero_add,proj]
  have side (p) : F p ∈ range R.M.model ↔ 0 ≤ p.1 := by
    rw [hr]
    change 0 ≤ F p l ↔ _
    rw [level,mul_nonneg_iff_of_pos_left hv]
  let f := c.symm ∘ F
  let g := G ∘ c
  have nt : Tendsto F (𝓝[{p | 0 ≤ p.1}] 0) (𝓝[range R.M.model] (c z)) := by
    rw [← fz]
    exact cf.continuous.continuousWithinAt.tendsto_nhdsWithin (fun x h => (side x).mpr h)
  have near : U ∩ W ∈ 𝓝 (c.symm (c z)) := by
    rw [c.left_inv (hs hwz)]
    exact (hu.inter hw).mem_nhds ⟨hzu,hwz⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (nt (inter_mem (extChartAt_target_mem_nhdsWithin (I := R.M.model) z)
      (mem_nhdsWithin_of_mem_nhds
        ((continuousAt_extChartAt_symm (I := R.M.model) z).preimage_mem_nhds near))))
  let r := min (min (δ/2) ε) (1/2)
  have rp : 0 < r := by unfold r; positivity
  have rd : r < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have re : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have rt : r < 1 := (min_le_right _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have good (p) (h : p ∈ half k r) : F p ∈ c.target ∧ f p ∈ U ∩ W :=
    hsub ⟨closedBall_subset_ball rd h.2,h.1⟩
  have coord (p) (h : p ∈ half k r) : c (f p) = F p := c.right_inv (good p h).1
  have inv (p) (h : p ∈ half k r) : g (f p) = p :=
    (congrArg G (coord p h)).trans (gf p)
  refine ⟨⟨r,rp,rt,f,g,inv,?_,?_,fun p h => (good p h).2.1,?_,?_,?_⟩⟩
  · exact (contMDiffOn_extChartAt_symm (I := R.M.model) (n := ∞) z).comp
      cf.contMDiff.contMDiffOn (fun p h => (good p h).1)
  · intro p hp
    have h := hs (good p hp).2.2
    rw [extChartAt_source] at h
    exact cg.contMDiff.contMDiffAt.comp _ (contMDiffAt_extChartAt' h)
  · intro p hp
    have h : f p ∈ bd R.M ↔ p.1 = 0 := by
      rw [hb _ (hs (good p hp).2.2)]
      change c (f p) l = 0 ↔ _
      rw [coord p hp,level,mul_eq_zero,or_iff_right hv.ne']
    exact ⟨h,fun hx => h.mp (ho hx),fun hx => hface ⟨(good p hp).2.2,h.mpr hx⟩⟩
  · intro V hV hVr
    have eq : f '' ({p | 0 ≤ p.1} ∩ V) = c.source ∩ c ⁻¹' (G ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨p,⟨hp,hpv⟩,rfl⟩
        have h : p ∈ half k r := ⟨hp,ball_subset_closedBall (hVr hpv)⟩
        exact ⟨c.map_target (good p h).1,show g (f p) ∈ V by rw [inv p h]; exact hpv⟩
      · rintro ⟨hy,hgy⟩
        refine ⟨G (c y),⟨(side _).mp ?_,hgy⟩,?_⟩
        · rw [fg]
          exact extChartAt_target_subset_range (I := R.M.model) z (c.map_source hy)
        · exact (congrArg c.symm (fg (c y))).trans (c.left_inv hy)
    rw [eq]
    exact isOpen_extChartAt_preimage' z (hV.preimage cg.continuous)
  · intro t ht
    obtain ⟨hm,he⟩ := hγ (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have eq : F (t,0,0) = c (γ (1-t)) := by
      change c z + L (t,0,0) = _
      rw [axis,he,show 1-(1-t) = t by ring]
    exact (congrArg c.symm eq).trans (c.left_inv (hs hm))


namespace Model
variable {U : Set R.M} {γ : ℝ → R.M} (a : Model R O U γ k)

lemma inj : InjOn a.f (half k a.r) :=
  fun x hx y hy e => (a.inv x hx).symm.trans ((congrArg a.back e).trans (a.inv y hy))

lemma origin : a.f 0 = γ 1 := by
  change a.f (0,0,0) = _
  simpa only [sub_zero] using a.trace 0 ⟨le_rfl,a.pos.le⟩

lemma interior_regular (x : Box k) (h₁ : 0 < x.1) (h₂ : ‖x‖ < a.r) :
    ContMDiffAt 𝓘(ℝ,Box k) R.M.model ∞ a.f x ∧
    Function.Injective (mfderiv 𝓘(ℝ,Box k) R.M.model a.f x) := by
  have nh : half k a.r ∈ 𝓝 x := inter_mem
    (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds h₁))
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr h₂))
  have hf := a.smooth.contMDiffAt nh
  have hi := (a.inverseSmooth x (mem_of_mem_nhds nh)).mdifferentiableAt (by simp)
  have eq := mfderiv_comp x hi (hf.mdifferentiableAt (by simp))
  have e : a.back ∘ a.f =ᶠ[𝓝 x] id := Filter.eventually_of_mem nh a.inv
  rw [mfderiv_eq_fderiv,e.fderiv_eq,fderiv_id] at eq
  refine ⟨hf,fun v w h => ?_⟩
  exact (DFunLike.congr_fun eq v).trans
    ((congrArg (mfderiv R.M.model 𝓘(ℝ,Box k) a.back (a.f x)) h).trans
      (DFunLike.congr_fun eq w).symm)

def inner : Set R.M := a.f '' half k (a.r/2)
def outer : Set R.M := a.f '' core k a.r

lemma half_sub : half k (a.r/2) ⊆ half k a.r :=
  inter_subset_inter_right _ (closedBall_subset_closedBall (half_le_self a.pos.le))

def endChart : EndChart R O a.inner a.outer k where
  S := half k a.r
  compact := half_compact _ _
  zero := ⟨(le_refl (0:ℝ)),mem_closedBall_self a.pos.le⟩
  radial _ h := half_radial h
  q := ⟨_,a.smooth.continuousOn.domRestrict⟩
  injective := fun x y h => Subtype.ext (a.inj x.property y.property h)
  face x := (a.face x x.property).2
  inside := image_mono (fun _ h => ⟨h.1,closedBall_subset_ball (half_lt_self a.pos) h.2⟩)
  cover := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,ball_subset_closedBall hx.2⟩,rfl⟩
  closed := ((half_compact _ _).image_of_continuousOn
    (a.smooth.continuousOn.mono a.half_sub)).isClosed
  opened := a.opened _ isOpen_ball Subset.rfl

lemma support : range a.endChart.q ⊆ U := by
  rintro _ ⟨x,rfl⟩
  exact @a.inside x.val (show x.val ∈ half k a.r from x.property)

lemma chart_data (L : Box k ≃L[ℝ] Box k)
    (faceL : ∀ p, (L p).1 = 0 ↔ p.1 = 0)
    (small : MapsTo L (half k 2) (half k (a.r/2))) :
    regular R (a.f ∘ L) (box k) ∧
    ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ (a.f ∘ L) (box k) ∧
    (∀ p ∈ box k, (a.f (L p) ∈ bd R.M ↔ p.1 = 0) ∧ (p.1 = 0 → a.f (L p) ∈ O)) ∧
    ∀ p ∈ box k, a.f (L p) ∈ a.inner := by
  have sub : box k ⊆ half k 2 := by
    rw [box_eq]
    exact fun _ hx => ⟨hx.1,ball_subset_closedBall hx.2⟩
  have map : MapsTo L (half k 2) (half k a.r) := fun _ hx => a.half_sub (small hx)
  have sm := a.smooth.comp L.contDiff.contMDiff.contMDiffOn map
  haveI : CompactSpace ↥(half k 2) := isCompact_iff_compactSpace.mp (half_compact k 2)
  have emb : Topology.IsEmbedding ((half k 2).domRestrict (a.f ∘ L)) :=
    (sm.continuousOn.domRestrict.isClosedEmbedding (fun x y h =>
      Subtype.ext (L.injective (a.inj (map x.property) (map y.property) h)))).isEmbedding
  refine ⟨regular_of_inverse (unique_box k) (sm.mono sub)
    (emb.comp (.inclusion sub)) (L.symm ∘ a.back) ?_ ?_,sm.mono sub,?_,
    fun p hp => mem_image_of_mem _ (small (sub hp))⟩
  · intro p hp
    exact L.symm.contDiff.contMDiff.contMDiffAt.comp _ (a.inverseSmooth _ (map (sub hp)))
  · intro p hp
    simp only [Function.comp_apply,a.inv _ (map (sub hp)),L.symm_apply_apply]
  · intro p hp
    obtain ⟨hb,ho⟩ := a.face _ (map (sub hp))
    exact ⟨hb.trans (faceL p),(ho.trans (faceL p)).mpr⟩

end Model


namespace Model
variable {U : Set R.M} {γ : ℝ → R.M} (a : Model R O U γ k)

/-- The transverse coordinates may be adjusted by any linear isomorphism.
Shrink both factors by a final common scalar, as small as needed. -/
lemma rescale (J : (E k × E k) ≃L[ℝ] (E k × E k)) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : ℝ) (L : Box k ≃L[ℝ] Box k), 0 < s ∧ s < ε ∧
      (∀ p, L p = (s*p.1,s • J p.2)) ∧
      MapsTo L (half k 2) (half k (a.r/2)) := by
  let P : Box k ≃L[ℝ] Box k := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr J
  let b := ‖P.toContinuousLinearMap‖*2 + 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨s,hs,hsmall⟩ := exists_between (lt_min he (div_pos (half_pos a.pos) hb))
  let S := (LinearEquiv.smulOfNeZero ℝ (Box k) s hs.ne').toContinuousLinearEquiv
  refine ⟨s,P.trans S,hs,(lt_min_iff.mp hsmall).1,fun p => rfl,?_⟩
  intro p hp
  refine ⟨mul_nonneg hs.le (show 0 ≤ p.1 from hp.1),mem_closedBall_zero_iff.mpr ?_⟩
  change ‖s • P p‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  apply le_trans _ ((lt_div_iff₀ hb).mp (lt_min_iff.mp hsmall).2).le
  apply mul_le_mul_of_nonneg_left _ hs.le
  have h : ‖P p‖ ≤ ‖P.toContinuousLinearMap‖ * 2 :=
    (P.toContinuousLinearMap.le_opNorm p).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.2) (norm_nonneg _))
  exact h.trans (le_add_of_nonneg_right zero_le_one)

end Model


end Outgoing

namespace ArcJoin
open Filter
variable {H G : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def transverse (J : H ≃L[ℝ] H) : (ℝ × H) ≃L[ℝ] (ℝ × H) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr J

def mix (s : ℝ) (A B : (ℝ × H) →L[ℝ] G) := A + s • (B - A)

/-- Match transverse columns modulo the common tangent. All interpolated
derivatives are then injective, even in the presence of a tangential shear. -/
lemma align (A B : (ℝ × H) →L[ℝ] G) (ha : Function.Injective A)
    (hb : Function.Injective B) (dim : Module.finrank ℝ (ℝ × H) = Module.finrank ℝ G)
    (axis : ∀ t, A (t,0) = B (t,0)) :
    ∃ J : H ≃L[ℝ] H, ∀ s : ℝ, Function.Injective
      (mix s A (B.comp (transverse J).toContinuousLinearMap)) := by
  have bs : Function.Surjective B := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    dim (f := B.toLinearMap)).mp hb
  let E := (LinearEquiv.ofBijective B.toLinearMap ⟨hb,bs⟩).toContinuousLinearEquiv
  let L := E.symm.toContinuousLinearMap.comp A
  have eq (x) : B (L x) = A x := E.apply_symm_apply _
  have li : Function.Injective L := E.symm.injective.comp ha
  have ax (t) : L (t,0) = (t,0) := hb ((eq _).trans (axis t))
  let P := (ContinuousLinearMap.snd ℝ ℝ H).comp (L.comp (ContinuousLinearMap.inr ℝ ℝ H))
  have pe (x : ℝ × H) : P x.2 = (L x).2 := by
    have h := map_add L (x.1,0) (0,x.2)
    rw [ax,show (x.1,0) + (0,x.2) = x by simp] at h
    change (L (0,x.2)).2 = _
    exact (zero_add _).symm.trans (congrArg Prod.snd h).symm
  have nil (x) (h : (L x).2 = 0) : x = ((L x).1,0) :=
    li ((show L x = ((L x).1,0) from Prod.ext rfl h).trans (ax _).symm)
  have pi : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    exact congrArg Prod.snd (nil (0,y) hy)
  have ps : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := P.toLinearMap)).mp pi
  let J := (LinearEquiv.ofBijective P.toLinearMap ⟨pi,ps⟩).toContinuousLinearEquiv
  refine ⟨J,fun s => (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  have h : L x + s • (transverse J x - L x) = 0 := by
    apply hb
    rw [map_add,map_smul,map_sub,eq,map_zero]
    exact hx
  have h₂ : (L x).2 = 0 := by
    have e := congrArg Prod.snd h
    change (L x).2 + s • (P x.2 - (L x).2) = 0 at e
    simpa only [pe x,sub_self,smul_zero,add_zero] using e
  obtain ⟨t,ht⟩ : ∃ t, x = (t,0) := ⟨_,nil x h₂⟩
  rw [ht,ax,show transverse J (t,0) = (t,0) from Prod.ext rfl (map_zero J),
    sub_self,smul_zero,add_zero] at h
  exact ht.trans h

/-- Compactness in the interpolation parameter gives one interval of full
rank for every cutoff with values in [0,1]. -/
lemma uniform_mix {f g : ℝ × H → G} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (t,0)) (hg : ContDiffAt ℝ ∞ g (t,0))
    (rank : ∀ s, Function.Injective (mix s (fderiv ℝ f (t,0)) (fderiv ℝ g (t,0)))) :
    ∀ᶠ u in 𝓝 t, ∀ s ∈ Icc (0:ℝ) 1,
      Function.Injective (mix s (fderiv ℝ f (u,0)) (fderiv ℝ g (u,0))) := by
  let M := fun p : ℝ × ℝ => mix p.2 (fderiv ℝ f (p.1,0)) (fderiv ℝ g (p.1,0))
  let S := {p : ℝ × ℝ | Function.Injective (M p)}
  have sub : {t} ×ˢ Icc (0:ℝ) 1 ⊆ interior S := by
    rintro ⟨x,s⟩ ⟨(hx : x = t),hs⟩
    subst x
    have c : ContinuousAt (fun p : ℝ × ℝ => (p.1,(0:H))) (t,s) :=
      (continuous_fst.prodMk continuous_const).continuousAt
    have a := (hf.continuousAt_fderiv (by simp)).comp (f := fun p : ℝ × ℝ => (p.1,(0:H))) (x := (t,s)) c
    have b := (hg.continuousAt_fderiv (by simp)).comp (f := fun p : ℝ × ℝ => (p.1,(0:H))) (x := (t,s)) c
    have m : ContinuousAt M (t,s) := a.add (continuousAt_snd.smul (b.sub a))
    exact mem_interior_iff_mem_nhds.mpr (m.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds (rank s)))
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  filter_upwards [hU.mem_nhds (hu (mem_singleton t))] with u htu
  exact fun s hs => interior_subset (h (a := (u,s)) ⟨htu,hv hs⟩)

lemma deriv_blend {f g : ℝ × H → G} {p : ℝ × H} {b : ℝ × H → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hb : DifferentiableAt ℝ b p) (e : g p = f p) :
    fderiv ℝ (fun x => f x + b x • (g x - f x)) p =
      mix (b p) (fderiv ℝ f p) (fderiv ℝ g p) := by
  change fderiv ℝ (f + b • (g - f)) p = _
  rw [fderiv_add hf (hb.smul (hg.sub hf)),fderiv_smul hb (hg.sub hf),
    fderiv_sub hg hf,Pi.sub_apply,e,sub_self]
  simp [mix]


def blend (f g : ℝ × H → G) (J : H ≃L[ℝ] H) (b : ℝ × H → ℝ)
    (p : ℝ × H) := f p + b p • (g (transverse J p) - f p)

lemma transverse_axis (J : H ≃L[ℝ] H) (x : ℝ) : transverse J (x,0) = (x,0) :=
  Prod.ext rfl (map_zero J)

lemma axis_derivative {f g : ℝ × H → G} {t : ℝ} (hf : DifferentiableAt ℝ f (t,0))
    (hg : DifferentiableAt ℝ g (t,0)) (e : ∀ᶠ x in 𝓝 t, f (x,0) = g (x,0)) :
    ∀ s : ℝ, fderiv ℝ f (t,0) (s,0) = fderiv ℝ g (t,0) (s,0) := by
  let L := ContinuousLinearMap.inl ℝ ℝ H
  have eq : f ∘ L =ᶠ[𝓝 t] g ∘ L := e
  have d := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp t (show DifferentiableAt ℝ f (L t) from hf) L.differentiableAt,
    fderiv_comp t (show DifferentiableAt ℝ g (L t) from hg) L.differentiableAt,
    L.hasFDerivAt.fderiv] at d
  exact fun s => DFunLike.congr_fun d s

lemma smooth_blend {f g : ℝ × H → G} {t : ℝ}
    (dim : Module.finrank ℝ (ℝ × H) = Module.finrank ℝ G)
    (ha : Function.Injective (fderiv ℝ f (t,0)))
    (hb : Function.Injective (fderiv ℝ g (t,0)))
    (h : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ f (x,0) ∧ ContDiffAt ℝ ∞ g (x,0) ∧
      f (x,0) = g (x,0)) :
    ∃ J : H ≃L[ℝ] H, ∀ᶠ x in 𝓝 t, ∀ b : ℝ × H → ℝ,
      ContDiff ℝ ∞ b → b (x,0) ∈ Icc (0:ℝ) 1 →
      ContDiffAt ℝ ∞ (blend f g J b) (x,0) ∧
      Function.Injective (fderiv ℝ (blend f g J b) (x,0)) ∧
      blend f g J b (x,0) = f (x,0) := by
  obtain ⟨hf,hg,_⟩ := h.self_of_nhds
  obtain ⟨J,hJ⟩ := align _ _ ha hb dim (axis_derivative (hf.differentiableAt (by simp))
    (hg.differentiableAt (by simp)) (h.mono fun _ e => e.2.2))
  let F := transverse J
  have cg (x) (hx : ContDiffAt ℝ ∞ g (x,0)) : ContDiffAt ℝ ∞ (g ∘ F) (x,0) :=
    ContDiffAt.comp _ (show ContDiffAt ℝ ∞ g (F (x,0)) by
      rw [show F (x,0) = (x,0) from transverse_axis J x]; exact hx)
        F.contDiff.contDiffAt
  have rank : ∀ s, Function.Injective
      (mix s (fderiv ℝ f (t,0)) (fderiv ℝ (g ∘ F) (t,0))) := by
    have hgt : DifferentiableAt ℝ g (F (t,0)) := by
      rw [show F (t,0) = (t,0) from transverse_axis J t]
      exact hg.differentiableAt (by simp)
    rw [fderiv_comp _ hgt F.differentiableAt,F.hasFDerivAt.fderiv,
      show F (t,0) = (t,0) from transverse_axis J t]
    exact hJ
  refine ⟨J,?_⟩
  filter_upwards [h,uniform_mix hf (cg t hg) rank] with x hx hi
  intro b hdb hval
  have a := hx.1
  have d := cg x hx.2.1
  have eq : (g ∘ F) (x,0) = f (x,0) := by
    rw [Function.comp_apply,show F (x,0) = (x,0) from transverse_axis J x,hx.2.2]
  refine ⟨a.add (hdb.contDiffAt.smul (d.sub a)),?_,?_⟩
  · exact (deriv_blend (a.differentiableAt (by simp)) (d.differentiableAt (by simp))
      (hdb.differentiable (by simp) _) eq).symm ▸ hi _ hval
  · simp [blend,transverse_axis,hx.2.2]


section Coordinates
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {M : Manifold} {x : D}

lemma in_chart {f : D → M}
    (hf : ContMDiffAt 𝓘(ℝ,D) M.model ∞ f x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,D) M.model f x)) :
    Function.Injective (fderiv ℝ (extChartAt M.model (f x) ∘ f) x) := by
  have e := mfderiv_comp x ((contMDiffAt_extChartAt (I := M.model) (n := ∞)
    (x := f x)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,mfderiv_extChartAt_self] at e
  exact fun u v h => hi ((DFunLike.congr_fun e u).symm.trans
    (h.trans (DFunLike.congr_fun e v)))

lemma interior_target {z : M} (hz : M.model.IsInteriorPoint z) :
    (extChartAt M.model z).target ∈ 𝓝 (extChartAt M.model z z) := by
  have h := extChartAt_target_mem_nhdsWithin (I := M.model) z
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)] at h

lemma from_chart {z : M} {f : D → (Fin M.dim → ℝ)}
    (hf : ContDiffAt ℝ ∞ f x) (hi : Function.Injective (fderiv ℝ f x))
    (hx : (extChartAt M.model z).target ∈ 𝓝 (f x)) :
    ContMDiffAt 𝓘(ℝ,D) M.model ∞ ((extChartAt M.model z).symm ∘ f) x ∧
      Function.Injective (mfderiv 𝓘(ℝ,D) M.model ((extChartAt M.model z).symm ∘ f) x) := by
  let c := extChartAt M.model z
  have sm := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) z).contMDiffAt hx).comp
    x hf.contMDiffAt
  refine ⟨sm,?_⟩
  have he : c ∘ (c.symm ∘ f) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hf.continuousAt.preimage_mem_nhds hx) fun _ h => c.right_inv h
  have hc := c.map_target (mem_of_mem_nhds hx)
  change c.symm (f x) ∈ (extChartAt M.model z).source at hc
  rw [extChartAt_source] at hc
  have dc : ContMDiffAt M.model 𝓘(ℝ,Fin M.dim → ℝ) ∞ c ((c.symm ∘ f) x) :=
    contMDiffAt_extChartAt' hc
  have e := mfderiv_comp x (dc.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,he.fderiv_eq] at e
  intro u v h
  exact hi ((DFunLike.congr_fun e u).trans ((congrArg (mfderiv M.model
    𝓘(ℝ,Fin M.dim → ℝ) c ((c.symm ∘ f) x)) h).trans (DFunLike.congr_fun e v).symm))
end Coordinates

variable {γ : ℝ → M}

def Along (M : Manifold) (γ : ℝ → M) (f : ℝ × H → M) (t : ℝ) : Prop :=
  f (t,0) = γ t ∧ (∀ᶠ p in 𝓝 (t,(0:H)), ContMDiffAt 𝓘(ℝ,ℝ × H) M.model ∞ f p) ∧
    Function.Injective (mfderiv 𝓘(ℝ,ℝ × H) M.model f (t,0))

lemma Along.congr {f g : ℝ × H → M} {t : ℝ} (h : Along M γ f t)
    (he : g =ᶠ[𝓝 (t,0)] f) : Along M γ g t := by
  refine ⟨he.eq_of_nhds.trans h.1,?_,?_⟩
  · filter_upwards [h.2.1,he.eventually_nhds] with p hp he' using
      hp.congr_of_eventuallyEq he' 
  rw [he.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).injective.comp h.2.2

lemma Along.adjust {f : ℝ × H → M} {t : ℝ} (h : Along M γ f t)
    (J : H ≃L[ℝ] H) : Along M γ (f ∘ transverse J) t := by
  have hx : ContMDiffAt 𝓘(ℝ,ℝ × H) M.model ∞ f (transverse J (t,0)) := by
    rw [transverse_axis]; exact h.2.1.self_of_nhds
  refine ⟨(congrArg f (transverse_axis J t)).trans h.1,
    ?_,?_⟩
  · have hn : ∀ᶠ p in 𝓝 (transverse J (t,0)), ContMDiffAt 𝓘(ℝ,ℝ × H) M.model ∞ f p :=
      by rw [transverse_axis]; exact h.2.1
    filter_upwards [(transverse J).continuous.continuousAt.eventually hn] with p hp
    exact hp.comp _ (transverse J).contDiff.contMDiff.contMDiffAt
  have hi : Function.Injective (mfderiv 𝓘(ℝ,ℝ × H) M.model f (transverse J (t,0))) := by
    rw [transverse_axis]; exact h.2.2
  rw [mfderiv_comp _ (hx.mdifferentiableAt (by simp))
    (((transverse J).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv,(transverse J).hasFDerivAt.fderiv]
  exact hi.comp (transverse J).injective


variable {t : ℝ} {f g : ℝ × H → M}

lemma chart_mix (dim : Module.finrank ℝ (ℝ × H) = M.dim)
    (hi : M.model.IsInteriorPoint (γ t))
    (hf : ∀ᶠ u in 𝓝 t, Along M γ f u) (hg : ∀ᶠ u in 𝓝 t, Along M γ g u) :
    ∃ J : H ≃L[ℝ] H, ∀ᶠ x in 𝓝 t, ∀ b : ℝ × H → ℝ,
      ContDiff ℝ ∞ b → b (x,0) ∈ Icc (0:ℝ) 1 →
      let c := extChartAt M.model (γ t)
      Along M γ (c.symm ∘ blend (c ∘ f) (c ∘ g) J b) x := by
  let c := extChartAt M.model (γ t)
  have h := hf.self_of_nhds
  have h' := hg.self_of_nhds
  have fa : Function.Injective (fderiv ℝ (c ∘ f) (t,0)) := by
    have e := in_chart h.2.1.self_of_nhds h.2.2
    rw [h.1] at e
    exact e
  have ga : Function.Injective (fderiv ℝ (c ∘ g) (t,0)) := by
    have e := in_chart h'.2.1.self_of_nhds h'.2.2
    rw [h'.1] at e
    exact e
  have ca : ContinuousAt (fun u => f (u,(0:H))) t :=
    h.2.1.self_of_nhds.continuousAt.comp (f := fun u => (u,(0:H))) (x := t)
      (continuous_id.prodMk continuous_const).continuousAt
  have src : ∀ᶠ x in 𝓝 t, f (x,0) ∈ c.source := ca.preimage_mem_nhds
    (by rw [h.1]; exact extChartAt_source_mem_nhds _)
  have tgt : ∀ᶠ x in 𝓝 t, c.target ∈ 𝓝 (c (f (x,0))) := by
    have hc : ContinuousAt c (f (t,0)) := by rw [h.1]; exact continuousAt_extChartAt _
    have he : c.target ∈ 𝓝 (c (f (t,0))) := by rw [h.1]; exact interior_target hi
    exact (hc.comp (f := fun u => f (u,(0:H))) (x := t) ca).eventually (eventually_eventually_nhds.mpr he)
  have both : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ (c ∘ f) (x,0) ∧
      ContDiffAt ℝ ∞ (c ∘ g) (x,0) ∧ (c ∘ f) (x,0) = (c ∘ g) (x,0) := by
    filter_upwards [hf,hg,src] with x a b hx
    have eq : f (x,0) = g (x,0) := a.1.trans b.1.symm
    have dc : ContMDiffAt M.model 𝓘(ℝ,Fin M.dim → ℝ) ∞ c (f (x,0)) :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source M.model])
    refine ⟨(dc.comp _ a.2.1.self_of_nhds).contDiffAt,?_,congrArg c eq⟩
    rw [eq] at dc
    exact (dc.comp _ b.2.1.self_of_nhds).contDiffAt
  obtain ⟨J,hJ⟩ := smooth_blend (by simpa using dim) fa ga both
  refine ⟨J,?_⟩
  filter_upwards [hf,hg,hJ,tgt,src] with x hx hy hmix ht hs
  intro b db hb
  obtain ⟨sm,rk,eq⟩ := hmix b db hb
  let v := blend (c ∘ f) (c ∘ g) J b
  have tar : c.target ∈ 𝓝 (v (x,0)) := by unfold v; rw [eq]; exact ht
  refine ⟨(congrArg c.symm eq).trans ((c.left_inv hs).trans hx.1),?_,
    (from_chart sm rk tar).2⟩
  have hy' := hy.adjust J
  have os : IsOpen c.source := isOpen_extChartAt_source _
  have gs : (g ∘ transverse J) (x,0) ∈ c.source := by rw [hy'.1,← hx.1]; exact hs
  have nt : ∀ᶠ p in 𝓝 (x,(0:H)), c.target ∈ 𝓝 (v p) :=
    (show ContinuousAt v (x,0) from sm.continuousAt).eventually (eventually_eventually_nhds.mpr tar)
  filter_upwards [hx.2.1,hy'.2.1,nt,hx.2.1.self_of_nhds.continuousAt.preimage_mem_nhds
    (os.mem_nhds hs),hy'.2.1.self_of_nhds.continuousAt.preimage_mem_nhds
    (os.mem_nhds gs)] with p df dg tp fp gp
  have df' : ContDiffAt ℝ ∞ (c ∘ f) p :=
    ((contMDiffAt_extChartAt' (I := M.model) (n := ∞) (x := γ t)
      (x' := f p) (by rw [← extChartAt_source M.model]; exact fp)).comp _ df).contDiffAt
  have dg' : ContDiffAt ℝ ∞ (c ∘ (g ∘ transverse J)) p :=
    ((contMDiffAt_extChartAt' (I := M.model) (n := ∞) (x := γ t)
      (x' := (g ∘ transverse J) p) (by rw [← extChartAt_source M.model]; exact gp)).comp _ dg).contDiffAt
  have dv : ContDiffAt ℝ ∞ v p := df'.add (db.contDiffAt.smul (dg'.sub df'))
  exact ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) (γ t)).contMDiffAt tp).comp
    p dv.contMDiffAt


/-- Splice across an interior time. Outside the requested window the new
map is literally the old left map or a constant transverse change of the
right map. No time shear is introduced at the terminal face. -/
lemma splice (dim : Module.finrank ℝ (ℝ × H) = M.dim)
    (hi : M.model.IsInteriorPoint (γ t))
    (hf : ∀ᶠ u in 𝓝 t, Along M γ f u) (hg : ∀ᶠ u in 𝓝 t, Along M γ g u)
    {l r : ℝ} (hl : l < t) (hr : t < r) :
    ∃ (w : ℝ × H → M) (J : H ≃L[ℝ] H),
      (∀ p, p.1 ≤ l → w p = f p) ∧
      (∀ p, r ≤ p.1 → w p = g (transverse J p)) ∧
      (∀ x ≤ t, Along M γ f x → Along M γ w x) ∧
      (∀ x ≥ t, Along M γ g x → Along M γ w x) := by
  let c := extChartAt M.model (γ t)
  obtain ⟨J,hj⟩ := chart_mix dim hi hf hg
  have src : ∀ᶠ x in 𝓝 t, γ x ∈ c.source := by
    have hc : ContinuousAt (fun x => f (x,(0:H))) t :=
      hf.self_of_nhds.2.1.self_of_nhds.continuousAt.comp (f := fun x => (x,(0:H))) (x := t)
        (continuous_id.prodMk continuous_const).continuousAt
    have hs : ∀ᶠ x in 𝓝 t, f (x,0) ∈ c.source := hc.preimage_mem_nhds
      (by rw [hf.self_of_nhds.1]; exact extChartAt_source_mem_nhds _)
    filter_upwards [hf,hs] with x hx h using hx.1 ▸ h
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hj.and (hf.and (hg.and src))).and
      (show ∀ᶠ x in 𝓝 t, x ∈ Ioo l r from Ioo_mem_nhds hl hr))
  let α := (a+t)/2
  let β := (b+t)/2
  have al : a < α := by unfold α; linarith
  have at' : α < t := by unfold α; linarith
  have bt : t < β := by unfold β; linarith
  have bu : β < b := by unfold β; linarith
  have pos : 0 < β-α := by linarith
  let B : ℝ × H → ℝ := fun p => Real.smoothTransition ((p.1-α)/(β-α))
  have db : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const _)
  have val (x) : B x ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let G := g ∘ transverse J
  let m := c.symm ∘ blend (c ∘ f) (c ∘ g) J B
  let w : ℝ × H → M := fun p => if p.1 ≤ α then f p else if β ≤ p.1 then G p else m p
  have left (p : ℝ × H) (h : p.1 ≤ α) : w p = f p := if_pos h
  have right (p : ℝ × H) (h : β ≤ p.1) : w p = G p := by
    unfold w
    rw [if_neg (show ¬p.1 ≤ α by linarith), if_pos h]
  have mid (x) (hx : x ∈ Ioo a b) : Along M γ w x := by
    obtain ⟨⟨mixOk,fx,gx,sx⟩,_⟩ := sub hx
    have mg := gx.adjust J
    apply Along.congr (f := m) (mixOk B db (val _))
    have sf : f (x,0) ∈ c.source := fx.1.symm ▸ sx
    have sg : G (x,0) ∈ c.source := by unfold G; rw [mg.1]; exact sx
    filter_upwards [fx.2.1.self_of_nhds.continuousAt.preimage_mem_nhds (isOpen_extChartAt_source _ |>.mem_nhds sf),
      mg.2.1.self_of_nhds.continuousAt.preimage_mem_nhds (isOpen_extChartAt_source _ |>.mem_nhds sg)] with p fp gp
    by_cases le : p.1 ≤ α
    · have eq : B p = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) pos.le)
      rw [left p le]
      simp only [m,Function.comp_apply,blend,eq,zero_smul,add_zero]
      exact (c.left_inv fp).symm
    by_cases ge : β ≤ p.1
    · have eq : B p = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div pos).mpr (by linarith))
      rw [right p ge]
      simp only [m,Function.comp_apply,blend,eq,one_smul,show ∀ u v : Fin M.dim → ℝ, u + (v - u) = v from fun u v => by abel]
      exact (c.left_inv gp).symm
    · simp only [w,if_neg le,if_neg ge]
  refine ⟨w,J,fun p h => left p (h.trans (sub (show α ∈ Ioo a b from
    ⟨al,by linarith⟩)).2.1.le),fun p h => right p (((sub
      (show β ∈ Ioo a b from ⟨by linarith,bu⟩)).2.2.le).trans h),?_,?_⟩
  · intro x hx fx
    rcases lt_or_ge x α with h|h
    · apply fx.congr
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)]
        with p hp using left p (le_of_lt hp)
    exact mid x ⟨by linarith,by linarith⟩
  · intro x hx gx
    rcases lt_or_ge β x with h|h
    · apply (gx.adjust J).congr
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)]
        with p hp using right p (le_of_lt hp)
    exact mid x ⟨by linarith,by linarith⟩


lemma coordinates (dim : Module.finrank ℝ (ℝ × H) = M.dim)
    (hi : M.model.IsInteriorPoint (γ t))
    (hs : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ γ s)
    (hr : Function.Injective (mfderiv 𝓘(ℝ,ℝ) M.model γ t)) :
    ∃ f : ℝ × H → M, ∀ᶠ s in 𝓝 t, Along M γ f s := by
  let c := extChartAt M.model (γ t)
  let a := c ∘ γ
  have src : ∀ᶠ s in 𝓝 t, γ s ∈ c.source :=
    hs.self_of_nhds.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have sm : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ a s := by
    filter_upwards [hs,src] with s ds h
    have dc : ContMDiffAt M.model 𝓘(ℝ,Fin M.dim → ℝ) ∞ c (γ s) :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source M.model])
    exact (dc.comp _ ds).contDiffAt
  let A := fderiv ℝ a t
  have ha : Function.Injective A := in_chart hs.self_of_nhds hr
  have ne : A 1 ≠ 0 := fun h => one_ne_zero (ha (h.trans (map_zero _).symm))
  obtain ⟨i,hv⟩ : ∃ i, A 1 i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨L,axis,_⟩ := Outgoing.complete_axis (H := H)
    (LinearMap.proj i : (Fin M.dim → ℝ) →ₗ[ℝ] ℝ) (A 1) hv
    (by rw [Module.finrank_prod,Module.finrank_self] at dim; simp; omega)
  let P : (ℝ × H) →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _
  let B := L.toContinuousLinearMap - A.comp P
  let b : ℝ × H → (Fin M.dim → ℝ) := (a ∘ P) + B
  have line (s : ℝ) : b (s,0) = a s := by
    have as : A s = s • A 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    change a s + (L (s,0) - A s) = a s
    rw [axis,as,sub_self,add_zero]
  have cb : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ b (s,0) := by
    filter_upwards [sm] with s h
    exact (h.comp (f := P) (s,0) P.contDiff.contDiffAt).add B.contDiff.contDiffAt
  have eb : fderiv ℝ b (t,0) = L.toContinuousLinearMap := by
    have da : DifferentiableAt ℝ a (P (t,0)) := sm.self_of_nhds.differentiableAt (by simp)
    unfold b
    rw [fderiv_add (da.comp (t,0) P.differentiableAt) B.differentiableAt,
      fderiv_comp _ da P.differentiableAt,P.hasFDerivAt.fderiv,B.hasFDerivAt.fderiv]
    change A.comp P + (L.toContinuousLinearMap - A.comp P) = _
    abel
  have ib : Function.Injective (fderiv ℝ b (t,0)) := by rw [eb]; exact L.injective
  have ct : ContinuousAt (fun s : ℝ => (s,(0:H))) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have ir : ∀ᶠ s in 𝓝 t, Function.Injective (fderiv ℝ b (s,0)) :=
    ct.eventually ((cb.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem ib))
  have tg : ∀ᶠ s in 𝓝 t, c.target ∈ 𝓝 (a s) :=
    sm.self_of_nhds.continuousAt.eventually (eventually_eventually_nhds.mpr (interior_target hi))
  refine ⟨c.symm ∘ b,?_⟩
  filter_upwards [cb,ir,tg,src,sm.eventually_nhds] with s ds rs ts cs ns
  have tar : c.target ∈ 𝓝 (b (s,0)) := by rw [line]; exact ts
  refine ⟨(congrArg c.symm (line s)).trans (c.left_inv cs),?_,(from_chart ds rs tar).2⟩
  have nt : ∀ᶠ p in 𝓝 (s,(0:H)), c.target ∈ 𝓝 (b p) :=
    ds.continuousAt.eventually (eventually_eventually_nhds.mpr tar)
  have np : ∀ᶠ p in 𝓝 (s,(0:H)), ContDiffAt ℝ ∞ a (P p) :=
    P.continuous.continuousAt.eventually ns
  filter_upwards [nt,np] with p tp ap
  have db : ContDiffAt ℝ ∞ b p := (ap.comp p P.contDiff.contDiffAt).add B.contDiff.contDiffAt
  exact ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) (γ t)).contMDiffAt tp).comp
    p db.contMDiffAt


def Near (M : Manifold) (γ : ℝ → M) (f : ℝ × H → M) (t : ℝ) :=
  ∀ᶠ x in 𝓝 t, Along M γ f x

lemma advance (dim : Module.finrank ℝ (ℝ × H) = M.dim)
    (hi : M.model.IsInteriorPoint (γ t)) {a b l r : ℝ}
    (ha : a ≤ t) (hb : t ≤ b) (hl : l < t) (hr : t < r)
    (hf : ∀ x ∈ Icc a t, Near M γ f x) (hg : ∀ x ∈ Icc t b, Near M γ g x) :
    ∃ (w : ℝ × H → M) (J : H ≃L[ℝ] H),
      (∀ p, p.1 ≤ l → w p = f p) ∧
      (∀ p, r ≤ p.1 → w p = g (transverse J p)) ∧
      ∀ x ∈ Icc a b, Near M γ w x := by
  have ft := hf t ⟨ha,le_rfl⟩
  have gt := hg t ⟨le_rfl,hb⟩
  obtain ⟨w,J,h₁,h₂,left,right⟩ := splice dim hi ft gt hl hr
  refine ⟨w,J,h₁,h₂,?_⟩
  intro x hx
  rcases lt_trichotomy x t with h|rfl|h
  · filter_upwards [hf x ⟨hx.1,h.le⟩,Iio_mem_nhds h] with u hu he
    exact left u (le_of_lt he) hu
  · filter_upwards [ft,gt] with u hu hv
    exact (le_total u x).elim (fun he => left u he hu) (fun he => right u he hv)
  · filter_upwards [hg x ⟨h.le,hx.2⟩,Ioi_mem_nhds h] with u hu he
    exact right u (le_of_lt he) hu

/-- Join prescribed endpoint charts along a compact interior subarc. -/
lemma bridge (dim : Module.finrank ℝ (ℝ × H) = M.dim)
    {a b l r : ℝ} (hl : l < a) (hab : a ≤ b) (hr : b < r)
    (inter : ∀ t ∈ Icc a b, M.model.IsInteriorPoint (γ t))
    (loc : ∀ t ∈ Icc a b, ∃ v : ℝ × H → M, Near M γ v t)
    (hf : ∀ x ∈ Icc l a, Near M γ f x) (hg : ∀ x ∈ Icc b r, Near M γ g x) :
    ∃ (w : ℝ × H → M) (J : H ≃L[ℝ] H),
      (∀ p, p.1 ≤ l → w p = f p) ∧
      (∀ p, r ≤ p.1 → w p = g (transverse J p)) ∧
      ∀ x ∈ Icc l r, Near M γ w x := by
  let C := fun v : ℝ × H → M => {s : Icc a b | Near M γ v s.val}
  have op (v) : IsOpen (C v) := by
    have e : C v = Subtype.val ⁻¹' interior {t | Along M γ v t} := by
      ext x
      exact mem_interior_iff_mem_nhds.symm
    rw [e]
    exact isOpen_interior.preimage continuous_subtype_val
  have cover : univ ⊆ ⋃ v, C v := by
    intro x _
    obtain ⟨v,hv⟩ := loc _ x.property
    exact mem_iUnion.mpr ⟨v,hv⟩
  obtain ⟨p,hp,mono,⟨N,hn⟩,pieces⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab op cover
  have step (n : ℕ) : ∃ w : ℝ × H → M, (∀ q, q.1 ≤ l → w q = f q) ∧
      ∀ x ∈ Icc l (p n).val, Near M γ w x := by
    induction n with
    | zero =>
      rw [hp]
      exact ⟨f,fun _ _ => rfl,hf⟩
    | succ n ih =>
      obtain ⟨w,hw,hd⟩ := ih
      obtain ⟨v,hv⟩ := pieces n
      have hx := (p n).property
      have hy := (p (n+1)).property
      have hv' : ∀ x ∈ Icc (p n).val (p (n+1)).val, Near M γ v x := by
        intro x h
        exact hv (a := ⟨x,hx.1.trans h.1,h.2.trans hy.2⟩) ⟨h.1,h.2⟩
      obtain ⟨u,_,hu,_,hd'⟩ := advance dim (inter _ hx) (hl.le.trans hx.1)
        (show (p n).val ≤ (p (n+1)).val from mono (Nat.le_succ n))
        (hl.trans_le hx.1) (hx.2.trans_lt hr) hd hv'
      exact ⟨u,fun q h => (hu q h).trans (hw q h),hd'⟩
  have fin := step N
  rw [hn N le_rfl] at fin
  obtain ⟨w,hw,hd⟩ := fin
  obtain ⟨u,J,hu,hj,hd'⟩ := advance dim (inter b ⟨hab,le_rfl⟩) (hl.le.trans hab) hr.le
    (hl.trans_le hab) hr hd hg
  exact ⟨u,J,fun q h => (hu q h).trans (hw q h),hj,hd'⟩


abbrev Cross (k : ℕ) := E k × E k
abbrev NormalFrame (k : ℕ) := (ℝ × E k) ≃L[ℝ] E (k+1)

def normalPart (L : NormalFrame k) : Box k →L[ℝ] E (k+1) :=
  L.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ ℝ (Cross k)).prod
    ((ContinuousLinearMap.snd ℝ (E k) (E k)).comp (ContinuousLinearMap.snd ℝ ℝ (Cross k))))

def tangentPart (k : ℕ) : Box k →L[ℝ] E k :=
  (ContinuousLinearMap.fst ℝ (E k) (E k)).comp (ContinuousLinearMap.snd ℝ ℝ (Cross k))

def startCoord (L : NormalFrame k) (p : Box k) : E (k+1) × E (k+1) :=
  (-North.point p.2.1,normalPart L p)

def first (a : Tube M (k+1) (k+1)) (L : NormalFrame k) : Box k → M :=
  a.ext ∘ startCoord L

lemma start_smooth (L : NormalFrame k) : ContDiff ℝ ∞ (startCoord L) :=
  (North.point_smooth.comp (tangentPart k).contDiff).neg.prodMk (normalPart L).contDiff

lemma start_deriv (L : NormalFrame k) (p u : Box k) :
    fderiv ℝ (startCoord L) p u =
      (-fderiv ℝ North.point p.2.1 u.2.1,normalPart L u) := by
  have h := ((North.point_smooth.differentiable (by simp) p.2.1).hasFDerivAt.comp p
    (tangentPart k).hasFDerivAt).neg.prodMk (normalPart L).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv u

lemma first_rank (a : Tube M (k+1) (k+1)) (L : NormalFrame k) (p : Box k)
    (hp : ‖normalPart L p‖ ≤ 1) :
    ContMDiffAt 𝓘(ℝ,Box k) M.model ∞ (first a L) p ∧
      Function.Injective (mfderiv 𝓘(ℝ,Box k) M.model (first a L) p) := by
  let x : Face (k+1) (k+1) :=
    (⟨-North.point p.2.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg,mem_sphere_zero_iff_norm.mp (North.point_mem _)])⟩,
      ⟨normalPart L p,mem_closedBall_zero_iff.mpr hp⟩)
  have ha : ContMDiffAt 𝓘(ℝ,E (k+1) × E (k+1)) M.model ∞ a.ext (startCoord L p) :=
    a.regular x
  refine ⟨ha.comp p (start_smooth L).contMDiff.contMDiffAt,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  unfold first at hu
  rw [mfderiv_comp p (ha.mdifferentiableAt (by simp))
    ((start_smooth L).contMDiff.mdifferentiable (by simp) p),mfderiv_eq_fderiv] at hu
  have hz := (congrArg (fun v : E (k+1) × E (k+1) =>
    mfderiv 𝓘(ℝ,E (k+1) × E (k+1)) M.model a.ext (startCoord L p) v)
    (start_deriv L p u).symm).trans hu
  have orth : inner ℝ x.1.val (-(fderiv ℝ North.point p.2.1 u.2.1)) = 0 := by
    change inner ℝ (-North.point p.2.1) _ = _
    rw [inner_neg_left,inner_neg_right,North.point_tangent,neg_zero,neg_zero]
  obtain ⟨hx,hn⟩ := a.immersion x _ (normalPart L u) orth hz
  have h0 : (u.1,u.2.2) = (0 : ℝ × E k) := L.injective (hn.trans (map_zero L).symm)
  exact Prod.ext (congrArg (fun z : ℝ × E k => z.1) h0)
    (Prod.ext (North.point_rank _ ((neg_eq_zero.mp hx).trans (map_zero _).symm))
      (congrArg (fun z : ℝ × E k => z.2) h0))

lemma south_origin (x : Sphere (k+1)) (hx : south x) :
    -North.point (0 : E k) = x.val := by
  ext i
  cases i using Fin.cases with
  | zero =>
    unfold south at hx
    simp [North.point,hx]
  | succ i =>
    have e : x.val i.succ = 0 := congrArg (fun z : E k => z i) (Collapse.polar_pole x hx)
    simp [North.point,e]

lemma start_patch (a : Tube M (k+1) (k+1)) (p : Sphere (k+1)) (hp : south p)
    {w : E (k+1)} {v ε : ℝ} (hw : ‖w‖ = 1) (hv : 0 < v) (he : 0 < ε)
    (eq : ∀ x ∈ Icc 0 ε, γ x = a.ext (p.val,(v*x) • w)) :
    ∃ (L : NormalFrame k) (s : ℝ), 0 < s ∧ s < 1/3 ∧
      ∀ t ∈ Icc (0:ℝ) s, Along M γ (first a L) t := by
  have hne : v • w ≠ 0 := smul_ne_zero hv.ne' (norm_ne_zero_iff.mp (by rw [hw]; simp))
  obtain ⟨i,hi⟩ : ∃ i, (v • w) i ≠ 0 := by
    by_contra! h
    apply hne
    ext i
    exact h i
  let ev : E (k+1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  obtain ⟨L,hL,_⟩ := Outgoing.complete_axis (H := E k) ev (v • w) hi (by simp [E])
  obtain ⟨s,hs,hmin⟩ := exists_between
    (show (0:ℝ) < min (min ε (1/v)) (1/3) by positivity)
  obtain ⟨hs',hthird⟩ := lt_min_iff.mp hmin
  obtain ⟨hse,hsv⟩ := lt_min_iff.mp hs'
  refine ⟨L,s,hs,hthird,?_⟩
  intro t ht
  have hen : normalPart L (t,0,0) = (v*t) • w := by
    change L (t,0) = _
    rw [hL,smul_smul,mul_comm]
  have hn : ‖normalPart L (t,0,0)‖ < 1 := by
    rw [hen,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hv.le ht.1),hw,mul_one,
      mul_comm]
    exact (lt_div_iff₀ hv).mp (ht.2.trans_lt hsv)
  refine ⟨?_,?_,(first_rank a L _ hn.le).2⟩
  · change a.ext (-North.point 0,normalPart L (t,0,0)) = _
    rw [south_origin p hp,hen,eq t ⟨ht.1,ht.2.trans hse.le⟩]
  · filter_upwards [(normalPart L).continuous.norm.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hn)] with p h using (first_rank a L p (le_of_lt h)).1

def reverseTime (z : ℝ × H) : ℝ × H := (1-z.1,z.2)

lemma reverse_smooth : ContDiff ℝ ∞ (reverseTime (H := H)) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

lemma reverse_rank (p : ℝ × H) : Function.Injective (fderiv ℝ reverseTime p) := by
  have e : (reverseTime (H := H)) ∘ reverseTime = id := by
    ext x <;> simp [reverseTime]
  have h := fderiv_comp p (reverse_smooth.differentiable (by simp) (reverseTime p))
    (reverse_smooth.differentiable (by simp) p)
  rw [e,fderiv_id] at h
  intro x y he
  exact (DFunLike.congr_fun h x).trans
    ((congrArg (fderiv ℝ reverseTime (reverseTime p)) he).trans (DFunLike.congr_fun h y).symm)

lemma end_patch {U : Set R.M} {γ : ℝ → R.M} (a : Outgoing.Model R O U γ k)
    {t : ℝ} (h : t ∈ Ioo (1-a.r) 1) : Along R.M γ (a.f ∘ reverseTime) t := by
  have hp : 0 < 1-t := sub_pos.mpr h.2
  have hq : 1-t < a.r := by linarith [h.1]
  have hn : ‖reverseTime (t,(0 : Cross k))‖ < a.r := by
    simp [reverseTime,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hp,hq,a.pos]
  obtain ⟨sm,hi⟩ := a.interior_regular _ hp hn
  refine ⟨(a.trace (1-t) ⟨hp.le,hq.le⟩).trans (by rw [sub_sub_cancel]),
    ?_,?_⟩
  · have h₁ : ∀ᶠ p in 𝓝 (t,(0:Cross k)), 0 < (reverseTime p).1 :=
      reverse_smooth.continuous.fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
    have h₂ : ∀ᶠ p in 𝓝 (t,(0:Cross k)), ‖reverseTime p‖ < a.r :=
      reverse_smooth.continuous.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn)
    filter_upwards [h₁,h₂] with p h₁' h₂'
    exact (a.interior_regular _ h₁' h₂').1.comp _ reverse_smooth.contMDiff.contMDiffAt
  rw [mfderiv_comp _ (sm.mdifferentiableAt (by simp))
    (reverse_smooth.contMDiff.mdifferentiable (by simp) _),mfderiv_eq_fderiv]
  exact hi.comp (reverse_rank _)


/-- A chart on a neighborhood of the axis, including prescribed formulas
in both end slabs. Rank is asserted at the axis, with a half-space model
at the last endpoint. -/
structure AxisData (R : Representative n A) (O U : Set R.M)
    (a : Tube R.M (k+1) (k+1)) (γ : ℝ → R.M) where
  out : Outgoing.Model R O U γ k
  L : NormalFrame k
  J : Cross k ≃L[ℝ] Cross k
  w : Box k → R.M
  l : ℝ
  r : ℝ
  small : 0 < l ∧ l < r ∧ r < 1 ∧ 1-out.r < r
  initial : ∀ p, p.1 ≤ l → w p = first a L p
  terminal : ∀ p, r ≤ p.1 → w p = out.f (1-p.1,J p.2)
  along : ∀ x ∈ Ico (0:ℝ) 1, Along R.M γ w x
  last : w (1,0,0) = γ 1

theorem axis_exists (R : Representative (2*k+1) A) {O U : Set R.M}
    (ho : O ⊆ bd R.M) {u : Fin m → Request R O k} {j : Fin m → ℕ}
    {D : ∀ i, Triv (target R) (u i).c.g (j i)}
    {b : Fin m → Tube R.M (k+1) (k+1)}
    {e : ∀ i, Extension (u i).c (D i) (b i)}
    (d : ArcData u b e) (i : Fin m) (hu : IsOpen U) (hU : spine d i ⊆ U) :
    Nonempty (AxisData R O U (b i) (d.arc i)) := by
  have hz : d.z i ∈ U := hU (Or.inr ⟨1,(d.path i).target⟩)
  obtain ⟨out⟩ := Outgoing.model_exists (k := k) R ho (d.outgoing i) (d.terminal i) hu hz
  obtain ⟨w,v,ε,hw,hv,hε,h⟩ := d.initial i
  obtain ⟨L,s,hs,hthird,hs'⟩ := start_patch (b i) (u i).pole (u i).mark hw hv hε h
  let l := s/4
  let a := s/2
  let c := 1-out.r/2
  let r := 1-out.r/4
  have lt : 0 < l := by unfold l; positivity
  have la : l < a := by unfold l a; linarith
  have ac : a < c := by unfold a c; linarith [out.short]
  have cr : c < r := by unfold c r; linarith [out.pos]
  have rt : r < 1 := by unfold r; linarith [out.pos]
  have oc : 1-out.r < c := by unfold c; linarith [out.pos]
  have sub : Icc a c ⊆ Ioo (0:ℝ) 1 := fun _ hx =>
    ⟨(lt.trans la).trans_le hx.1,hx.2.trans_lt (cr.trans rt)⟩
  have interior (x) (hx : x ∈ Icc a c) : R.M.model.IsInteriorPoint (d.arc i x) :=
    (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr (d.interior i x (sub hx))
  have dim : Module.finrank ℝ (ℝ × Cross k) = R.M.dim := by
    simp [Cross,E,Module.finrank_prod,R.dim]; omega
  have loc : ∀ x ∈ Icc a c, ∃ g : Box k → R.M, Near R.M (d.arc i) g x := by
    intro x hx
    have nh := Icc_mem_nhds (sub hx).1 (sub hx).2
    have hg := (OpenCoreArcs.Ranked.iff_good nh).mp
      (OpenCoreArcs.ranked_of_regular (R := R) zero_lt_one (d.intrinsic i)
        (d.smooth i) x (mem_of_mem_nhds nh))
    apply coordinates dim (interior x hx) _ hg.2
    filter_upwards [Ioo_mem_nhds (sub hx).1 (sub hx).2] with y hy
    exact (d.intrinsic i).contMDiffAt (Icc_mem_nhds hy.1 hy.2)
  have left : ∀ x ∈ Icc l a, Near R.M (d.arc i) (first (b i) L) x := by
    intro x hx
    exact Filter.eventually_of_mem (Icc_mem_nhds (lt.trans_le hx.1)
      (hx.2.trans_lt (half_lt_self hs))) hs'
  have right : ∀ x ∈ Icc c r, Near R.M (d.arc i) (out.f ∘ reverseTime) x := by
    intro x hx
    exact Filter.eventually_of_mem (Ioo_mem_nhds (oc.trans_le hx.1)
      (hx.2.trans_lt rt)) fun _ hy => end_patch out hy
  obtain ⟨F,J,hF,hG,hm⟩ := bridge dim la ac.le cr interior loc left right
  refine ⟨⟨out,L,J,F,l,r,⟨lt,la.trans (ac.trans cr),rt,oc.trans cr⟩,hF,hG,?_,?_⟩⟩
  · intro x hx
    rcases lt_or_ge x l with hxl|hxl
    · apply (hs' x ⟨hx.1,(hxl.trans la).le.trans (half_le_self hs.le)⟩).congr
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hxl)]
        with p hp using hF p (le_of_lt hp)
    rcases le_or_gt x r with hxr|hxr
    · exact Filter.Eventually.self_of_nhds (hm x ⟨hxl,hxr⟩)
    · apply ((end_patch out ⟨(oc.trans cr).trans hxr,hx.2⟩).adjust J).congr
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hxr)]
        with p hp using hG p (le_of_lt hp)
  · change F (1,0) = _
    rw [hG _ rt.le,transverse_axis]
    change out.f (1-1,0,0) = _
    rw [sub_self]
    exact out.origin


section Compact
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]

lemma injective_near {K : Set Y} (hk : IsCompact K) {F : Y → Z}
    (hi : InjOn F K) (hc : ∀ x ∈ K, ContinuousAt F x)
    (hl : ∀ x ∈ K, ∃ V ∈ 𝓝 x, InjOn F V) :
    ∃ V ∈ 𝓝ˢ K, InjOn F V := by
  let D := {p : Y × Y | F p.1 = F p.2 → p.1 = p.2}
  have sub : K ×ˢ K ⊆ interior D := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : F x = F y
    · obtain rfl : x = y := hi hx hy he
      obtain ⟨V,hv,h⟩ := hl x hx
      exact mem_of_superset (prod_mem_nhds hv hv) fun p hp => h hp.1 hp.2
    · have h : ContinuousAt (fun z : Y × Y => (F z.1,F z.2)) (x,y) :=
        ((hc x hx).comp continuousAt_fst).prodMk_nhds ((hc y hy).comp continuousAt_snd)
      filter_upwards [h.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (F x,F y) ∉ diagonal Z from he))] with p hp using fun e => (hp e).elim
  obtain ⟨u,v,hu,hv,h₁,h₂,h⟩ := generalized_tube_lemma hk hk isOpen_interior sub
  exact ⟨u ∩ v,(hu.inter hv).mem_nhdsSet.mpr (subset_inter h₁ h₂),
    fun x hx y hy => interior_subset (h (a := (x,y)) ⟨hx.1,hy.2⟩)⟩
end Compact

open Metric
def strip (k : ℕ) (δ : ℝ) : Set (Box k) :=
  Icc (0:ℝ) 1 ×ˢ closedBall 0 δ

def includeTime (z : Time × Cross k) : Box k := (z.1.val,z.2)

lemma include_cont : Continuous (includeTime (k := k)) :=
  continuous_fst.subtype_val.prodMk continuous_snd

lemma uniform_strip {P : Box k → Prop}
    (h : ∀ t : Time, ∀ᶠ p in 𝓝 (t,(0:Cross k)), P (includeTime p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ strip k δ, P p := by
  let V := {p : Time × Cross k | P (includeTime p)}
  have sub : (univ : Set Time) ×ˢ {(0:Cross k)} ⊆ interior V := by
    rintro ⟨t,x⟩ ⟨_,(hx : x = 0)⟩
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨_,v,_,hv,h₁,h₂,hn⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior sub
  obtain ⟨δ,hδ,hv'⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h₂ (mem_singleton _)))
  refine ⟨δ/2,half_pos hδ,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change (⟨t,ht⟩,x) ∈ V
  exact interior_subset (hn (a := (⟨t,ht⟩,x))
    ⟨h₁ (mem_univ _),hv' (closedBall_subset_ball (half_lt_self hδ) hx)⟩)

lemma uniform_inj {F : Box k → M}
    (h : Function.Injective (fun t : Time => F (t.val,0)))
    (hc : ∀ t : Time, ContinuousAt (F ∘ includeTime) (t,0))
    (hi : ∀ t : Time, ∃ V ∈ 𝓝 (t,(0:Cross k)), InjOn (F ∘ includeTime) V) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn F (strip k δ) := by
  let K := (univ : Set Time) ×ˢ {(0:Cross k)}
  have inj : InjOn (F ∘ includeTime) K := by
    rintro ⟨t,x⟩ ⟨_,(hx : x = 0)⟩ ⟨s,y⟩ ⟨_,(hy : y = 0)⟩ eq
    subst x; subst y
    exact Prod.ext (h (a₁ := t) (a₂ := s) eq) rfl
  obtain ⟨V,hv,hV⟩ := injective_near (isCompact_univ.prod isCompact_singleton) inj
    (by rintro ⟨t,x⟩ ⟨_,(hx : x = 0)⟩; subst x; exact hc t)
    (by rintro ⟨t,x⟩ ⟨_,(hx : x = 0)⟩; subst x; exact hi t)
  obtain ⟨δ,hδ,hh⟩ := uniform_strip (k := k)
    (P := fun p => ∀ t : Time, t.val = p.1 → (t,p.2) ∈ V) (by
      intro t
      filter_upwards [mem_nhdsSet_iff_forall.mp hv (t,0) ⟨mem_univ _,rfl⟩] with p hp
      intro s hs
      have : s = p.1 := Subtype.ext hs
      subst s
      exact hp)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy eq
  exact congrArg includeTime (hV (hh x hx ⟨x.1,hx.1⟩ rfl) (hh y hy ⟨y.1,hy.1⟩ rfl) eq)

namespace AxisData
variable {U : Set R.M} {γ : ℝ → R.M} {a : Tube R.M (k+1) (k+1)}
  (D : AxisData R O U a γ)

lemma center_eq (t : Time) : D.w (t.val,0) = γ t.val := by
  rcases t.property.2.eq_or_lt with e|h
  · rw [e]; exact D.last
  exact (D.along _ ⟨t.property.1,h⟩).1

def term (p : Box k) : Box k := (1-p.1,D.J p.2)

lemma term_cont : Continuous D.term :=
  (continuous_const.sub continuous_fst).prodMk (D.J.continuous.comp continuous_snd)

lemma term_inj : Function.Injective D.term := by
  intro x y e
  exact Prod.ext (sub_right_injective (congrArg Prod.fst e))
    (D.J.injective (congrArg Prod.snd e))

lemma near_end :
    ∀ᶠ p in 𝓝 ((1:Time),(0:Cross k)),
      D.w (includeTime p) = D.out.f (D.term (includeTime p)) ∧
      D.term (includeTime p) ∈ Outgoing.half k D.out.r := by
  have eq : D.term (includeTime ((1:Time),(0:Cross k))) = 0 := by
    simp [term,includeTime]
  have h : ∀ᶠ p in 𝓝 ((1:Time),(0:Cross k)), D.r < p.1.val :=
    continuous_fst.subtype_val.continuousAt.preimage_mem_nhds (Ioi_mem_nhds D.small.2.2.1)
  have c := (D.term_cont.comp include_cont).continuousAt (x := ((1:Time),(0:Cross k)))
  filter_upwards [h,c.preimage_mem_nhds (closedBall_mem_nhds_of_mem
    (show (D.term ∘ includeTime) ((1:Time),0) ∈ ball 0 D.out.r by rw [Function.comp_apply,eq]; exact mem_ball_self D.out.pos))] with p hr hp
  exact ⟨D.terminal _ hr.le,sub_nonneg.mpr p.1.property.2,hp⟩

lemma local_embedding (t : Time) :
    ContinuousAt (D.w ∘ includeTime) (t,0) ∧
    ∃ V ∈ 𝓝 (t,(0:Cross k)), InjOn (D.w ∘ includeTime) V := by
  have ii : Function.Injective (includeTime (k := k)) := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Box k => p.2) h)
  rcases t.property.2.eq_or_lt with e|h
  · have et : t = 1 := Subtype.ext e
    subst t
    have eq : D.w ∘ includeTime =ᶠ[𝓝 ((1:Time),0)] D.out.f ∘ (D.term ∘ includeTime) :=
      D.near_end.mono (fun _ h => h.1)
    have m : ∀ᶠ p in 𝓝 ((1:Time),(0:Cross k)),
        D.term (includeTime p) ∈ Outgoing.half k D.out.r := D.near_end.mono fun _ h => h.2
    have c := (D.term_cont.comp include_cont).continuousAt (x := ((1:Time),(0:Cross k)))
    refine ⟨ContinuousAt.congr ?_ eq.symm,_,D.near_end,?_⟩
    · exact (D.out.smooth.continuousOn _ m.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨c,m⟩)
    · intro x hx y hy he
      exact ii (D.term_inj (D.out.inj hx.2 hy.2 (hx.1.symm.trans (he.trans hy.1))))
  obtain ⟨_,sm,hi⟩ := D.along t.val ⟨t.property.1,h⟩
  have ds := sm.self_of_nhds
  have c : ContDiffAt ℝ ∞ (R.b.emb ∘ D.w) (t.val,0) :=
    ((R.b.regular.1 _).comp _ ds).contDiffAt
  have i : Function.Injective (fderiv ℝ (R.b.emb ∘ D.w) (t.val,0)) := by
    have e := mfderiv_comp _ (R.b.regular.1.mdifferentiable (by simp) _)
      (ds.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact fun x y h => hi (R.b.regular.2.2 _ ((DFunLike.congr_fun e x).symm.trans
      (h.trans (DFunLike.congr_fun e y))))
  obtain ⟨V,hv,hV⟩ := RelativeCore.injNear c i
  exact ⟨ds.continuousAt.comp (f := includeTime) (x := (t,0)) include_cont.continuousAt,
    includeTime ⁻¹' V,include_cont.continuousAt.preimage_mem_nhds hv,
    fun _ hx _ hy e => ii (hV hx hy (congrArg R.b.emb e))⟩

end AxisData


namespace AxisData
variable {U : Set R.M} {γ : ℝ → R.M} {a : Tube R.M (k+1) (k+1)}
  (D : AxisData R O U a γ)

def oldSphere (a : Tube R.M (k+1) (k+1)) :=
  range (fun x => attach a (x,CoreSpec.center _))

lemma first_meets (z : Box k) (hs : z.1 ≤ D.l)
    (hn : ‖normalPart D.L z‖ ≤ 1) (h : D.w z ∈ oldSphere a) :
    z.1 = 0 ∧ z.2.2 = 0 := by
  obtain ⟨x,hx⟩ := h
  rw [D.initial z hs] at hx
  let p : Face (k+1) (k+1) :=
    (⟨-North.point z.2.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg,mem_sphere_zero_iff_norm.mp (North.point_mem _)])⟩,
      ⟨normalPart D.L z,mem_closedBall_zero_iff.mpr hn⟩)
  have e : (x,CoreSpec.center _) = p := a.embedded.injective hx
  have he : D.L (z.1,z.2.2) = 0 := congrArg (fun y : Face (k+1) (k+1) => y.2.val) e.symm
  have h0 := D.L.injective (he.trans (map_zero D.L).symm)
  exact ⟨congrArg (fun y : ℝ × E k => y.1) h0,congrArg (fun y : ℝ × E k => y.2) h0⟩

lemma first_south (y : E k) (hy : ‖y‖ ≤ 1/2) :
    D.w (0,y,0) ∈ range (Collapse.southMap a) := by
  let x : Sphere (k+1) := ⟨-North.point y,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg,mem_sphere_zero_iff_norm.mp (North.point_mem _)])⟩
  have hx : x.val 0 ≤ 0 := by
    change -(North.point y 0) ≤ 0
    simp only [North.point,PiLp.toLp_apply,Fin.cons_zero]
    exact neg_nonpos.mpr (div_nonneg (by nlinarith [norm_nonneg y]) (by positivity))
  obtain ⟨v,hv⟩ := Collapse.lower_surj x hx
  refine ⟨v,?_⟩
  rw [D.initial _ D.small.1.le]
  change attach a (Collapse.lower k v,CoreSpec.center _) = a.ext (x.val,D.L (0,0))
  rw [hv,show D.L (0,0) = 0 from map_zero D.L]
  rfl

lemma avoid_near (avoid : ∀ t ∈ Ioc (0:ℝ) 1, γ t ∉ oldSphere a) (t : Time) :
    ∀ᶠ z in 𝓝 (t,(0:Cross k)), D.w (includeTime z) ∈ oldSphere a →
      (includeTime z).1 = 0 ∧ (includeTime z).2.2 = 0 := by
  rcases t.property.1.eq_or_lt with h|h
  · have hp : ∀ᶠ z in 𝓝 (t,(0:Cross k)), (includeTime z).1 < D.l :=
      include_cont.fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (h.symm.trans_lt D.small.1))
    have hn : ‖normalPart D.L (includeTime (t,0))‖ < 1 := by
      change ‖normalPart D.L (t.val,0)‖ < 1
      rw [← h,show ((0,0) : Box k) = 0 from rfl,map_zero,norm_zero]
      exact zero_lt_one
    filter_upwards [hp,((normalPart D.L).continuous.comp include_cont).norm.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hn)] with z hz h' using D.first_meets _ hz.le (le_of_lt h')
  · have cl : IsClosed (oldSphere a) := (isCompact_range (a.embedded.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
    have h0 : (D.w ∘ includeTime) (t,0) ∉ oldSphere a := by
      change D.w (t.val,0) ∉ _
      rw [D.center_eq]
      exact avoid _ ⟨h,t.property.2⟩
    filter_upwards [(D.local_embedding t).1.preimage_mem_nhds
      (cl.isOpen_compl.mem_nhds h0)] with z hz using fun hh => (hz hh).elim
end AxisData


lemma Along.nearby {f : ℝ × H → M} {t : ℝ} (h : Along M γ f t) :
    ∀ᶠ p in 𝓝 (t,(0:H)), ContMDiffAt 𝓘(ℝ,ℝ × H) M.model ∞ f p ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × H) M.model f p) := by
  let c := extChartAt M.model (f (t,0))
  have df := h.2.1.self_of_nhds
  have dc : ContMDiffAt M.model 𝓘(ℝ,Fin M.dim → ℝ) ∞ c (f (t,0)) := contMDiffAt_extChartAt
  have d := ((dc.comp _ df).contDiffAt.continuousAt_fderiv (by simp))
  have i : Function.Injective (fderiv ℝ (c ∘ f) (t,0)) := in_chart df h.2.2
  filter_upwards [h.2.1,d.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds i),
    df.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := M.model) (f (t,0)))]
    with p dp ip hp
  have dc' : ContMDiffAt M.model 𝓘(ℝ,Fin M.dim → ℝ) ∞ c (f p) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source M.model]; exact hp)
  have eq := mfderiv_comp p (dc'.mdifferentiableAt (by simp)) (dp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  refine ⟨dp,fun x y hxy => ?_⟩
  change Function.Injective (fderiv ℝ (c ∘ f) p) at ip
  exact ip ((DFunLike.congr_fun eq x).trans ((congrArg (mfderiv M.model
    𝓘(ℝ,Fin M.dim → ℝ) c (f p)) hxy).trans (DFunLike.congr_fun eq y).symm))

namespace AxisData
variable {U : Set R.M} {γ : ℝ → R.M} {a : Tube R.M (k+1) (k+1)}
  (D : AxisData R O U a γ)

def Good (p : Box k) : Prop :=
  D.w p ∈ U ∧
  (D.w p ∈ oldSphere a → p.1 = 0 ∧ p.2.2 = 0) ∧
  (D.r ≤ p.1 → ‖D.term p‖ < D.out.r) ∧
  (p.1 < 1 → D.w p ∈ R.M.model.interior R.M ∧
    ContMDiffAt 𝓘(ℝ,Box k) R.M.model ∞ D.w p ∧
    Function.Injective (mfderiv 𝓘(ℝ,Box k) R.M.model D.w p))

lemma term_bound (t : Time) (h : D.r ≤ t.val) :
    ‖D.term (t.val,0)‖ < D.out.r := by
  have h₁ : 1-t.val < D.out.r := by linarith [D.small.2.2.2]
  simp [term,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2),
    h₁,D.out.pos]

lemma terminal_good (p : Box k) (h : D.r < p.1) (hp : p.1 < 1)
    (ht : ‖D.term p‖ < D.out.r) :
    D.w p ∈ R.M.model.interior R.M ∧
    ContMDiffAt 𝓘(ℝ,Box k) R.M.model ∞ D.w p ∧
    Function.Injective (mfderiv 𝓘(ℝ,Box k) R.M.model D.w p) := by
  have pos : 0 < (D.term p).1 := sub_pos.mpr hp
  have ff := (D.out.face _ ⟨pos.le,mem_closedBall_zero_iff.mpr ht.le⟩).1
  have ew : D.w =ᶠ[𝓝 p] D.out.f ∘ D.term := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)]
      with q hq using D.terminal _ (le_of_lt hq)
  obtain ⟨sm,hi⟩ := D.out.interior_regular _ pos ht
  have st : ContDiff ℝ ∞ D.term :=
    reverse_smooth.comp (transverse D.J).contDiff
  have it : Function.Injective (fderiv ℝ D.term p) := by
    change Function.Injective (fderiv ℝ (reverseTime ∘ transverse D.J) p)
    rw [fderiv_comp _ (reverse_smooth.differentiable (by simp) _)
      (transverse D.J).differentiableAt,(transverse D.J).hasFDerivAt.fderiv]
    exact (reverse_rank _).comp (transverse D.J).injective
  refine ⟨?_,(sm.comp p st.contMDiff.contMDiffAt).congr_of_eventuallyEq ew,?_⟩
  · rw [ew.eq_of_nhds]
    exact (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr (mt ff.mp pos.ne')
  · rw [ew.mfderiv_eq,mfderiv_comp p (sm.mdifferentiableAt (by simp))
      (st.contMDiff.mdifferentiable (by simp) _),mfderiv_eq_fderiv]
    exact (tangentSpaceCast _ _ _).injective.comp (hi.comp it)

lemma good_near (hu : IsOpen U) (mem : ∀ t : Time, γ t.val ∈ U)
    (int : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ R.M.model.interior R.M)
    (avoid : ∀ t ∈ Ioc (0:ℝ) 1, γ t ∉ oldSphere a) (t : Time) :
    ∀ᶠ p in 𝓝 (t,(0:Cross k)), D.Good (includeTime p) := by
  have c := (D.local_embedding t).1
  have eu : (D.w ∘ includeTime) (t,0) = γ t.val := D.center_eq t
  have band : ∀ᶠ p in 𝓝 (t,(0:Cross k)), D.r ≤ (includeTime p).1 →
      ‖D.term (includeTime p)‖ < D.out.r := by
    rcases lt_or_ge t.val D.r with h|h
    · have ht : ∀ᶠ p in 𝓝 (t,(0:Cross k)), (includeTime p).1 < D.r :=
        include_cont.fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)
      exact ht.mono fun _ hx he => (not_lt_of_ge he hx).elim
    have ht : ∀ᶠ p in 𝓝 (t,(0:Cross k)), ‖D.term (includeTime p)‖ < D.out.r :=
      (D.term_cont.comp include_cont).norm.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (D.term_bound t h))
    exact ht.mono fun _ hx _ => hx
  have nearU := c.preimage_mem_nhds (hu.mem_nhds (show (D.w ∘ includeTime) (t,0) ∈ U by
    rw [eu]; exact mem t))
  rcases lt_or_ge D.r t.val with h|h
  · have ht : ∀ᶠ p in 𝓝 (t,(0:Cross k)), D.r < (includeTime p).1 :=
      include_cont.fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)
    filter_upwards [nearU,D.avoid_near avoid t,band,ht] with p m av b hr
    exact ⟨m,av,b,fun hp => D.terminal_good _ hr hp (b hr.le)⟩
  have ht : t.val ∈ Ico (0:ℝ) 1 := ⟨t.property.1,h.trans_lt D.small.2.2.1⟩
  have ne := c.preimage_mem_nhds ((R.M.model.isOpen_interior (n := ∞) (by simp)).mem_nhds
    (show (D.w ∘ includeTime) (t,0) ∈ R.M.model.interior R.M by rw [eu]; exact int _ ht))
  have nh := (include_cont.continuousAt (x := (t,(0:Cross k)))).eventually
    (D.along _ ht).nearby
  filter_upwards [nearU,D.avoid_near avoid t,band,ne,nh] with p m av b h₁ h₂
  exact ⟨m,av,b,fun _ => ⟨h₁,h₂⟩⟩

lemma width (hu : IsOpen U) (mem : ∀ t : Time, γ t.val ∈ U)
    (int : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ R.M.model.interior R.M)
    (avoid : ∀ t ∈ Ioc (0:ℝ) 1, γ t ∉ oldSphere a)
    (inj : Function.Injective (fun t : Time => γ t.val)) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn D.w (strip k δ) ∧ ∀ p ∈ strip k δ, D.Good p := by
  obtain ⟨r,hr,hi⟩ := uniform_inj (F := D.w)
    (by simpa only [D.center_eq] using inj)
    (fun t => (D.local_embedding t).1) (fun t => (D.local_embedding t).2)
  obtain ⟨s,hs,hg⟩ := uniform_strip (P := D.Good) (D.good_near hu mem int avoid)
  exact ⟨min r s,lt_min hr hs,hi.mono (prod_mono Subset.rfl
    (closedBall_subset_closedBall (min_le_left _ _))),
    fun p hp => hg _ ⟨hp.1,closedBall_subset_closedBall (min_le_right _ _) hp.2⟩⟩

end AxisData


structure Band (R : Representative n A) (O U : Set R.M)
    (a : Tube R.M (k+1) (k+1)) (γ : ℝ → R.M) extends AxisData R O U a γ where
  δ : ℝ
  positive : 0 < δ
  inj : InjOn w (strip k δ)
  good : ∀ p ∈ strip k δ, toAxisData.Good p

namespace Band
variable {U : Set R.M} {γ : ℝ → R.M} {a : Tube R.M (k+1) (k+1)}
  (B : Band R O U a γ)

lemma smooth : ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ B.w (strip k B.δ) := by
  intro x hx
  rcases hx.1.2.eq_or_lt with he|he
  · have hr := B.small.2.2.1.trans_eq he.symm
    let V : Set (Box k) := strip k B.δ ∩ {p | B.r < p.1}
    have hm : MapsTo B.term V (Outgoing.half k B.out.r) := by
      intro p hp
      exact ⟨sub_nonneg.mpr hp.1.1.2,mem_closedBall_zero_iff.mpr
        (((B.good p hp.1).2.2.1 (le_of_lt hp.2)).le)⟩
    have st : ContDiff ℝ ∞ B.term := reverse_smooth.comp (transverse B.J).contDiff
    have hv : V ∈ 𝓝[strip k B.δ] x :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr)))
    have hs := (B.out.smooth.comp st.contMDiff.contMDiffOn hm).congr
      (show EqOn B.w (B.out.f ∘ B.term) V from fun p h => B.terminal p (le_of_lt h.2))
    exact (hs x ⟨hx,hr⟩).mono_of_mem_nhdsWithin hv
  · exact ((B.good x hx).2.2.2 he).2.1.contMDiffWithinAt

lemma boundary (x : Box k) (hx : x ∈ strip k B.δ) : B.w x ∈ bd R.M ↔ x.1 = 1 := by
  rcases hx.1.2.eq_or_lt with he|he
  · have hr := (B.small.2.2.1.trans_eq he.symm).le
    have h : B.term x ∈ Outgoing.half k B.out.r :=
      ⟨sub_nonneg.mpr hx.1.2,mem_closedBall_zero_iff.mpr ((B.good x hx).2.2.1 hr).le⟩
    rw [B.terminal _ hr]
    exact iff_of_true ((B.out.face _ h).1.mpr (sub_eq_zero.mpr he.symm)) he
  exact iff_of_false ((R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
    ((B.good x hx).2.2.2 he).1) he.ne

def sheetCoord (s : ℝ) (p : Time × Disk k) : Box k := (p.1.val,s • (-p.2.val),0)

lemma sheet_mem {s : ℝ} (hs : 0 < s) (hδ : s ≤ B.δ) (p : Time × Disk k) :
    sheetCoord s p ∈ strip k B.δ := by
  refine ⟨p.1.property,mem_closedBall_zero_iff.mpr ?_⟩
  change ‖(s • (-p.2.val),(0 : E k))‖ ≤ _
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,norm_neg,
    Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp p.2.property)).trans hδ

def sheet (s : ℝ) (hs : 0 < s) (hδ : s ≤ B.δ) : C(Time × Disk k,R.M) :=
  ⟨B.w ∘ sheetCoord s,B.smooth.continuousOn.comp_continuous
    (by unfold sheetCoord; fun_prop) (B.sheet_mem hs hδ)⟩

lemma sheet_inj {s : ℝ} (hs : 0 < s) (hδ : s ≤ B.δ) :
    Function.Injective (B.sheet s hs hδ) := by
  intro x y h
  have e := B.inj (B.sheet_mem hs hδ x) (B.sheet_mem hs hδ y) h
  exact Prod.ext (Subtype.ext (congrArg (fun p : Box k => p.1) e))
    (Subtype.ext (neg_injective (smul_right_injective (E k) hs.ne' (congrArg (fun p : Box k => p.2.1) e))))

lemma patch {s : ℝ} (hs : 0 < s) (hδ : s ≤ B.δ) (half : s ≤ 1/2)
    (h : Handle R O k) (c : Time → R.M) (ec : ∀ t : Time, c t = γ t.val)
    (face : ∀ x : Disk k, cap h x.val = B.out.f (0,s • B.J (-x.val,0)))
    (ann : ∀ y : E k, 1/2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
      h.disk (y,0) ∈ range (Collapse.southMap a) ∪ range (B.sheet s hs hδ)) :
    Nonempty (Collapse.Patch a h c) := by
  apply Collapse.patch_of_sheet a h c (B.sheet s hs hδ) (B.sheet_inj hs hδ)
  · intro x
    apply B.first_south (s • (-x.val))
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp x.property)).trans half
  · intro t x hx
    have hm : B.w (sheetCoord s (t,x)) ∈ AxisData.oldSphere a := by
      obtain ⟨y,hy⟩ := hx
      exact ⟨Collapse.lower k y,hy⟩
    exact Subtype.ext (((B.good _ (B.sheet_mem hs hδ (t,x))).2.1 hm).1)
  · intro t
    change B.w (t.val,s • (-(0 : E k)),0) = _
    rw [neg_zero,smul_zero,ec]
    exact B.center_eq t
  · intro x
    change B.w (1,s • (-x.val),0) = _
    rw [B.terminal _ B.small.2.2.1.le,sub_self,face,← map_smul]
    simp
  · exact ann

end Band

theorem band_exists (R : Representative (2*k+1) A) {O U : Set R.M}
    (ho : O ⊆ bd R.M) {u : Fin m → Request R O k} {j : Fin m → ℕ}
    {D : ∀ i, Triv (target R) (u i).c.g (j i)}
    {b : Fin m → Tube R.M (k+1) (k+1)}
    {e : ∀ i, Extension (u i).c (D i) (b i)}
    (d : ArcData u b e) (i : Fin m) (hu : IsOpen U) (hU : spine d i ⊆ U) :
    Nonempty (Band R O U (b i) (d.arc i)) := by
  obtain ⟨a⟩ := axis_exists R ho d i hu hU
  have path (t : Time) : d.arc i t.val ∈ U := hU (Or.inr ⟨t,d.track i t⟩)
  have int (t) (ht : t ∈ Ico (0:ℝ) 1) : d.arc i t ∈ R.M.model.interior R.M := by
    rcases ht.1.eq_or_lt with h|h
    · subst t
      have eq : d.arc i 0 = attach (b i) ((u i).pole,CoreSpec.center _) :=
        (d.track i 0).symm.trans (d.path i).source
      rw [eq]
      exact (b i).inside _
    exact (R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr (d.interior i t ⟨h,ht.2⟩)
  have av (t) (ht : t ∈ Ioc (0:ℝ) 1) : d.arc i t ∉ AxisData.oldSphere (b i) := by
    rintro ⟨x,hx⟩
    exact d.avoid i i t x ht hx.symm
  have inj : Function.Injective (fun t : Time => d.arc i t.val) := fun x y h =>
    congrArg Prod.snd (d.joint (a₁ := (i,x)) (a₂ := (i,y)) h)
  obtain ⟨δ,hδ,hi,hg⟩ := a.width hu path int av inj
  exact ⟨⟨a,δ,hδ,hi,hg⟩⟩


variable {U : Set R.M} {γ : ℝ → R.M} {a : Tube R.M (k+1) (k+1)}

/-- The transverse coordinates of the outgoing chart can still be
changed on the second summand. The first summand fixes the end cap. -/
structure Scale (B : Band R O U a γ) where
  s : ℝ
  pos : 0 < s
  small : s ≤ B.δ
  half : s ≤ 1/2
  E' : Cross k ≃L[ℝ] Cross k
  fixed : ∀ y, E' (y,0) = (-y,0)
  L : Box k ≃L[ℝ] Box k
  eq : ∀ p, L p = (s*p.1,s • B.J (E' p.2))
  fits : MapsTo L (Outgoing.half k 2) (Outgoing.half k (B.out.r/2))
  strip_mem : ∀ p ∈ box k, (1-s*p.1,s • E' p.2) ∈ strip k B.δ
  terminal : ∀ p ∈ box k, B.r < 1-s*p.1

namespace Scale
variable {B : Band R O U a γ} (S : Scale B)

lemma exists_small (B : Band R O U a γ) (J : Cross k ≃L[ℝ] Cross k)
    (hJ : ∀ y, J (y,0) = (-y,0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Scale B, S.s < ε ∧ S.E' = J := by
  let b := ‖J.toContinuousLinearMap‖*2 + 1
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < 1-B.r := sub_pos.mpr B.small.2.2.1
  have hd := B.positive
  obtain ⟨s,L,hs,hm,eq,fit⟩ := B.out.rescale (J.trans B.J)
    (show 0 < min ε (min B.δ (min (1/2) (min ((1-B.r)/2) (B.δ/b)))) by positivity)
  simp only [lt_min_iff] at hm
  obtain ⟨he,hδ,hhalf,hend,hn⟩ := hm
  have term (p : Box k) (hp : p ∈ box k) : B.r < 1-s*p.1 := by
    have hh := mul_lt_mul_of_pos_left hp.2.1 hs
    linarith
  refine ⟨⟨s,hs,hδ.le,hhalf.le,J,hJ,L,eq,fit,?_,term⟩,he,rfl⟩
  intro p hp
  have br := B.small.1.trans B.small.2.1
  refine ⟨⟨(br.trans (term p hp)).le,sub_le_self _ (mul_nonneg hs.le hp.1)⟩,
    mem_closedBall_zero_iff.mpr ?_⟩
  change ‖s • J p.2‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  apply le_trans _ ((lt_div_iff₀ hb).mp hn).le
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hp' : ‖p.2‖ ≤ 2 := by
    rw [Prod.norm_def]
    exact max_le hp.2.2.1.le hp.2.2.2.le
  exact ((J.toContinuousLinearMap.le_opNorm p.2).trans
    (mul_le_mul_of_nonneg_left hp' (norm_nonneg _))).trans
      (le_add_of_nonneg_right zero_le_one)

def chart : Box k → R.M := B.out.f ∘ S.L

lemma data :
    regular R S.chart (box k) ∧
    ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ S.chart (box k) ∧
    (∀ p ∈ box k, (S.chart p ∈ bd R.M ↔ p.1 = 0) ∧ (p.1 = 0 → S.chart p ∈ O)) ∧
    ∀ p ∈ box k, S.chart p ∈ B.out.inner := by
  apply B.out.chart_data S.L _ S.fits
  intro p
  rw [S.eq]
  exact mul_eq_zero.trans (or_iff_right S.pos.ne')

lemma in_band (p : Box k) (hp : p ∈ box k) :
    S.chart p = B.w (1-S.s*p.1,S.s • S.E' p.2) := by
  rw [B.terminal _ (S.terminal p hp).le,chart,Function.comp_apply,S.eq]
  simp

lemma cap_eq (y : E k) :
    S.chart (0,y,0) = B.out.f (0,S.s • B.J (-y,0)) := by
  rw [chart,Function.comp_apply,S.eq]
  simp [S.fixed]

lemma center : S.chart 0 = γ 1 := by
  rw [chart,Function.comp_apply,map_zero,B.out.origin]

lemma excludes (z : Box k) (hz : z ∈ strip k B.δ) (he : z.1 ≤ 1-2*S.s)
    (p : Box k) (hp : p ∈ box k) : S.chart p ≠ B.w z := by
  rw [S.in_band p hp]
  intro e
  have eq := congrArg (fun q : Box k => q.1) (B.inj (S.strip_mem p hp) hz e)
  change 1-S.s*p.1 = z.1 at eq
  linarith [mul_lt_mul_of_pos_left hp.2.1 S.pos]

end Scale


/-- On the open part of a full-dimensional parametrization no separate
openness hypothesis is needed. -/
lemma image_open {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (f : D → M) {V : Set D} (hv : IsOpen V)
    (dim : Module.finrank ℝ D = M.dim)
    (rank : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ,D) M.model ∞ f x ∧
      Function.Injective (mfderiv 𝓘(ℝ,D) M.model f x)) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let c := extChartAt M.model (f x)
  obtain ⟨hf,hi⟩ := rank x hx
  have dc : ContMDiffAt M.model 𝓘(ℝ,Fin M.dim → ℝ) ∞ c (f x) := contMDiffAt_extChartAt
  have d : ContDiffAt ℝ ∞ (c ∘ f) x := (dc.comp _ hf).contDiffAt
  have eq : Module.finrank ℝ D = Module.finrank ℝ (Fin M.dim → ℝ) := by simpa using dim
  have sur : Function.Surjective (fderiv ℝ (c ∘ f) x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
      (f := (fderiv ℝ (c ∘ f) x).toLinearMap)).mp (in_chart hf hi)
  have nh := (d.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr sur)
  have src : c.source ∈ 𝓝 (f x) := extChartAt_source_mem_nhds _
  have m : (c ∘ f) '' (V ∩ f ⁻¹' c.source) ∈ 𝓝 (c (f x)) := by
    change _ ∈ 𝓝 ((c ∘ f) x)
    rw [← nh]
    exact image_mem_map (inter_mem (hv.mem_nhds hx) (hf.continuousAt.preimage_mem_nhds src))
  filter_upwards [src,dc.continuousAt.preimage_mem_nhds m] with y hy h
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz.1,c.injOn hz.2 hy he⟩


/-- Remaining local construction in the joining coordinates. The enlarged
normal disk leaves room for the radial collar of the active region. -/
structure Bend (B : Band R O U a γ) where
  S : Scale B
  radius : Radius
  P : Coord k → R.M
  δ : ℝ
  hd : 0 < δ
  r : ℝ
  s : ℝ
  small : 0 < r ∧ r < s ∧ s < 1
  cont : ContinuousOn P (Collar.wide k δ)
  inj : InjOn P (Collar.wide k δ)
  smooth : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ P (region k)
  reg : regular R P (region k)
  neat : ∀ p ∈ Collar.wide k δ, P p ∈ bd R.M ↔ ‖p.1‖ = 1
  standard : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ∀ p : Block k, t < ‖p.1.val‖ → P (pos p) = S.chart (roundAt p)
  rank : ∀ p ∈ Collar.band k s δ, ContMDiffAt 𝓘(ℝ,Coord k) R.M.model ∞ P p ∧
    Function.Injective (mfderiv 𝓘(ℝ,Coord k) R.M.model P p)
  endPart : ∀ p ∈ Collar.wide k δ, r ≤ ‖p.1‖ → P p ∈ B.out.inner
  avoid : ∀ p ∈ box k, S.chart p ∉ P '' Collar.band k s δ
  inside : P '' Collar.wide k δ ⊆ U
  ann : ∀ y : E k, 1/2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
    P (y,0) ∈ range (Collapse.southMap a) ∪ range (B.sheet S.s S.pos S.small)
  agree : ∀ y : E k, ‖y‖ ≤ 1/2 → ∀ v : Disk (k+1),
    P (y,v.val) = (reduceTube a radius).ext (North.point y,v.val)

def bendingStatement : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} (k : ℕ), 3 ≤ k →
    ∀ (R : Representative (2*k+1) A) (O U : Set R.M),
    O ⊆ bd R.M → IsOpen U → Disjoint (bd R.M \ O) U →
    ∀ (a : Tube R.M (k+1) (k+1)) (γ : ℝ → R.M) (B : Band R O U a γ),
    AxisData.oldSphere a ⊆ U → Nonempty (Bend B)

theorem of_bending (build : bendingStatement) : tubesStatement := by
  apply simultaneous
  intro X A k hk R O ho hc m u j D b e d i U hu sub
  let V := U ∩ (bd R.M \ O)ᶜ
  have hv : IsOpen V := hu.inter hc.isOpen_compl
  have safe : Disjoint (bd R.M \ O) V := disjoint_left.mpr fun _ h h' => h'.2 h
  have sub' : spine d i ⊆ V := fun _ h =>
    ⟨sub h,fun hx => disjoint_left.mp (spine_safe d i) hx h⟩
  obtain ⟨B⟩ := band_exists R ho d i hv sub'
  obtain ⟨T⟩ := build k hk R O V ho hv safe (b i) (d.arc i) B (fun _ h => sub' (Or.inl h))
  obtain ⟨reg,smooth,bdry,inner⟩ := T.S.data
  let h : Handle R O k :=
    ⟨T.S.chart,reg,bdry,T.P,T.reg,fun p => T.neat _ (Collar.pos_mem T.hd p),T.standard⟩
  have op : IsOpen (T.P '' Collar.band k T.s T.δ) :=
    image_open T.P (isOpen_ball.prod isOpen_ball)
      (by simp [Coord,E,Module.finrank_prod,R.dim]; omega) T.rank
  have caps (x : Disk k) : cap h x.val ∈ B.out.inner := by
    have hx := mem_closedBall_zero_iff.mp x.property
    exact inner (0,x.val,0) ⟨le_rfl,by norm_num,by dsimp; linarith,by simp⟩
  have off : Disjoint (bd R.M) (T.P '' Collar.band k T.s T.δ) := by
    rw [disjoint_left]
    rintro _ hy ⟨p,hp,rfl⟩
    have lt := (mem_ball_zero_iff.mp hp.1).trans T.small.2.2
    exact lt.ne ((T.neat p ⟨mem_closedBall_zero_iff.mpr lt.le,
      ball_subset_closedBall hp.2⟩).mp hy)
  obtain ⟨N,hn⟩ := Collar.neighborhood h T.P B.out.endChart inner T.hd T.small
    T.cont T.inj (fun _ => rfl) op T.endPart caps off T.avoid safe T.inside B.out.support
  obtain ⟨P⟩ := B.patch T.S.pos T.S.small T.S.half h (d.path i) (d.track i)
    (fun x => T.S.cap_eq x.val) T.ann
  have endpt : d.z i = cap h 0 :=
    (d.path i).target.symm.trans ((d.track i 1).trans T.S.center.symm)
  exact Collapse.local_of_patch d i U T.radius h endpt T.agree T.smooth smooth N
    (hn.trans inter_subset_left) P

end ArcJoin
end Reduction
end IndexGeometry.TOP08.OpenCore

namespace IndexGeometry.TOP08.OpenCore
open CoreSpec NormalSpec NormalMapSpec OpenCoreSpec OpenCoreArcSpec
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
variable {k n m q r j : ℕ} {X : TopCat.{0}} {A : Oriented X}
variable {R : Representative n A} {O : Set R.M}
namespace Reduction
open RelativeCore Set Filter Metric
namespace ArcJoin
variable {U : Set R.M} {γ : ℝ → R.M} {a : Tube R.M (k+1) (k+1)}
  {B : Band R O U a γ}

namespace Rim

/-- Extend the prescribed round formula to the extra normal collar.
The length of the first two components recovers the radial normal variable. -/
def round (p : Coord k) : Box k :=
  let r := ‖p.1‖ ^ 2
  let a := 1 + p.2 0 / 4
  (a * (1-r)/(1+r), (2*a/(1+r)) • p.1,
    WithLp.toLp 2 (fun i => p.2 i.succ / 4))

def len (z : Box k) := Real.sqrt (z.1^2 + ‖z.2.1‖^2)

def back (z : Box k) : Coord k :=
  ((len z + z.1)⁻¹ • z.2.1, WithLp.toLp 2
    (Fin.cons (4*(len z-1)) (fun i => 4*z.2.2 i)))

lemma bounds (p : Coord k) (hp : p ∈ rimDomain k) :
    0 < 1+p.2 0/4 ∧ round p ∈ box k ∧ ((round p).1 = 0 ↔ ‖p.1‖ = 1) := by
  let v : E k := WithLp.toLp 2 (fun i => p.2 i.succ)
  have eq : ‖p.2‖ ^ 2 = (p.2 0)^2 + ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq v]
  have h : ‖p.2‖ ^ 2 ≤ (5/4:ℝ)^2 := by nlinarith [norm_nonneg p.2,hp.2]
  have hv : ‖v‖ ≤ 5/4 := by nlinarith [sq_nonneg (p.2 0)]
  have c : (p.2 0)^2 ≤ (5/4:ℝ)^2 := by nlinarith [sq_nonneg ‖v‖]
  let a := 1+p.2 0/4
  have ha : 0 < a := by unfold a; nlinarith
  have ha' : a < 2 := by unfold a; nlinarith
  let t := ‖p.1‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht' : t ≤ 1 := hp.1
  have den : 0 < 1 + t^2 := by positivity
  refine ⟨ha,?_,?_⟩
  · change 0 ≤ a * (1-t^2)/(1+t^2) ∧ a * (1-t^2)/(1+t^2) < 2 ∧
      ‖(2*a/(1+t^2)) • p.1‖ < 2 ∧ _
    refine ⟨div_nonneg (mul_nonneg ha.le (by nlinarith)) den.le,?_,?_,?_⟩
    · rw [div_lt_iff₀ den]
      nlinarith [mul_nonneg ha.le (sq_nonneg t)]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div,div_lt_iff₀ den]
      change 2*a*t < _
      nlinarith [mul_le_mul_of_nonneg_left (show 2*t ≤ 1+t^2 by nlinarith [sq_nonneg (t-1)]) ha.le,
        mul_lt_mul_of_pos_right ha' den]
    · have e : (round p).2.2 = (4:ℝ)⁻¹ • v := by
        ext i
        simp [round,v,div_eq_inv_mul]
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      linarith
  · change a*(1-t^2)/(1+t^2) = 0 ↔ t = 1
    rw [div_eq_zero_iff,mul_eq_zero,or_iff_right ha.ne',or_iff_left den.ne']
    constructor <;> intro <;> nlinarith

lemma len_round (p : Coord k) (hp : p ∈ rimDomain k) :
    len (round p) = 1+p.2 0/4 := by
  have ha := (bounds p hp).1
  have e : (round p).1 ^ 2 + ‖(round p).2.1‖ ^ 2 = (1+p.2 0/4)^2 := by
    simp only [round,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have hd : 0 < 1 + ‖p.1‖ ^ 2 := by positivity
    field_simp
    ring
  rw [len,e,Real.sqrt_sq ha.le]

lemma inv (p : Coord k) (hp : p ∈ rimDomain k) : back (round p) = p := by
  have h := (bounds p hp).1
  unfold back
  rw [len_round p hp]
  apply Prod.ext
  · simp only [round]
    rw [smul_smul]
    have hh : 0 < 1 + ‖p.1‖^2 := by positivity
    have he : 1+p.2 0/4 + (1+p.2 0/4)*(1-‖p.1‖^2)/(1+‖p.1‖^2) =
        2*(1+p.2 0/4)/(1+‖p.1‖^2) := by field_simp; ring
    rw [he,inv_mul_cancel₀ (by positivity),one_smul]
  · ext i
    cases i using Fin.cases <;> simp [round] <;> ring

lemma smooth : ContDiff ℝ ∞ (round (k := k)) := by
  have hs : ContDiff ℝ ∞ (fun p : Coord k => 1 + p.2 0 / 4) :=
    contDiff_const.add (((contDiff_piLp_apply 2).comp contDiff_snd).div_const _)
  have ht : ContDiff ℝ ∞ (fun p : Coord k => ‖p.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have hd (p : Coord k) : 1+‖p.1‖^2 ≠ 0 := by positivity
  refine ((hs.mul (contDiff_const.sub ht)).div (contDiff_const.add ht) hd).prodMk
    ((((contDiff_const.mul hs).div (contDiff_const.add ht) hd).smul contDiff_fst).prodMk ?_)
  rw [contDiff_euclidean]
  intro i
  exact ((contDiff_piLp_apply 2).comp contDiff_snd).div_const _

lemma smooth_back (p : Coord k) (hp : p ∈ rimDomain k) :
    ContDiffAt ℝ ∞ back (round p) := by
  have ha := (bounds p hp).1
  have hl : ContDiffAt ℝ ∞ len (round p) := by
    apply ((contDiffAt_fst.pow 2).add ((contDiffAt_fst.comp _ contDiffAt_snd).norm_sq ℝ)).sqrt
    intro h
    have e := len_round p hp
    simp only [Function.comp_apply] at h
    rw [len,h,Real.sqrt_zero] at e
    exact ha.ne e
  have hd : len (round p) + (round p).1 ≠ 0 := by
    rw [len_round p hp]
    exact (add_pos_of_pos_of_nonneg ha (bounds p hp).2.1.1).ne'
  refine (((hl.add contDiffAt_fst).inv hd).smul
    (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk ?_
  rw [contDiffAt_euclidean]
  intro i
  cases i using Fin.cases with
  | zero => exact contDiffAt_const.mul (hl.sub contDiffAt_const)
  | succ i => exact contDiffAt_const.mul ((contDiffAt_piLp_apply 2).comp _
      (contDiffAt_snd.comp _ contDiffAt_snd))

end Rim

lemma ball_unique {d : ℕ} {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall (0 : E d) r) := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  exact ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)⟩

lemma unique_rim (k : ℕ) : UniqueDiffOn ℝ (rimDomain k) := by
  have eq : rimDomain k = closedBall 0 1 ×ˢ closedBall 0 (5/4) := by
    ext; simp [rimDomain]
  rw [eq]
  exact (ball_unique zero_lt_one).prod (ball_unique (by norm_num))

def Full (M : Manifold) {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : D → M) (p : D) : Prop :=
  ContMDiffAt 𝓘(ℝ,D) M.model ∞ f p ∧ Function.Injective (mfderiv 𝓘(ℝ,D) M.model f p)

def FullOn (M : Manifold) (f : Coord k → M) (V : Set (Coord k)) (p : Coord k) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ,Coord k) M.model ∞ f V p ∧
    Function.Injective (mfderivWithin 𝓘(ℝ,Coord k) M.model f V p)

section FullRank
variable {M : Manifold} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f : Coord k → M} {p : Coord k} {V : Set (Coord k)}

lemma Full.within (h : Full M f p) (u : UniqueDiffWithinAt ℝ V p) :
    FullOn M f V p := by
  refine ⟨h.1.contMDiffWithinAt,?_⟩
  rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr u)
    (h.1.mdifferentiableAt (by simp))]
  exact h.2

lemma FullOn.at_point (h : FullOn M f V p) (u : V ∈ 𝓝 p) :
    Full M f p := by
  refine ⟨h.1.contMDiffAt u,?_⟩
  rw [← mfderivWithin_of_mem_nhds u]
  exact h.2

lemma Full.congr {f g : D → M} {x : D} (h : Full M f x) (e : g =ᶠ[𝓝 x] f) :
    Full M g x := by
  refine ⟨h.1.congr_of_eventuallyEq e,?_⟩
  rw [e.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).injective.comp h.2

lemma Full.comp {g : D → M} {φ : Coord k → D}
    (h : Full M g (φ p)) (d : ContDiffAt ℝ ∞ φ p)
    (i : Function.Injective (fderiv ℝ φ p)) : Full M (g ∘ φ) p := by
  refine ⟨h.1.comp p d.contMDiffAt,?_⟩
  rw [mfderiv_comp p (h.1.mdifferentiableAt (by simp))
    (d.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  exact h.2.comp i

lemma FullOn.comp {φ : Coord k → Coord k} {W : Set (Coord k)}
    (h : FullOn M f W (φ p)) (d : ContDiff ℝ ∞ φ)
    (i : Function.Injective (fderiv ℝ φ p)) (m : MapsTo φ V W)
    (u : UniqueDiffWithinAt ℝ V p) : FullOn M (f ∘ φ) V p := by
  have d' : ContMDiffWithinAt 𝓘(ℝ,Coord k) 𝓘(ℝ,Coord k) ∞ φ V p :=
    d.contMDiff.contMDiffAt.contMDiffWithinAt
  have ud := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr u
  refine ⟨h.1.comp p d' m,?_⟩
  rw [mfderivWithin_comp p (h.1.mdifferentiableWithinAt (by simp))
    (d'.mdifferentiableWithinAt (by simp)) m ud,
    mfderivWithin_eq_mfderiv ud (d.contMDiff.mdifferentiable (by simp) p),mfderiv_eq_fderiv]
  exact h.2.comp i

lemma full_of_inv (h : ContMDiffWithinAt 𝓘(ℝ,Coord k) M.model ∞ f V p)
    (u : UniqueDiffWithinAt ℝ V p) (hp : p ∈ V)
    (g : M → Coord k) (hg : ContMDiffAt M.model 𝓘(ℝ,Coord k) ∞ g (f p))
    (eg : g ∘ f =ᶠ[𝓝[V] p] id) : FullOn M f V p := by
  have e := mfderiv_comp_mfderivWithin p (hg.mdifferentiableAt (by simp))
    (h.mdifferentiableWithinAt (by simp)) (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr u)
  rw [mfderivWithin_eq_fderivWithin,eg.fderivWithin_eq (eg.eq_of_nhdsWithin hp),
    fderivWithin_id u] at e
  refine ⟨h,fun x y he => ?_⟩
  exact (DFunLike.congr_fun e x).trans
    ((congrArg (mfderiv M.model 𝓘(ℝ,Coord k) g (f p)) he).trans (DFunLike.congr_fun e y).symm)

end FullRank

lemma regular_of_full (f : Coord k → R.M)
    (h : ∀ p ∈ region k, FullOn R.M f (region k) p)
    (hi : InjOn f (region k)) : regular R f (region k) := by
  have hf : ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ f (region k) := fun p hp => (h p hp).1
  have : CompactSpace ↥(region k) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨contMDiffOn_iff_contDiffOn.mp (R.b.regular.1.comp_contMDiffOn hf),
    (hf.continuousOn.domRestrict.isClosedEmbedding
      (fun x y e => Subtype.ext (hi x.property y.property e))).isEmbedding,?_⟩
  intro p hp
  have u : UniqueDiffOn ℝ (region k) :=
    (ball_unique zero_lt_one).prod (ball_unique zero_lt_one)
  have e := mfderiv_comp_mfderivWithin p (R.b.regular.1.mdifferentiable (by simp) _)
    ((hf p hp).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (u p hp))
  rw [mfderivWithin_eq_fderivWithin] at e
  exact fun x y he => (h p hp).2 (R.b.regular.2.2 _
    ((DFunLike.congr_fun e x).symm.trans (he.trans (DFunLike.congr_fun e y))))

namespace Curve
abbrev Frames (k : ℕ) := ℝ → E (k+1) →L[ℝ] (ℝ × E k)
abbrev PathMap (k : ℕ) := E k × ℝ → ℝ × E k

def turn (A : Frames k) (p : Coord k) : (E k × ℝ) × E k :=
  ((p.1, (A ‖p.1‖ p.2).1), (A ‖p.1‖ p.2).2)

def sweep (F : PathMap k) (p : (E k × ℝ) × E k) : Box k :=
  ((F p.1).1,(F p.1).2,p.2)

def bend (F : PathMap k) (A : Frames k) : Coord k → Box k := sweep F ∘ turn A

lemma bend_zero (F : PathMap k) (A : Frames k) (y : E k) :
    bend F A (y,0) = ((F (y,0)).1,(F (y,0)).2,0) := by
  simp [bend,sweep,turn]

lemma turn_smooth {A : Frames k} (da : ContDiff ℝ ∞ A) {p : Coord k} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (turn A) p := by
  have df : ContDiffAt ℝ ∞ (fun z : Coord k => A ‖z.1‖ z.2) p :=
    (da.contDiffAt.comp p (contDiffAt_fst.norm ℝ hp)).clm_apply contDiffAt_snd
  exact (contDiffAt_fst.prodMk df.fst).prodMk df.snd

lemma turn_rank {A : Frames k} (da : ContDiff ℝ ∞ A)
    (ia : ∀ t, Function.Injective (A t)) (y : E k) (hy : y ≠ 0) :
    Function.Injective (fderiv ℝ (turn A) (y,0)) := by
  let p : Coord k := (y,0)
  have dc : ContDiffAt ℝ ∞ (fun z : Coord k => A ‖z.1‖) p :=
    da.contDiffAt.comp p (contDiffAt_fst.norm ℝ hy)
  have h := (dc.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (ContinuousLinearMap.snd ℝ (E k) (E (k+1))).hasFDerivAt
  have e := (((ContinuousLinearMap.fst ℝ (E k) (E (k+1))).hasFDerivAt.prodMk
    h.fst).prodMk h.snd).fderiv
  change fderiv ℝ (turn A) (y,0) = _ at e
  rw [e]
  intro u v he
  have eq : ((u.1,(A ‖y‖ u.2).1),(A ‖y‖ u.2).2) =
      ((v.1,(A ‖y‖ v.2).1),(A ‖y‖ v.2).2) := by
    simpa [p] using he
  exact Prod.ext (congrArg (fun z => z.1.1) eq) (ia ‖y‖ (Prod.ext
    (congrArg (fun z => z.1.2) eq) (congrArg (fun z : (E k × ℝ) × E k => z.2) eq)))

lemma sweep_smooth {F : PathMap k} (df : ∀ p, ContDiffAt ℝ ∞ F p) :
    ContDiff ℝ ∞ (sweep F) := by
  have d := (contDiff_iff_contDiffAt.mpr df).comp (contDiff_fst (F := E k))
  exact d.fst.prodMk (d.snd.prodMk contDiff_snd)

lemma sweep_rank {F : PathMap k} {p : (E k × ℝ) × E k}
    (df : ContDiffAt ℝ ∞ F p.1) (i : Function.Injective (fderiv ℝ F p.1)) :
    Function.Injective (fderiv ℝ (sweep F) p) := by
  have h := (df.differentiableAt (by simp)).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ (E k × ℝ) (E k)).hasFDerivAt
  have e := (h.fst.prodMk (h.snd.prodMk
    (ContinuousLinearMap.snd ℝ (E k × ℝ) (E k)).hasFDerivAt)).fderiv
  change fderiv ℝ (sweep F) p = _ at e
  rw [e]
  intro u v he
  exact Prod.ext (i (Prod.ext (congrArg (fun z : Box k => z.1) he)
    (congrArg (fun z : Box k => z.2.1) he))) (congrArg (fun z : Box k => z.2.2) he)

lemma bend_rank {F : PathMap k} {A : Frames k} (da : ContDiff ℝ ∞ A)
    (ia : ∀ t, Function.Injective (A t)) (df : ∀ p, ContDiffAt ℝ ∞ F p)
    (y : E k) (hy : y ≠ 0) (i : Function.Injective (fderiv ℝ F (y,0))) :
    Function.Injective (fderiv ℝ (bend F A) (y,0)) := by
  have h : Function.Injective (fderiv ℝ F (turn A (y,0)).1) := by simpa [turn] using i
  rw [bend,fderiv_comp _ ((sweep_smooth df).differentiable (by simp) _)
    ((turn_smooth da hy).differentiableAt (by simp))]
  exact (sweep_rank (df _) h).comp (turn_rank da ia y hy)

end Curve

open Curve

/-- Joint choices of chart scale, normal frame and meridian.
The two intermediate times separate the end chart from the active set. -/
structure Profile (B : Band R O U a γ) where
  S : Scale B
  K : E k ≃L[ℝ] E k
  e : ∀ x z, S.E' (x,z) = (-x,K z)
  thin : S.s < B.δ
  narrow : ‖B.J.toContinuousLinearMap‖ * S.s < B.out.r/2
  A : Frames k
  da : ContDiff ℝ ∞ A
  ia : ∀ t, Function.Injective (A t)
  left : ∀ t : ℝ, t ≤ 3/5 → ∀ v, A t v = B.L.symm v
  right : ∀ t : ℝ, 4/5 ≤ t → ∀ v, A t v =
    (v 0 / 4, (S.s/4) • K (WithLp.toLp 2 (fun i : Fin k => v i.succ)))
  c : ℝ
  d : ℝ
  late : B.r < c ∧ 1-c < B.out.r/2 ∧ c < d ∧ d < 1-2*S.s
  F : PathMap k
  r : ℝ
  s : ℝ
  sizes : 1/2 < r ∧ r < s ∧ s < 1
  df : ∀ p, ContDiffAt ℝ ∞ F p
  seam : ∀ y : E k, ‖y‖ = 1/2 → ∀ᶠ p in 𝓝 (y,(0 : ℝ)),
      F p = (p.2, (-(4*‖p.1‖^2)⁻¹ : ℝ) • p.1)
  edge : ∀ᶠ t : ℝ in 𝓝 1, ∀ y : E k, ‖y‖ = t → ∀ v : ℝ, |v| ≤ 1/2 →
      F (y,v) = (1-S.s*(1+v)*(1-‖y‖^2)/(1+‖y‖^2),
        -(2*S.s*(1+v)/(1+‖y‖^2)) • y)
  inj : InjOn (fun y => F (y,0)) {y | 1/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1}
  values : ∀ y : E k, 1/2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
      Function.Injective (fderiv ℝ F (y,0)) ∧
      0 ≤ (F (y,0)).1 ∧ (F (y,0)).1 ≤ 1 ∧
      ((F (y,0)).1 = 1 ↔ ‖y‖ = 1) ∧
      0 < ‖(F (y,0)).2‖ ∧ ‖(F (y,0)).2‖ ≤ 1/2 ∧
      (‖(F (y,0)).2‖ = 1/2 ↔ ‖y‖ = 1/2) ∧
      (0 < (F (y,0)).1 → ‖(F (y,0)).2‖ ≤ S.s) ∧
      (r ≤ ‖y‖ → c ≤ (F (y,0)).1) ∧ (‖y‖ ≤ s → (F (y,0)).1 ≤ d)

lemma profile_exists (B : Band R O U a γ) (hk : 3 ≤ k) : Nonempty (Profile B) := by
  obtain ⟨K,hK⟩ := normal_turn k hk B.L
  let J : Cross k ≃L[ℝ] Cross k := (ContinuousLinearEquiv.neg ℝ).prodCongr K
  have br := B.small.2.2.1
  have hr := B.out.pos
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt br (show 1-B.out.r/2 < 1 by linarith))
  obtain ⟨d,hd,hd'⟩ := exists_between hc'
  let m := ‖B.J.toContinuousLinearMap‖+1
  have hm : 0 < m := by unfold m; positivity
  have hε : 0 < min B.δ (min (1/4) (min ((1-d)/2) (B.out.r/2/m))) := by
    have := B.positive
    have : 0 < 1-d := sub_pos.mpr hd'
    positivity
  obtain ⟨S,hs,he⟩ := Scale.exists_small B J (by intro y; simp [J]) hε
  simp only [lt_min_iff] at hs
  obtain ⟨hδ,hb,hb',hn⟩ := hs
  obtain ⟨hrc,hc⟩ := max_lt_iff.mp hc
  have hc0 := B.small.1.trans (B.small.2.1.trans hrc)
  have hds : d < 1-2*S.s := by linarith
  obtain ⟨A,da,ia,le,ri⟩ := hK S.s S.pos
  obtain ⟨F,r,s,h₁,h₂,h₃,df,se,ed,i,v⟩ := meridian_exists k hk S.s c d S.pos hb hc0 hd hds
  refine ⟨⟨S,K,?_,hδ,?_,A,da,ia,le,ri,c,d,⟨hrc,by linarith,hd,hds⟩,
    F,r,s,⟨h₁,h₂,h₃⟩,df,se,ed,i,v⟩⟩
  · intro x z
    rw [he]
    rfl
  · have h := (lt_div_iff₀ hm).mp hn
    unfold m at h
    linarith [S.pos]

namespace Profile
variable (P : Profile B)

/-- Before shrinking the fibers only the axis and the rim fibers
are required to form an embedding. -/
def raw (p : Coord k) : R.M :=
  if ‖p.1‖ ≤ 1/2 then North.chart a p else B.w (bend P.F P.A p)

lemma north (p : Coord k) (h : ‖p.1‖ ≤ 1/2) : P.raw p = North.chart a p :=
  if_pos h

lemma inversion (y : E k) (hy : y ≠ 0) :
    -North.point ((-(4*‖y‖^2)⁻¹ : ℝ) • y) = North.point y := by
  have hn := norm_pos_iff.mpr hy
  have e : ‖(-(4*‖y‖^2)⁻¹ : ℝ) • y‖^2 = (16*‖y‖^2)⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq]
    field_simp
    ring
  have h : 0 < 1+4*‖y‖^2 := by positivity
  have h' : 0 < 1+4*(16*‖y‖^2)⁻¹ := by positivity
  ext i
  cases i using Fin.cases <;>
    simp only [North.point,PiLp.neg_apply,PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,
      e,PiLp.smul_apply,smul_eq_mul] <;> field_simp <;> ring

/-- The normal change cancels the initial linear chart and stereographic
inversion gives equality on a neighborhood of each equatorial axis point. -/
lemma seam_eq (y : E k) (hy : ‖y‖ = 1/2) :
    B.w ∘ bend P.F P.A =ᶠ[𝓝 (y,0)] North.chart a := by
  let g : Coord k → E k × ℝ := fun p => (p.1,(B.L.symm p.2).1)
  have hg : Continuous g := by unfold g; fun_prop
  have h₀ : g (y,0) = (y,0) := by simp [g]
  have he := (hg.continuousAt (x := (y,0))).tendsto
  rw [h₀] at he
  have hc : Continuous (fun p : Coord k => (B.L.symm p.2).1) := by fun_prop
  have h : (B.L.symm (0 : E (k+1))).1 < B.l := by simpa using B.small.1
  have ho : ‖(y,(0:E (k+1))).1‖ ∈ Ioo (0:ℝ) (3/5) := by simp [hy]; norm_num
  filter_upwards [he.eventually (P.seam y hy),
    continuous_fst.norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ho),
    hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with p hp hnorm hl
  change P.F (p.1,(B.L.symm p.2).1) = _ at hp
  simp only [g] at hp
  rw [Function.comp_apply,bend,Function.comp_apply,turn,P.left _ hnorm.2.le _,sweep,hp]
  rw [B.initial _ (by exact (show (B.L.symm p.2).1 < B.l from hl).le)]
  change a.ext (-North.point ((-(4*‖p.1‖^2)⁻¹ : ℝ) • p.1),B.L ((B.L.symm p.2).1,(B.L.symm p.2).2)) = _
  rw [inversion _ (norm_pos_iff.mp hnorm.1),B.L.apply_symm_apply]
  rfl

lemma south (y : E k) (hy : 1/2 ≤ ‖y‖) :
    P.raw (y,0) = B.w ((P.F (y,0)).1,(P.F (y,0)).2,0) := by
  rw [← bend_zero P.F P.A y]
  rcases hy.eq_or_lt with h|h
  · exact (P.north (y,0) h.ge).trans
      (P.seam_eq y h.symm).eq_of_nhds.symm
  exact if_neg h.not_ge

lemma near_rim :
    ∀ᶠ t in 𝓝 (1:ℝ), ∀ p ∈ rimDomain k, ‖p.1‖ = t →
      P.raw p = P.S.chart (Rim.round p) := by
  filter_upwards [P.edge,Ioi_mem_nhds (show (4:ℝ)/5 < 1 by norm_num)] with t he ht
  intro p hp ht'
  have h : 4/5 < ‖p.1‖ := ht' ▸ (show 4/5 < t from ht)
  have h' : ¬ ‖p.1‖ ≤ 1/2 := by linarith
  have hv : |p.2 0/4| ≤ 1/2 := by
    have e := (PiLp.norm_apply_le p.2 0).trans hp.2
    rw [Real.norm_eq_abs] at e
    rw [abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    linarith
  rw [P.S.in_band _ (Rim.bounds p hp).2.1,raw,if_neg h',bend,Function.comp_apply,turn,
    P.right _ h.le,sweep,he _ ht' _ hv]
  apply congrArg B.w
  let v : E k := WithLp.toLp 2 (fun i => p.2 i.succ)
  have ez : (Rim.round p).2.2 = (4:ℝ)⁻¹ • v := by
    ext i
    simp [Rim.round,v,div_eq_inv_mul]
  rw [show (Rim.round p).2 = ((Rim.round p).2.1,(4:ℝ)⁻¹ • v) from Prod.ext rfl ez,P.e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Rim.round]; ring
  · simp only [Rim.round,Prod.smul_fst,smul_neg,smul_smul,neg_smul]
    congr 2
    ring
  · simp only [Prod.smul_snd,map_smul,smul_smul,div_eq_mul_inv,v]

def undo : R.M → Coord k := Rim.back ∘ P.S.L.symm ∘ B.out.back

lemma chart_fit (p : Coord k) (hp : p ∈ rimDomain k) :
    P.S.L (Rim.round p) ∈ Outgoing.half k B.out.r := by
  apply B.out.half_sub
  apply P.S.fits
  have h := (Rim.bounds p hp).2.1
  rw [Outgoing.box_eq] at h
  exact ⟨h.1,ball_subset_closedBall h.2⟩

lemma undo_chart (p : Coord k) (hp : p ∈ rimDomain k) :
    P.undo (P.S.chart (Rim.round p)) = p := by
  simp only [undo,Scale.chart,Function.comp_apply,B.out.inv _ (P.chart_fit p hp),
    P.S.L.symm_apply_apply,Rim.inv p hp]

lemma undo_smooth (p : Coord k) (hp : p ∈ rimDomain k) :
    ContMDiffAt R.M.model 𝓘(ℝ,Coord k) ∞ P.undo (P.S.chart (Rim.round p)) := by
  have h : ContMDiffAt R.M.model 𝓘(ℝ,Box k) ∞ (P.S.L.symm ∘ B.out.back)
      (P.S.chart (Rim.round p)) :=
    P.S.L.symm.contDiff.contMDiff.contMDiffAt.comp _
      (B.out.inverseSmooth _ (P.chart_fit p hp))
  unfold undo
  refine ContMDiffAt.comp _ ?_ h
  simp only [Scale.chart,Function.comp_apply,B.out.inv _ (P.chart_fit p hp),
    P.S.L.symm_apply_apply]
  exact (Rim.smooth_back p hp).contMDiffAt

lemma rim_full (p : Coord k) (hp : p ∈ rimDomain k)
    (eq : P.raw =ᶠ[𝓝[rimDomain k] p] P.S.chart ∘ Rim.round) :
    FullOn R.M P.raw (rimDomain k) p := by
  have h := P.S.data.2.1.comp Rim.smooth.contMDiff.contMDiffOn
    (show MapsTo Rim.round (rimDomain k) (box k) from fun q hq => (Rim.bounds q hq).2.1)
  have ep := eq.eq_of_nhdsWithin hp
  refine full_of_inv ((h p hp).congr_of_eventuallyEq eq ep) (unique_rim k p hp)
    hp P.undo ?_ ?_
  · rw [ep]
    exact P.undo_smooth p hp
  · filter_upwards [eq,self_mem_nhdsWithin] with q e hq
    exact (congrArg P.undo e).trans (P.undo_chart q hq)

lemma rim_germ (p : Coord k) (hp : ‖p.1‖ = 1) :
    P.raw =ᶠ[𝓝[rimDomain k] p] P.S.chart ∘ Rim.round := by
  have h := continuous_fst.norm.continuousAt (x := p)
  rw [ContinuousAt,hp] at h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually P.near_rim),
    self_mem_nhdsWithin] with q hq hq' using hq q hq' rfl

lemma pole_eq (B : Band R O U a γ) (x : E k) :
    B.w (0,x,0) = a.ext (-North.point x,0) := by
  rw [B.initial _ B.small.1.le]
  change a.ext (-North.point x,B.L 0) = _
  rw [map_zero]

lemma south_mem (x : E k) : -North.point x ∈ sphere (0:E (k+1)) 1 :=
  mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg,mem_sphere_zero_iff_norm.mp (North.point_mem x)])

lemma pole_old (B : Band R O U a γ) (x : E k) : B.w (0,x,0) ∈ AxisData.oldSphere a :=
  ⟨⟨_,south_mem x⟩,(pole_eq B x).symm⟩

lemma north_old (a : Tube R.M (k+1) (k+1)) (y : E k) :
    North.chart a (y,0) ∈ AxisData.oldSphere a := ⟨⟨_,North.point_mem y⟩,rfl⟩

lemma old_int {z : R.M} (hz : z ∈ AxisData.oldSphere a) :
    z ∈ R.M.model.interior R.M := by
  obtain ⟨x,rfl⟩ := hz
  exact a.inside (x,CoreSpec.center _)

lemma pole_inj (B : Band R O U a γ) {x y : E k}
    (h : B.w (0,x,0) = B.w (0,y,0)) : x = y := by
  rw [pole_eq,pole_eq] at h
  have e := a.embedded.injective (a₁ := (⟨_,south_mem x⟩,CoreSpec.center _))
    (a₂ := (⟨_,south_mem y⟩,CoreSpec.center _)) h
  exact North.decode_point.injective (neg_injective (congrArg (fun p => p.1.val) e))

lemma pole_ne (B : Band R O U a γ) {x y : E k} (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ < 1/2) :
    B.w (0,x,0) ≠ North.chart a (y,0) := by
  rw [pole_eq]
  intro h
  have e := a.embedded.injective (a₁ := (⟨_,south_mem x⟩,CoreSpec.center _))
    (a₂ := (⟨_,North.point_mem y⟩,CoreSpec.center _)) h
  have eq : -(North.point x 0) = North.point y 0 := congrArg (fun p => p.1.val 0) e
  have h₁ : 0 ≤ North.point x 0 := by
    simp only [North.point,PiLp.toLp_apply,Fin.cons_zero]
    exact div_nonneg (by nlinarith [norm_nonneg x]) (by positivity)
  have h₂ : 0 < North.point y 0 := by
    simp only [North.point,PiLp.toLp_apply,Fin.cons_zero]
    exact div_pos (by nlinarith [norm_nonneg y]) (by positivity)
  linarith

def loc (y : E k) : Box k := ((P.F (y,0)).1,(P.F (y,0)).2,0)

lemma on_strip {y : E k} (h : 1/2 ≤ ‖y‖) (h' : ‖y‖ ≤ 1)
    (t : 0 < (P.F (y,0)).1) : P.loc y ∈ strip k B.δ ∧ ‖(P.loc y).2‖ < B.δ := by
  obtain ⟨_,lo,hi,_,_,_,_,hx,_⟩ := P.values y h h'
  have e : ‖(P.loc y).2‖ < B.δ := by
    change ‖((P.F (y,0)).2,(0:E k))‖ < _
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (hx t).trans_lt P.thin
  exact ⟨⟨⟨lo,hi⟩,mem_closedBall_zero_iff.mpr e.le⟩,e⟩

lemma far_ne {y : E k} (h : 1/2 ≤ ‖y‖) (h' : ‖y‖ ≤ 1)
    (t : 0 < (P.F (y,0)).1) : B.w (P.loc y) ∉ AxisData.oldSphere a :=
  fun he => t.ne' (((B.good _ (P.on_strip h h' t).1).2.1 he).1)

lemma south_inj {x y : E k} (hx : 1/2 ≤ ‖x‖) (hx' : ‖x‖ ≤ 1)
    (hy : 1/2 ≤ ‖y‖) (hy' : ‖y‖ ≤ 1) (h : P.raw (x,0) = P.raw (y,0)) : x = y := by
  rw [P.south x hx,P.south y hy] at h
  apply P.inj (show x ∈ _ from ⟨hx,hx'⟩) (show y ∈ _ from ⟨hy,hy'⟩)
  change P.F (x,0) = P.F (y,0)
  rcases (P.values x hx hx').2.1.eq_or_lt with ex|ex <;>
    rcases (P.values y hy hy').2.1.eq_or_lt with ey|ey
  · rw [← ex,← ey] at h
    exact Prod.ext (ex.symm.trans ey) (pole_inj B h)
  · rw [← ex] at h
    exact (P.far_ne hy hy' ey (h ▸ pole_old B _)).elim
  · rw [← ey] at h
    exact (P.far_ne hx hx' ex (h.symm ▸ pole_old B _)).elim
  · have e := B.inj (P.on_strip hx hx' ex).1 (P.on_strip hy hy' ey).1 h
    exact Prod.ext (congrArg (fun p : Box k => p.1) e) (congrArg (fun p : Box k => p.2.1) e)

lemma cross_ne {x y : E k} (hx : 1/2 ≤ ‖x‖) (hx' : ‖x‖ ≤ 1) (hy : ‖y‖ < 1/2) :
    P.raw (x,0) ≠ P.raw (y,0) := by
  rw [P.south x hx,P.north (y,0) hy.le]
  obtain ⟨_,lo,_,_,_,hi,_⟩ := P.values x hx hx'
  rcases lo.eq_or_lt with e|e
  · rw [← e]
    exact pole_ne B hi hy
  exact fun eq => P.far_ne hx hx' e (eq.symm ▸ north_old a y)

lemma axis_inj {x y : E k} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : P.raw (x,0) = P.raw (y,0)) : x = y := by
  rcases lt_or_ge ‖x‖ (1/2) with h₁|h₁ <;> rcases lt_or_ge ‖y‖ (1/2) with h₂|h₂
  · rw [P.north (x,0) h₁.le,P.north (y,0) h₂.le] at h
    exact congrArg Prod.fst (North.chart_inj a (x₁ := (x,0)) (x₂ := (y,0))
      (by simp) (by simp) h)
  · exact (P.cross_ne h₂ hy h₁ h.symm).elim
  · exact (P.cross_ne h₁ hx h₂ h).elim
  · exact P.south_inj h₁ hx h₂ hy h

lemma ann (y : E k) (h : 1/2 ≤ ‖y‖) (h' : ‖y‖ ≤ 1) :
    P.raw (y,0) ∈ range (Collapse.southMap a) ∪ range (B.sheet P.S.s P.S.pos P.S.small) := by
  rw [P.south y h]
  obtain ⟨_,lo,hi,_,_,hx,_,hb,_⟩ := P.values y h h'
  rcases lo.eq_or_lt with e|e
  · rw [← e]
    exact Or.inl (B.first_south _ hx)
  have hm : -(P.S.s⁻¹ • (P.F (y,0)).2) ∈ closedBall (0 : E k) 1 := by
    rw [mem_closedBall_zero_iff,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr P.S.pos),inv_mul_le_iff₀ P.S.pos,mul_one]
    exact hb e
  refine Or.inr ⟨(⟨_,lo,hi⟩,⟨_,hm⟩),?_⟩
  change B.w ((P.F (y,0)).1,P.S.s • - -(P.S.s⁻¹ • (P.F (y,0)).2),0) = _
  rw [neg_neg,smul_inv_smul₀ P.S.pos.ne']

lemma north_near (y : E k) (hy : ‖y‖ ≤ 1/2) :
    ∀ᶠ p in 𝓝 (y,(0:E (k+1))), Full R.M P.raw p := by
  have eq : P.raw =ᶠ[𝓝 (y,0)] North.chart a := by
    rcases hy.eq_or_lt with h|h
    · filter_upwards [P.seam_eq y h] with p hp
      unfold raw
      split
      · rfl
      exact hp
    · filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds h)] with p hp using P.north p (le_of_lt hp)
  have hz : ‖(0:E (k+1))‖ < 1 := by simp
  filter_upwards [eventually_eventually_nhds.mpr eq,
    continuous_snd.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz)] with p e h
  exact Full.congr ⟨North.chart_smooth a p (le_of_lt h),North.chart_rank a p (le_of_lt h)⟩ e

lemma w_zero_near (B : Band R O U a γ) (x : E k) :
    ∀ᶠ q in 𝓝 ((0,x,0) : Box k), Full R.M B.w q := by
  have eq : B.w =ᶠ[𝓝 ((0,x,0) : Box k)] first a B.L := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds B.small.1)]
      with p hp using B.initial _ (le_of_lt hp)
  have h : ‖normalPart B.L (0,x,0)‖ < 1 := by
    change ‖B.L 0‖ < 1
    simp
  filter_upwards [eventually_eventually_nhds.mpr eq,
    (normalPart B.L).continuous.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)]
    with p e hp
  exact Full.congr (first_rank a B.L p (le_of_lt hp)) e

lemma w_near (y : E k) (hy : 1/2 ≤ ‖y‖) (lt : ‖y‖ < 1) :
    ∀ᶠ q in 𝓝 (P.loc y), Full R.M B.w q := by
  obtain ⟨_,lo,hi,bnd,_⟩ := P.values y hy lt.le
  rcases lo.eq_or_lt with h|h
  · unfold loc
    rw [← h]
    exact w_zero_near B _
  have t : (P.loc y).1 < 1 := lt_of_le_of_ne hi (mt bnd.mp lt.ne)
  have x := (P.on_strip hy lt.le h).2
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (show 0 < (P.loc y).1 from h) t),
    continuous_snd.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds x)] with p ht hn
  exact ((B.good p ⟨⟨ht.1.le,ht.2.le⟩,mem_closedBall_zero_iff.mpr (le_of_lt hn)⟩).2.2.2 ht.2).2

lemma axis_near (y : E k) (hy : ‖y‖ < 1) :
    ∀ᶠ p in 𝓝 (y,(0:E (k+1))), Full R.M P.raw p := by
  rcases le_or_gt ‖y‖ (1/2) with h|h
  · exact P.north_near y h
  have hne : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have d (p : Coord k) (hne : p.1 ≠ 0) : ContDiffAt ℝ ∞ (bend P.F P.A) p :=
    (sweep_smooth P.df).contDiffAt.comp p (turn_smooth P.da hne)
  have hc := d (y,0) hne
  have hi := bend_rank P.da P.ia P.df y hne (P.values y h.le hy.le).1
  have hw : ∀ᶠ q in 𝓝 (bend P.F P.A (y,0)), Full R.M B.w q := by
    rw [bend_zero]
    exact P.w_near y h.le hy
  have eq : P.raw =ᶠ[𝓝 (y,0)] B.w ∘ bend P.F P.A := by
    filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds h)] with p hp using if_neg (not_le.mpr hp)
  filter_upwards [eventually_eventually_nhds.mpr eq,hc.continuousAt.eventually hw,
    (hc.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hi),
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne)]
    with p e w i ne
  exact (w.comp (d p ne) i).congr e

lemma local_inj (p : Coord k) (hp : p ∈ rimCore k) :
    ∃ V ∈ 𝓝[rimDomain k] p, InjOn P.raw V := by
  rcases hp.1.1.eq_or_lt with he|he
  · have hh : ∀ᶠ x in 𝓝[rimDomain k] p, P.undo (P.raw x) = x := by
      filter_upwards [P.rim_germ p he,self_mem_nhdsWithin] with x h hx
      exact (congrArg P.undo h).trans (P.undo_chart x hx)
    exact ⟨_,hh,fun x hx y hy h => hx.symm.trans ((congrArg P.undo h).trans hy)⟩
  have e := hp.2.resolve_right he.ne
  have hr : Full R.M P.raw p := by
    have ee : (p.1,(0:E (k+1))) = p := Prod.ext rfl e.symm
    exact ee ▸ (P.axis_near p.1 he).self_of_nhds
  let c := extChartAt R.M.model (P.raw p)
  have dc : ContMDiffAt R.M.model 𝓘(ℝ,Fin R.M.dim → ℝ) ∞ c (P.raw p) := contMDiffAt_extChartAt
  have d : ContDiffAt ℝ ∞ (c ∘ P.raw) p := (dc.comp _ hr.1).contDiffAt
  obtain ⟨V,hv,hi⟩ := RelativeCore.injNear d (in_chart hr.1 hr.2)
  exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,fun _ hx _ hy he => hi hx hy (congrArg c he)⟩

/-- A compact slice of the joining strip covering the rescaled chart. -/
def tip : Set R.M := B.w '' (strip k B.δ ∩ {q | 1-2*P.S.s ≤ q.1})

lemma tip_closed : IsClosed P.tip :=
  (((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const continuous_fst)).image_of_continuousOn
      (B.smooth.continuousOn.mono inter_subset_left)).isClosed

lemma chart_tip (x : Box k) (hx : x ∈ box k) : P.S.chart x ∈ P.tip := by
  refine ⟨_,⟨P.S.strip_mem x hx,?_⟩,(P.S.in_band x hx).symm⟩
  change 1-2*P.S.s ≤ 1-P.S.s*x.1
  linarith [mul_lt_mul_of_pos_left hx.2.1 P.S.pos]

lemma tip_miss {x : R.M} (hx : x ∈ AxisData.oldSphere a) : x ∉ P.tip := by
  rintro ⟨q,⟨hq,ht⟩,rfl⟩
  have hq₀ := ((B.good q hq).2.1 hx).1
  change 1-2*P.S.s ≤ q.1 at ht
  linarith [B.small.1,B.small.2.1,P.late.1,P.late.2.2.1,P.late.2.2.2]

lemma axis_avoid (y : E k) (hy : ‖y‖ ≤ P.s) : P.raw (y,0) ∉ P.tip := by
  rcases le_or_gt ‖y‖ (1/2) with h|h
  · rw [P.north (y,0) h]
    exact P.tip_miss (north_old a _)
  have lt := hy.trans P.sizes.2.2.le
  rw [P.south y h.le]
  obtain ⟨_,lo,_,_,_,_,_,_,_,hi⟩ := P.values y h.le lt
  rcases lo.eq_or_lt with e|e
  · rw [← e]
    exact P.tip_miss (pole_old B _)
  rintro ⟨q,⟨hq,ht⟩,hh⟩
  have eq := B.inj hq (P.on_strip h.le lt e).1 hh
  have hd : 1-2*P.S.s ≤ (P.F (y,0)).1 := (congrArg Prod.fst eq) ▸
    (show 1-2*P.S.s ≤ q.1 from ht)
  exact (hi hy).not_gt (P.late.2.2.2.trans_le hd)

lemma axis_inside (hU : AxisData.oldSphere a ⊆ U) (y : E k) (hy : ‖y‖ < 1) :
    P.raw (y,0) ∈ U ∩ R.M.model.interior R.M := by
  have aux : AxisData.oldSphere a ⊆ U ∩ R.M.model.interior R.M :=
    fun _ hx => ⟨hU hx,old_int hx⟩
  rcases le_or_gt ‖y‖ (1/2) with h|h
  · rw [P.north (y,0) h]
    exact aux (north_old a y)
  rw [P.south y h.le]
  obtain ⟨_,lo,hi,bnd,_⟩ := P.values y h.le hy.le
  rcases lo.eq_or_lt with e|e
  · rw [← e]
    exact aux (pole_old B _)
  have g := B.good _ (P.on_strip h.le hy.le e).1
  exact ⟨g.1,(g.2.2.2 (lt_of_le_of_ne hi (mt bnd.mp hy.ne))).1⟩

lemma axis_end (y : E k) (h : P.r ≤ ‖y‖) (hy : ‖y‖ < 1) :
    B.out.inner ∈ 𝓝 (P.raw (y,0)) := by
  have h' := P.sizes.1.le.trans h
  obtain ⟨_,_,hi,_,_,_,_,hx,hc,_⟩ := P.values y h' hy.le
  have hc' := hc h
  have ht := P.late.1.trans_le hc'
  have ht' := B.small.1.trans (B.small.2.1.trans ht)
  have hh : ‖B.J ((P.F (y,0)).2,0)‖ < B.out.r/2 := by
    have hz : ‖((P.F (y,0)).2,(0 : E k))‖ ≤ P.S.s := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      exact hx ht'
    exact ((B.J.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))).trans_lt P.narrow
  rw [P.south y h',B.terminal _ (by exact ht.le)]
  have op := B.out.opened (ball 0 (B.out.r/2)) isOpen_ball
    (ball_subset_ball (half_le_self B.out.pos.le))
  apply mem_of_superset (op.mem_nhds ?_) (image_mono (inter_subset_inter_right _ ball_subset_closedBall))
  refine ⟨_,⟨sub_nonneg.mpr hi,mem_ball_zero_iff.mpr ?_⟩,rfl⟩
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi)]
  exact ⟨(sub_le_sub_left hc' 1).trans_lt P.late.2.1,hh⟩

/-- The properties to retain after shrinking normal fibers. -/
def good : Set (Coord k) := {p |
  FullOn R.M P.raw (rimDomain k) p ∧
  P.raw p ∈ U ∧
  (P.raw p ∈ bd R.M ↔ ‖p.1‖ = 1) ∧
  (P.r ≤ ‖p.1‖ → P.raw p ∈ B.out.inner) ∧
  (‖p.1‖ ≤ P.s → P.raw p ∉ P.tip)}

lemma rim_good (p : Coord k) (hp : ‖p.1‖ = 1) :
    P.good ∈ 𝓝[rimDomain k] p := by
  have h : P.s < ‖p.1‖ := hp.symm ▸ P.sizes.2.2
  have eq := P.rim_germ p hp
  have hh : ∀ᶠ q in 𝓝[rimDomain k] p,
      P.raw =ᶠ[𝓝[rimDomain k] q] P.S.chart ∘ Rim.round :=
    eventually_eventually_nhdsWithin.mpr eq
  filter_upwards [self_mem_nhdsWithin,eq,hh,mem_nhdsWithin_of_mem_nhds
    (continuous_fst.norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))]
    with q hq e he hs
  refine ⟨P.rim_full q hq he,?_,?_,?_,fun hl => (not_le_of_gt hs hl).elim⟩
  · rw [e]
    exact B.out.inside (P.chart_fit q hq)
  · rw [e]
    exact ((P.S.data.2.2.1 _ (Rim.bounds q hq).2.1).1).trans (Rim.bounds q hq).2.2
  · intro _
    rw [e]
    exact P.S.data.2.2.2 _ (Rim.bounds q hq).2.1

lemma axis_good (hu : IsOpen U) (hU : AxisData.oldSphere a ⊆ U)
    (y : E k) (hy : ‖y‖ < 1) :
    P.good ∈ 𝓝[rimDomain k] (y,0) := by
  have h := P.axis_near y hy
  have hc := h.self_of_nhds.1.continuousAt
  have inside := P.axis_inside hU y hy
  have op := hu.inter (R.M.model.isOpen_interior (n := ∞) (by simp))
  have he : ∀ᶠ p in 𝓝 ((y,(0:E (k+1)))), P.r ≤ ‖p.1‖ → P.raw p ∈ B.out.inner := by
    rcases lt_or_ge ‖y‖ P.r with e|e
    · filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds e)] with p hp h using (not_lt_of_ge h hp).elim
    filter_upwards [hc.preimage_mem_nhds (P.axis_end y e hy)] with p hp _ using hp
  have ha : ∀ᶠ p in 𝓝 ((y,(0:E (k+1)))), ‖p.1‖ ≤ P.s → P.raw p ∉ P.tip := by
    rcases lt_or_ge P.s ‖y‖ with e|e
    · filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds e)] with p hp h using (not_lt_of_ge h hp).elim
    filter_upwards [hc.preimage_mem_nhds (P.tip_closed.isOpen_compl.mem_nhds
      (P.axis_avoid y e))] with p hp _ using hp
  have ev : ∀ᶠ p in 𝓝 (y,(0:E (k+1))), p ∈ rimDomain k → p ∈ P.good := by
    filter_upwards [h,he,ha,hc.preimage_mem_nhds (op.mem_nhds inside),
      continuous_fst.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hy)]
      with p hf endPart avoid hi hl hp
    exact ⟨hf.within (unique_rim k p hp),hi.1,iff_of_false
      ((R.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi.2)
        (ne_of_lt hl),endPart,avoid⟩
  exact eventually_nhdsWithin_iff.mpr ev

lemma good_near (hu : IsOpen U) (hU : AxisData.oldSphere a ⊆ U)
    (p : Coord k) (hp : p ∈ rimCore k) : P.good ∈ 𝓝[rimDomain k] p := by
  rcases hp.1.1.eq_or_lt with h|h
  · exact P.rim_good p h
  have e : (p.1,(0 : E (k+1))) = p := Prod.ext rfl (hp.2.resolve_right h.ne).symm
  exact e ▸ P.axis_good hu hU p.1 h

lemma core_inj (hu : IsOpen U) (hU : AxisData.oldSphere a ⊆ U) :
    InjOn P.raw (rimCore k) := by
  intro p hp q hq eq
  have bdry (x : Coord k) (hx : x ∈ rimCore k) :
      P.raw x ∈ bd R.M ↔ ‖x.1‖ = 1 :=
    (show x ∈ P.good from mem_of_mem_nhdsWithin hx.1 (P.good_near hu hU x hx)).2.2.1
  have both : ‖p.1‖ = 1 ↔ ‖q.1‖ = 1 := by rw [← bdry p hp,← bdry q hq,eq]
  by_cases h : ‖p.1‖ = 1
  · rw [(P.rim_germ p h).eq_of_nhdsWithin hp.1,
      (P.rim_germ q (both.mp h)).eq_of_nhdsWithin hq.1] at eq
    exact (P.undo_chart p hp.1).symm.trans ((congrArg P.undo eq).trans (P.undo_chart q hq.1))
  have ep : (p.1,(0 : E (k+1))) = p := Prod.ext rfl (hp.2.resolve_right h).symm
  have eq' : (q.1,(0 : E (k+1))) = q := Prod.ext rfl (hq.2.resolve_right (mt both.mpr h)).symm
  have h₁ := P.axis_inj hp.1.1 hq.1.1 ((congrArg P.raw ep).trans
    (eq.trans (congrArg P.raw eq').symm))
  exact ep.symm.trans ((congrArg (fun x => (x,(0 : E (k+1)))) h₁).trans eq')

lemma wide_eq (k : ℕ) : Collar.wide k (1/4) = rimDomain k := by
  ext p
  norm_num [Collar.wide,rimDomain]

lemma reg_sub (k : ℕ) : region k ⊆ rimDomain k := by
  intro p h
  exact ⟨mem_closedBall_zero_iff.mp h.1,(mem_closedBall_zero_iff.mp h.2).trans (by norm_num)⟩

lemma band_nhds {p : Coord k} (hp : p ∈ Collar.band k P.s (1/4)) :
    rimDomain k ∈ 𝓝 p := by
  rw [← wide_eq]
  apply mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds hp)
  exact prod_mono ((ball_subset_ball P.sizes.2.2.le).trans ball_subset_closedBall)
    ball_subset_closedBall

lemma standard (h : ℝ → ℝ) {b : ℝ} (hb : b < 1) (endH : ∀ t, b ≤ t → h t = 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ∀ p : Block k, t < ‖p.1.val‖ →
      (P.raw ∘ rimScale h) (pos p) = P.S.chart (roundAt p) := by
  have ne : ∀ᶠ x in 𝓝 (1:ℝ), b < x^2 :=
    (continuous_id.pow 2).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simpa using hb))
  obtain ⟨t,u,⟨ht,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (P.near_rim.and ne)
  refine ⟨max (1/2) t,lt_max_of_lt_left (by norm_num),max_lt (by norm_num) ht,?_⟩
  intro p hp
  have hp' : ‖p.1.val‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.property
  obtain ⟨hr,he⟩ := sub (show ‖p.1.val‖ ∈ Ioo t u from
    ⟨(le_max_right _ _).trans_lt hp,hp'.trans_lt hu⟩)
  have e : rimScale h (pos p) = pos p := by
    change (p.1.val,h (‖p.1.val‖^2) • p.2.val) = _
    rw [endH _ he.le,one_smul]
    rfl
  rw [Function.comp_apply,e]
  exact hr (pos p) (reg_sub k ⟨p.1.property,p.2.property⟩) rfl

/-- Thicken the embedded core, keeping full width near the rim
and a single constant radius over the retained northern hemisphere. -/
theorem thicken (hk : 3 ≤ k) (hu : IsOpen U) (hU : AxisData.oldSphere a ⊆ U)
    (P : Profile B) : Nonempty (Bend B) := by
  have cont (p : Coord k) (hp : p ∈ rimCore k) : ContinuousWithinAt P.raw (rimDomain k) p :=
    (show p ∈ P.good from mem_of_mem_nhdsWithin hp.1 (P.good_near hu hU p hp)).1.1.continuousWithinAt
  obtain ⟨l,b,h,hl,hl',_,hb,_,_,init,fin,map,inj,ds,is⟩ :=
    rim_thickening hk P.raw P.good cont (P.core_inj hu hU) P.local_inj
      (P.good_near hu hU) (1/4) 1 (by norm_num) (by norm_num) zero_lt_one
  let f := P.raw ∘ rimScale (k := k) h
  have full (p) (hp : p ∈ rimDomain k) : FullOn R.M f (rimDomain k) p :=
    (map hp).2.1.comp ds (is p) (fun _ hq => (map hq).1) (unique_rim k p hp)
  have small (p) (hp : p ∈ region k) : FullOn R.M f (region k) p :=
    (map (reg_sub k hp)).2.1.comp ds (is p) (fun _ hq => (map (reg_sub k hq)).1)
      (((ball_unique zero_lt_one).prod (ball_unique zero_lt_one)) p hp)
  have radius : l ∈ Ioc (0:ℝ) 1 := ⟨hl,hl'.trans (min_le_right _ _)⟩
  refine ⟨⟨P.S,⟨l,radius⟩,f,1/4,by norm_num,P.r,P.s,
    ⟨by linarith [P.sizes.1],P.sizes.2⟩,?_,?_,fun p hp => (small p hp).1,
    regular_of_full f small (inj.mono (reg_sub k)),?_,P.standard h hb fin,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [wide_eq]
    exact fun p hp => (full p hp).1.continuousWithinAt
  · rw [wide_eq]
    exact inj
  · rw [wide_eq]
    exact fun _ hp => (map hp).2.2.2.1
  · intro p hp
    have hn := P.band_nhds hp
    exact (full p (mem_of_mem_nhds hn)).at_point hn
  · rw [wide_eq]
    exact fun _ hp => (map hp).2.2.2.2.1
  · rintro x hx ⟨p,hp,e⟩
    have hp' := mem_of_mem_nhds (P.band_nhds hp)
    exact (map hp').2.2.2.2.2 (mem_ball_zero_iff.mp hp.1).le
      (show f p ∈ P.tip from e.symm ▸ P.chart_tip x hx)
  · rw [wide_eq]
    rintro _ ⟨p,hp,rfl⟩
    exact (map hp).2.2.1
  · intro y hy hy'
    have e : rimScale h (y,0) = (y,0) := by simp [rimScale]
    rw [show f (y,0) = P.raw (y,0) from congrArg P.raw e]
    exact P.ann y hy hy'
  · intro y hy v
    have e : rimScale h (y,v.val) = (y,l • v.val) := by
      simp only [rimScale,init _ (show ‖y‖^2 ≤ 1/4 by nlinarith [norm_nonneg y])]
    change P.raw (rimScale h (y,v.val)) = _
    rw [e,P.north (y,l • v.val) hy]
    rfl

end Profile

theorem bending : bendingStatement := by
  intro X A k hk R O U _ hu _ a γ B ha
  obtain ⟨P⟩ := profile_exists B hk
  exact Profile.thicken hk hu ha P

end ArcJoin
end Reduction

theorem tubes : tubesStatement := Reduction.ArcJoin.of_bending Reduction.ArcJoin.bending

end IndexGeometry.TOP08.OpenCore
