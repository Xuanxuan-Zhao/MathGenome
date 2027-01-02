import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EllipticRegularity

noncomputable section
open JointExpansions.AN19
namespace IndexGeometry.GEO12.EllipticRegularity
open Psi LocalCalculus Sobolev.Scale Quantize
set_option maxHeartbeats 1500000
variable {M : Manifold} {D T : SmoothBundle M ℂ} {m : ℝ} {P : Action D T}

lemma classical (hp : Elliptic m P) : IsClassical m P := by
  obtain ⟨_,⟨C,K,_,h,hk,_⟩,_⟩ := hp
  exact ⟨C,K,h,hk⟩

theorem kernel : Specs.IndexGeometry.GEO12.EllipticRegularity.kernel := by
  intro M hM D T m P hp C
  obtain ⟨K,_,_,h,hk,_⟩ := LocalCalculus.transport hM (classical hp) C
  exact ⟨K,h,hk,⟨proper hM C K,hk.1,fun i a b => (hk.2 i a b).1⟩,
    (ellipticity hM C h hk).mp hp⟩

private def Defect {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q}
    {R : FrameBundle A p} (L : BundleKernel R B) (K : BundleKernel B R) :=
  ∃ E : BundleKernel B B, SmoothKernel E ∧ ∃ N, BundleCalculus.Product L K N ∧
    ∀ i j u v, bundleKernelAction E i j u v = bundleKernelAction N i j u v -
      ∑ a, testPairing (fun x => BundleCalculus.components B i j u x a) (v a)

private lemma square {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q}
    {R : FrameBundle A p} {K : BundleKernel B R} (e : p = q)
    (h : BundleCalculus.Proper m K) (he : ∀ z, ∃ e, squareElliptic m K e z) :
    ∃ L : BundleKernel R B, BundleCalculus.Proper (-m) L ∧ Defect L K ∧ Defect K L := by
  subst p
  obtain ⟨L,hl,E,F,hE,sE,hF,sF⟩ := Parametrix.globalInverse h (fun z => (he z).choose_spec)
  exact ⟨L,hl,⟨E,sE,hE⟩,⟨F,sF,hF⟩⟩

private lemma smoothDefect (hM : Closed M) (C : Presentation D T)
    {K : BundleKernel C.src C.dst} {L : BundleKernel C.dst C.src} {Q : Action T D}
    (hp : Acts C K P) (hq : Acts (reversePair C) L Q) (h : Defect L K) :
    Psi.Smoothing (Q.comp P - LinearMap.id) := by
  obtain ⟨E,hs,N,hn,he⟩ := h
  let H : Third C D := ⟨C.src,fitsSrc C,C.src_change⟩
  let F := outerPair C H
  have ha := actsProduct C H hM hp hq hn
  refine ⟨F,E,?_,hs⟩
  intro i j s h u hu v
  erw [he i j u v,ha i j s h u hu]
  change pairSection F (fitsDst F) i v (Q (P s)) - _ =
    pairSection F (fitsDst F) i v (Q (P s) - s)
  rw [map_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact testPairing_eq (v a) fun _ ht => components_eq C j s h u hu i ht a

private lemma zeroOrder (hM : Closed M) (D T : SmoothBundle M ℂ) (m : ℝ) :
    HasOrder m (0 : Action D T) := by
  obtain ⟨C⟩ := frames hM D T
  have hz : BundleCalculus.Symbol C.src C.dst m (fun _ _ => 0) := by
    constructor
    · intro i
      constructor
      · intro a b x hx ξ hξ r hr
        simp
      · intro a b
        exact contDiffOn_const
    · intro i j t ht ξ hξ
      simp
  obtain ⟨K,_,hk,_⟩ := BundleCalculus.quantize C.src C.dst m _ hz
  obtain ⟨Q,hq,_⟩ := action hM C hk
  have hb : IsBundlePsi m K := ⟨hk.1,fun i a b => (hk.2 i a b).1⟩
  have hh := actsDifference C hq hq
  erw [sub_self Q] at hh
  exact ⟨C,_,hh,proper hM C _,MicrolocalInverse.bundlePsiDifference hb hb⟩

private lemma smoothZero {n q : ℕ} {A : SmoothAtlas n} {B R : FrameBundle A q}
    (hn : n = 0) (K : BundleKernel B R) : SmoothKernel K := by
  subst n
  exact Parametrix.zeroDimSmooth K

private lemma negId (hM : Closed M) (D : SmoothBundle M ℂ)
    (h : M.dim = 0 ∨ IsEmpty M.carrier) : Psi.Smoothing (-(LinearMap.id : Action D D)) := by
  let F := orderZero D (f := fun _ => -1) contMDiffOn_const
  obtain ⟨C,K,_,hk,hc,_⟩ := differential hM F
  have eq : F.act = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext y
    change (-1 : ℂ) • x.val y = -x.val y
    simp
  rw [eq] at hk
  refine ⟨C,K,hk,?_⟩
  rcases h with h|h
  · exact smoothZero h K
  · exact ⟨hc.1,fun i => isEmptyElim (C.center i)⟩

private def Positioned (C : Presentation D T) (Q : Action D T) :=
  Q = 0 ∨ ∃ (m : ℝ) (K : BundleKernel C.src C.dst), Psi.Acts C K Q ∧ IsBundlePsi m K

private lemma positionedInverse (hM : Closed M) (C : Presentation D T) (hp : Elliptic m P) :
    ∃ Q : Action T D, HasOrder (-m) Q ∧ Positioned (reversePair C) Q ∧
      Psi.Smoothing (Q.comp P - LinearMap.id) ∧ Psi.Smoothing (P.comp Q - LinearMap.id) := by
  by_cases hz : M.dim = 0 ∨ IsEmpty M.carrier
  · refine ⟨0,zeroOrder hM T D _,.inl rfl,?_,?_⟩
    · erw [LinearMap.zero_comp,zero_sub (LinearMap.id : Action D D)]
      exact negId hM D hz
    · erw [LinearMap.comp_zero,zero_sub (LinearMap.id : Action T T)]
      exact negId hM T hz
  obtain ⟨x⟩ := not_isEmpty_iff.mp (fun h => hz (.inr h))
  let i : Fin M.dim := ⟨0,Nat.pos_of_ne_zero fun h => hz (.inl h)⟩
  let ξ := (chartBasis x x).coord i
  have hn : ξ ≠ 0 := by
    intro e
    have := DFunLike.congr_fun e (chartBasis x x i)
    simp [ξ] at this
  obtain ⟨K,hk,_,hb,he⟩ := kernel hM hp C
  obtain ⟨σ,_,hs⟩ := hp
  let e := ((D.coord x x).symm.trans (LinearEquiv.ofBijective _ (hs x ξ hn))).trans (T.coord x x)
  have rank : T.rank = D.rank := by simpa using e.finrank_eq.symm
  obtain ⟨L,hl,h1,h2⟩ := square rank hb he
  obtain ⟨W⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨Q,hq,_⟩ := action_of_regular (reversePair C) hM
    (BundleProductKernel.Local.regular hl.2) (BundleProductKernel.Local.dual_regular W hl)
  exact ⟨Q,⟨reversePair C,L,hq,hl⟩,.inr ⟨_,L,hq,hl.2⟩,smoothDefect hM C hk hq h1,
    smoothDefect hM (reversePair C) hq hk h2⟩

theorem inverse : Specs.IndexGeometry.GEO12.EllipticRegularity.inverse := by
  intro M hM D T m P hp
  obtain ⟨C⟩ := frames hM D T
  obtain ⟨Q,hq,_,h⟩ := positionedInverse hM C hp
  exact ⟨Q,hq,h⟩

variable {d : IndexGeometry.GEO12.PositiveDensity M}
    {A : Sobolev.Partition D Set.univ} {B : Sobolev.Partition T Set.univ} {r s t : ℝ}
open private homogeneousBound from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize

lemma orderMapping (hM : Closed M) (hp : HasOrder m P) (ν : Sobolev.DensityMeasure d)
    (X : Sobolev.Scale.Model d A r) (Y : Sobolev.Scale.Model d B t) (et : t = r-m) :
    ∃ L, ExtendsAction ν X Y P L := by
  subst t
  obtain ⟨C,K,ha,hk⟩ := hp
  obtain ⟨U,j,hj⟩ := outputPartition hM C
  obtain ⟨Z⟩ := model_exists (d := d) hM U (r-m)
  suffices ∃ L, ExtendsAction ν X Z P L by
    obtain ⟨L,hl⟩ := this
    exact transferExtension hM ν X Y hl
  apply patchEstimate hM ν X Z P
  rintro ⟨k,a⟩
  obtain ⟨F,hc,hf⟩ := componentFormula hM C ν X Z hk.2 P ha (j k) k a (hj k).1 (hj k).2.2
  obtain ⟨R,hR,hr⟩ := homogeneousBound F hc
  obtain ⟨u,_,hu⟩ := smoothMap hM ν X
  obtain ⟨v,_,hv⟩ := smoothMap hM ν Z
  refine ⟨R,hR,?_⟩
  intro f x y hx hy
  erw [hf f x y hx hy]
  apply hr
  intro c
  have h1 : Regular ν (c • f).val (X.e.symm (c • x)).val := by
    rw [hu,map_smul,(hu f x).mp hx]
  have h2 : Regular ν (P (c • f)).val (Z.e.symm (c • y)).val := by
    rw [hv,map_smul,map_smul,(hv _ _).mp hy]
  have hx' : mc hM A X (c • x) = c • mc hM A X x := by
    simpa [show scalarHom ℂ c = c from rfl] using mc_comb hM A X x x c 0
  have hy' : mc hM U Z (c • y) = c • mc hM U Z y := by
    simpa [show scalarHom ℂ c = c from rfl] using mc_comb hM U Z y y c 0
  rw [← hx',← hf _ _ _ h1 h2,hy',← hf f x y hx hy]
  rfl

lemma finiteOrder (hM : Closed M) (A : Sobolev.Partition D Set.univ) (u : Distn D d) :
    ∃ r, u ∈ Sobolev.H A r := by
  obtain ⟨C,F,hf,hm⟩ := (comparison M hM ℂ D d).2 A
  let w := (F u).val
  obtain ⟨N,h⟩ := CompactOrder.patches (ι := Fin C.L.count × Fin D.rank)
    (n := fun _ => M.dim) (Ω := fun p => patch C.A (C.L.idx p.1))
    (fun p => w.val (C.L.idx p.1) p.2) (fun p => C.L.cut p.1)
  refine ⟨-N, ((hm (-N)).1 u).mpr ((finiteLocalization_iff C.L w).mpr ?_)⟩
  intro k a
  obtain ⟨_,_,ht⟩ := h (k,a)
  exact (ht N le_rfl).1.1

lemma uniqueExtension (hM : Closed M) {ν : Sobolev.DensityMeasure d}
    {X : Sobolev.Scale.Model d A r} {Y : Sobolev.Scale.Model d B t}
    {L K : X.V →L[ℂ] Y.V} (hl : ExtendsAction ν X Y P L) (hk : ExtendsAction ν X Y P K) :
    L = K := by
  obtain ⟨e,hd,he⟩ := smoothMap hM ν X
  apply ContinuousLinearMap.ext
  intro z
  refine congrFun (hd.equalizer L.continuous K.continuous ?_) z
  funext f
  have h := (he f _).mpr rfl
  exact Y.e.symm.injective (Subtype.ext (regular_unique (hl f _ h) (hk f _ h)))

lemma agree (hM : Closed M) {ν : Sobolev.DensityMeasure d}
    {X : Sobolev.Scale.Model d A r} {Y : Sobolev.Scale.Model d B (r-m)}
    {Z : Sobolev.Scale.Model d A t} {W : Sobolev.Scale.Model d B (t-m)}
    {L : X.V →L[ℂ] Y.V} {K : Z.V →L[ℂ] W.V}
    (hl : ExtendsAction ν X Y P L) (hk : ExtendsAction ν Z W P K) (le : r ≤ t)
    (x : X.V) (z : Z.V) (e : (X.e.symm x).val = (Z.e.symm z).val) :
    (Y.e.symm (L x)).val = (W.e.symm (K z)).val := by
  obtain ⟨I,_,hi⟩ := model_inclusion X Z le
  obtain ⟨J,_,hj⟩ := model_inclusion Y W (by linarith)
  have a : ExtendsAction ν Z Y P (L.comp I) := by
    intro f u hu
    refine hl f (I u) ?_
    rwa [hi]
  have b : ExtendsAction ν Z Y P (J.comp K) := by
    intro f u hu
    rw [ContinuousLinearMap.comp_apply,hj]
    exact hk f u hu
  have eq := DFunLike.congr_fun (uniqueExtension hM a b) z
  change L (I z) = J (K z) at eq
  rw [show x = I z from X.e.symm.injective (Subtype.ext (e.trans (hi z).symm)),eq,hj]

theorem graph : Specs.IndexGeometry.GEO12.EllipticRegularity.graph := by
  intro M hM D T m P hp d ν A B u
  obtain ⟨r,hr⟩ := finiteOrder hM A u
  obtain ⟨X⟩ := model_exists (d := d) hM A r
  obtain ⟨Y⟩ := model_exists (d := d) hM B (r-m)
  obtain ⟨L,hl⟩ := mapping hM hp ν X Y
  let x := X.e ⟨u,hr⟩
  have hx : (X.e.symm x).val = u := by simp [x]
  refine ⟨_,⟨r,X,Y,L,x,hl,hx,rfl⟩,?_⟩
  rintro _ ⟨t,Z,W,K,z,hk,hz,rfl⟩
  rcases le_total r t with h|h
  · exact (agree hM hl hk h x z (hx.trans hz.symm)).symm
  · exact agree hM hk hl h z x (hz.trans hx.symm)

/-- First work at an arbitrary lower order where u is already known to lie.
The right side of the identity belongs to the higher space. -/
lemma gain (hM : Closed M) {ν : Sobolev.DensityMeasure d}
    (hp : IsClassical m P) {Q : Action T D} (hq : HasOrder (-m) Q)
    (hs : Psi.Smoothing (Q.comp P - LinearMap.id)) (le : r ≤ s+m) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v, DistributionGraph ν A B m P u v → v ∈ Sobolev.H B s →
      u ∈ Sobolev.H A r → u ∈ Sobolev.H A (s+m) ∧ (Sobolev.hNorm A (s+m) u).toReal ≤
        C * ((Sobolev.hNorm B s v).toReal + (Sobolev.hNorm A r u).toReal) := by
  obtain ⟨X⟩ := model_exists (d := d) hM A r
  obtain ⟨Y⟩ := model_exists (d := d) hM B (r-m)
  obtain ⟨U⟩ := model_exists (d := d) hM A (s+m)
  obtain ⟨V⟩ := model_exists (d := d) hM B s
  obtain ⟨I,_,hi⟩ := model_inclusion X U le
  obtain ⟨J,_,hj⟩ := model_inclusion Y V (by linarith)
  obtain ⟨L,hl⟩ := mapping hM hp ν X Y
  obtain ⟨K,hk⟩ := orderMapping hM hq ν Y X (by ring)
  obtain ⟨G,hg⟩ := orderMapping hM hq ν V U (by ring)
  obtain ⟨R,hr,_⟩ := Quantize.compact hM ν X U (.inl hs)
  have a : ExtendsAction ν V X Q (I.comp G) := by
    intro f x hx
    rw [ContinuousLinearMap.comp_apply,hi]
    exact hg f x hx
  have b : ExtendsAction ν V X Q (K.comp J) := by
    intro f x hx
    refine hk f (J x) ?_
    rwa [hj]
  have c : ExtendsAction ν X X (Q.comp P) (K.comp L) :=
    fun f x hx => hk _ _ (hl f x hx)
  have e : ExtendsAction ν X X LinearMap.id (ContinuousLinearMap.id ℂ X.V) :=
    fun _ _ hx => hx
  have g : ExtendsAction ν X X (Q.comp P - LinearMap.id) (I.comp R) := by
    intro f x hx
    rw [ContinuousLinearMap.comp_apply,hi]
    exact hr f x hx
  let C := ‖G‖ + ‖R‖ + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro u v huv hv hu
  let x := X.e ⟨u,hu⟩
  let y := V.e ⟨v,hv⟩
  have ex : (X.e.symm x).val = u := by simp [x]
  have ey : (V.e.symm y).val = v := by simp [y]
  have hv' : DistributionGraph ν A B m P u (Y.e.symm (L x)).val :=
    ⟨r,X,Y,L,x,hl,ex,rfl⟩
  have eq : J y = L x := Y.e.symm.injective (Subtype.ext
    (((hj y).trans ey).trans ((graph hM hp ν A B u).unique huv hv')))
  have eq1 := DFunLike.congr_fun (uniqueExtension hM a b) y
  change I (G y) = K (J y) at eq1
  have eq2 := DFunLike.congr_fun (uniqueExtension hM g (extensionSub hM ν X X c e)) x
  change I (R x) = K (L x) - x at eq2
  have eq3 : I (G y - R x) = x := by rw [map_sub,eq1,eq,eq2,sub_sub_cancel]
  have eu : (U.e.symm (G y - R x)).val = u := by rw [← hi,eq3,ex]
  refine ⟨eu ▸ (U.e.symm (G y - R x)).property,?_⟩
  have normEq {E : SmoothBundle M ℂ} {W : Sobolev.Partition E Set.univ}
      {l : ℝ} (Z : Sobolev.Scale.Model d W l) (z : Z.V) :
      (Sobolev.hNorm W l (Z.e.symm z).val).toReal = ‖z‖ := by
    rw [Z.norm,Z.e.apply_symm_apply,ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [← eu, normEq U, ← ey, normEq V, show (U.e.symm (G y - R x)).val = (X.e.symm x).val
    from eu.trans ex.symm, normEq X,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    ((G.le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [norm_nonneg R]) (norm_nonneg _)))
    ((R.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [norm_nonneg G]) (norm_nonneg _))))

theorem estimate : Specs.IndexGeometry.GEO12.EllipticRegularity.estimate := by
  intro M hM D T m P hp d ν A B s
  obtain ⟨Q,hq,hs,_⟩ := inverse hM hp
  obtain ⟨C,hC,h⟩ := gain (ν := ν) (A := A) (B := B) hM (classical hp) hq hs
    (s := s) (r := s+m-1) (by linarith)
  refine ⟨C,hC,?_⟩
  intro u v huv hv
  apply h u v huv hv
  obtain ⟨r,hr⟩ := finiteOrder hM A u
  rcases le_total (s+m-1) r with le|le
  · exact (inclusion A le).1 hr
  obtain ⟨_,_,hh⟩ := gain (ν := ν) (A := A) (B := B) hM (classical hp) hq hs
    (s := s) (r := r) (by linarith)
  exact (inclusion A (show s+m-1 ≤ s+m by linarith)).1 (hh u v huv hv hr).1

/-- A uniform estimate for a finite family of closed components. The ranks
and partitions can be chosen separately on each component. The global
theorem above also allows kernels coupling components on a single base. -/
theorem finiteComponents {ι : Type} [Fintype ι] (N : ι → Manifold)
    (hc : ∀ i, Closed (N i)) (E F : ∀ i, SmoothBundle (N i) ℂ)
    (L : ∀ i, Action (E i) (F i)) (he : ∀ i, Elliptic m (L i))
    (ρ : ∀ i, IndexGeometry.GEO12.PositiveDensity (N i))
    (ν : ∀ i, Sobolev.DensityMeasure (ρ i))
    (U : ∀ i, Sobolev.Partition (E i) Set.univ)
    (V : ∀ i, Sobolev.Partition (F i) Set.univ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ∀ i, Distn (E i) (ρ i)) (v : ∀ i, Distn (F i) (ρ i)),
      (∀ i, DistributionGraph (ν i) (U i) (V i) m (L i) (u i) (v i)) →
      (∀ i, v i ∈ Sobolev.H (V i) s) →
      (∀ i, u i ∈ Sobolev.H (U i) (s+m)) ∧
      (∑ i, (Sobolev.hNorm (U i) (s+m) (u i)).toReal) ≤
        C * ((∑ i, (Sobolev.hNorm (V i) s (v i)).toReal) +
          ∑ i, (Sobolev.hNorm (U i) (s+m-1) (u i)).toReal) := by
  classical
  choose c hpos hb using fun i => estimate (hc i) (he i) (ν i) (U i) (V i) s
  have hn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (hpos i).le
  refine ⟨(∑ i, c i) + 1, by linarith, ?_⟩
  intro u v h hv
  have b := fun i => hb i (u i) (v i) (h i) (hv i)
  refine ⟨fun i => (b i).1, ?_⟩
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hl : c i ≤ ∑ j, c j := Finset.single_le_sum (f := c) (fun j _ => (hpos j).le) hi
  exact (b i).2.trans (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

end IndexGeometry.GEO12.EllipticRegularity

namespace IndexGeometry.GEO12.EllipticRegularity
open Psi Sobolev.Scale Quantize Blocks
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] {N : ι → Manifold} {b : Base N} {D T W : Family b}
  {r t s m : ℝ} {P : Op D T} (hc : ∀ i, Closed (N i))
  {X : Models D r} {Y : Models T t}

include hc in
private lemma models (D : Family b) (r : ℝ) : Nonempty (Models D r) :=
  ⟨fun i => Classical.choice (model_exists (d := b.d i) (hc i) (D.A i) r)⟩

private lemma diagonal (X : Models D r) (Y : Models T t)
    (A : ∀ i, Action (D.E i) (T.E i))
    (h : ∀ i, ∃ L, ExtendsAction (b.ν i) (X i) (Y i) (A i) L) :
    ∃ L, Ext X Y (diag A) L := by
  choose L hl using h
  exact ⟨ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i),
    fun f x hx i => hl i (f i) (x i) (hx i)⟩

private lemma compose {Z : Models W s} {Q : Op T W}
    {L : Vec X →L[ℂ] Vec Y} {K : Vec Y →L[ℂ] Vec Z}
    (hk : Ext Y Z Q K) (hl : Ext X Y P L) : Ext X Z (Q.comp P) (K.comp L) :=
  fun f x hx => hk _ _ (hl f x hx)

include hc in
private lemma plus {Q : Op D T} {L K : Vec X →L[ℂ] Vec Y}
    (hl : Ext X Y P L) (hk : Ext X Y Q K) : Ext X Y (P+Q) (L+K) := by
  intro f x hx i
  obtain ⟨e,_,he⟩ := smoothMap (hc i) (b.ν i) (Y i)
  apply (he _ _).mpr
  change e (P f i + Q f i) = L x i + K x i
  rw [map_add,(he _ _).mp (hl f x hx i),(he _ _).mp (hk f x hx i)]

include hc in
private lemma residualAdd {Q : Op D T} (h : Residual P) (g : Residual Q) :
    Residual (P+Q) := by
  intro r t X Y
  obtain ⟨L,hl⟩ := h X Y
  obtain ⟨K,hk⟩ := g X Y
  exact ⟨_,plus hc hl hk⟩

include hc in
private lemma residualDiag (A : ∀ i, Action (D.E i) (T.E i))
    (h : ∀ i, Psi.Smoothing (A i)) : Residual (diag A) := by
  intro r t X Y
  apply diagonal X Y A
  intro i
  obtain ⟨L,hl,_⟩ := Quantize.compact (hc i) (b.ν i) (X i) (Y i) (.inl (h i))
  exact ⟨L,hl⟩

include hc in
private lemma boundedDiag {A : ∀ i, Action (D.E i) (T.E i)}
    (h : ∀ i, HasOrder m (A i)) (X : Models D r) (Y : Models T t) (e : t = r-m) :
    ∃ L, Ext X Y (diag A) L :=
  diagonal X Y A fun i => orderMapping (hc i) (h i) (b.ν i) (X i) (Y i) e

private lemma rearrange (A B C : Blocks.Op D D) : A + B - C = A - C + B :=
  add_sub_right_comm A B C

theorem coupledInverse : Specs.IndexGeometry.GEO12.EllipticRegularity.coupledInverse := by
  intro ι inst N hc b D T m P hp R hr
  choose Q hq ha hb using fun i => inverse (hc i) (hp i)
  refine ⟨Q,hq,?_,?_⟩
  · erw [LinearMap.comp_add,rearrange]
    apply residualAdd hc
    · exact residualDiag (D := D) (T := D) hc (fun i => (Q i).comp (P i) - LinearMap.id) ha
    intro r t X Y
    obtain ⟨Z⟩ := models hc T (t-m)
    obtain ⟨L,hl⟩ := hr X Z
    obtain ⟨K,hk⟩ := boundedDiag hc hq Z Y (by ring)
    exact ⟨_,compose hk hl⟩
  · erw [LinearMap.add_comp,rearrange]
    apply residualAdd hc
    · exact residualDiag (D := T) (T := T) hc (fun i => (P i).comp (Q i) - LinearMap.id) hb
    intro r t X Y
    obtain ⟨Z⟩ := models hc D (r+m)
    obtain ⟨L,hl⟩ := hr Z Y
    obtain ⟨K,hk⟩ := boundedDiag hc hq X Z (by ring)
    exact ⟨_,compose hl hk⟩

private lemma inject (X : Models D r) : Function.Injective (Blocks.dist X) := by
  intro x y h
  exact funext fun i => (X i).e.symm.injective (Subtype.ext (congrFun h i))

private lemma represent (X : Models D r) {u : Dis D} (h : Mem D r u) :
    ∃ x, Blocks.dist X x = u := by
  refine ⟨fun i => (X i).e ⟨u i,h i⟩,?_⟩
  funext i
  simp [Blocks.dist]

private lemma lower (X : Models D r) (Z : Models D t) (h : r ≤ t) :
    ∃ I : Vec Z →L[ℂ] Vec X, ∀ x, Blocks.dist X (I x) = Blocks.dist Z x := by
  choose L _ hl using fun i => model_inclusion (X i) (Z i) h
  exact ⟨ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i),
    fun x => funext fun i => hl i (x i)⟩

include hc in
private lemma unique {L K : Vec X →L[ℂ] Vec Y} (hl : Ext X Y P L) (hk : Ext X Y P K) :
    L = K := by
  choose e hd he using fun i => smoothMap (hc i) (b.ν i) (X i)
  have h : DenseRange (Pi.map fun i => ⇑(e i)) := DenseRange.piMap hd
  apply ContinuousLinearMap.ext
  intro x
  refine congrFun (h.equalizer L.continuous K.continuous ?_) x
  funext f i
  have hf := fun i => (he i (f i) _).mpr rfl
  exact (Y i).e.symm.injective (Subtype.ext (regular_unique (hl f _ hf i) (hk f _ hf i)))

include hc in
private lemma compatible {a c : ℝ} {Z : Models D a} {U : Models T c}
    {L : Vec X →L[ℂ] Vec Y} {K : Vec Z →L[ℂ] Vec U}
    (hl : Ext X Y P L) (hk : Ext Z U P K) (h : r ≤ a) (g : t ≤ c)
    {x : Vec X} {z : Vec Z} (e : Blocks.dist X x = Blocks.dist Z z) :
    Blocks.dist Y (L x) = Blocks.dist U (K z) := by
  obtain ⟨I,hi⟩ := lower X Z h
  obtain ⟨J,hj⟩ := lower Y U g
  have a1 : Ext Z Y P (L.comp I) := by
    intro f u hu
    apply hl f (I u)
    rwa [hi]
  have a2 : Ext Z Y P (J.comp K) := by
    intro f u hu
    rw [ContinuousLinearMap.comp_apply,hj]
    exact hk f u hu
  have eq := DFunLike.congr_fun (unique hc a1 a2) z
  change L (I z) = J (K z) at eq
  rw [inject X (e.trans (hi z).symm),eq,hj]

private def Maps (m : ℝ) (P : Op D T) := ∀ {r : ℝ} (X : Models D r) (Y : Models T (r-m)),
  ∃ L, Ext X Y P L

include hc in
private lemma finiteLevel (u : Dis D) : ∃ r, Mem D r u := by
  choose t ht using fun i => finiteOrder (hc i) (D.A i) (u i)
  obtain ⟨r,hr⟩ := (Set.finite_range t).bddBelow
  exact ⟨r,fun i => (inclusion (D.A i) (hr (Set.mem_range_self i))).1 (ht i)⟩

include hc in
private lemma total (hp : Maps m P) (u : Dis D) : ∃! v, Graph m P u v := by
  obtain ⟨r,hr⟩ := finiteLevel (D := D) hc u
  obtain ⟨X⟩ := models hc D r
  obtain ⟨Y⟩ := models hc T (r-m)
  obtain ⟨L,hl⟩ := hp X Y
  obtain ⟨x,hx⟩ := represent X hr
  refine ⟨_,⟨r,X,Y,L,x,hl,hx,rfl⟩,?_⟩
  rintro _ ⟨t,Z,U,K,z,hk,hz,rfl⟩
  rcases le_total r t with h|h
  · exact (compatible hc hl hk h (by linarith) (hx.trans hz.symm)).symm
  · exact compatible hc hk hl h (by linarith) (hz.trans hx.symm)

private lemma sizes (X : Models D r) (x : Vec X) :
    ‖x‖ ≤ Blocks.size D r (Blocks.dist X x) ∧
    Blocks.size D r (Blocks.dist X x) ≤ (Fintype.card ι : ℝ) * ‖x‖ := by
  have e : Blocks.size D r (Blocks.dist X x) = ∑ i, ‖x i‖ := by
    apply Finset.sum_congr rfl
    intro i _
    unfold Blocks.dist
    rw [(X i).norm,(X i).e.apply_symm_apply,ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [e]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (x i))).mpr
    intro i
    exact Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => norm_le_pi_norm x i)

include hc in
private lemma blockGain (hp : Maps m P) {Q : ∀ i, Action (T.E i) (D.E i)}
    (hq : ∀ i, HasOrder (-m) (Q i)) (hs : Residual ((diag Q).comp P - LinearMap.id))
    (le : r ≤ s+m) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v, Graph m P u v → Mem T s v → Mem D r u →
      Mem D (s+m) u ∧ Blocks.size D (s+m) u ≤ C * (Blocks.size T s v + Blocks.size D r u) := by
  obtain ⟨X⟩ := models hc D r
  obtain ⟨Y⟩ := models hc T (r-m)
  obtain ⟨U⟩ := models hc D (s+m)
  obtain ⟨V⟩ := models hc T s
  obtain ⟨I,hi⟩ := lower X U le
  obtain ⟨L,hl⟩ := hp X Y
  obtain ⟨K,hk⟩ := boundedDiag hc hq Y X (by ring)
  obtain ⟨G,hg⟩ := boundedDiag hc hq V U (by ring)
  obtain ⟨R,hr⟩ := hs X U
  have h1 : Ext X X ((diag Q).comp P - LinearMap.id) (I.comp R) := by
    intro f x hx
    rw [ContinuousLinearMap.comp_apply,hi]
    exact hr f x hx
  have h2 : Ext X X ((diag Q).comp P - LinearMap.id)
      (K.comp L - ContinuousLinearMap.id ℂ (Vec X)) := by
    intro f x hx i
    obtain ⟨e,_,he⟩ := smoothMap (hc i) (b.ν i) (X i)
    apply (he _ _).mpr
    change e (diag Q (P f) i - f i) = K (L x) i - x i
    rw [map_sub,(he _ _).mp (hk _ _ (hl f x hx) i),(he _ _).mp (hx i)]
  let C := ‖G‖ + ‖R‖ + 1
  have cp : 0 < C := by unfold C; positivity
  refine ⟨((Fintype.card ι : ℝ)+1)*C, by positivity,?_⟩
  intro u v huv hv hu
  obtain ⟨x,rfl⟩ := represent X hu
  obtain ⟨y,rfl⟩ := represent V hv
  have eq := (total hc hp _).unique
    (show Graph m P (Blocks.dist X x) (Blocks.dist Y (L x)) from ⟨r,X,Y,L,x,hl,rfl,rfl⟩) huv
  have eq1 := inject X ((compatible hc hk hg (by linarith) le eq).trans (hi (G y)).symm)
  have eq2 := DFunLike.congr_fun (unique hc h1 h2) x
  change I (R x) = K (L x) - x at eq2
  have eq3 : I (G y - R x) = x := by rw [map_sub,← eq1,eq2,sub_sub_cancel]
  have eu : Blocks.dist U (G y - R x) = Blocks.dist X x := by rw [← hi,eq3]
  have hnorm : ‖G y - R x‖ ≤ C * (Blocks.size T s (Blocks.dist V y) +
      Blocks.size D r (Blocks.dist X x)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (sizes V y).1 (sizes X x).1) cp.le)
    rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add
      ((G.le_opNorm y).trans (mul_le_mul_of_nonneg_right
        (by unfold C; linarith [norm_nonneg R]) (norm_nonneg _)))
      ((R.le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (by unfold C; linarith [norm_nonneg G]) (norm_nonneg _))))
  constructor
  · rw [← eu]
    exact fun i => ((U i).e.symm _).property
  · rw [mul_assoc]
    exact (show Blocks.size D (s+m) (Blocks.dist X x) ≤ _ from eu ▸ (sizes U (G y - R x)).2).trans
      (mul_le_mul (by linarith) hnorm (norm_nonneg _) (by positivity))

theorem coupledEstimate : Specs.IndexGeometry.GEO12.EllipticRegularity.coupledEstimate := by
  intro ι inst N hc b D T m P hp R hr
  obtain ⟨Q,hq,hs,_⟩ := coupledInverse hc P hp R hr
  have hm : Maps m (diag P + R) := by
    intro r X Y
    obtain ⟨L,hl⟩ := diagonal X Y P fun i =>
      mapping (hc i) (classical (hp i)) (b.ν i) (X i) (Y i)
    obtain ⟨K,hk⟩ := hr X Y
    exact ⟨_,plus hc hl hk⟩
  refine ⟨total hc hm,?_⟩
  intro s
  obtain ⟨C,hC,h⟩ := blockGain hc hm hq hs (s := s) (r := s+m-1) (by linarith)
  refine ⟨C,hC,?_⟩
  intro u v huv hv
  apply h u v huv hv
  obtain ⟨r,hr⟩ := finiteLevel (D := D) hc u
  rcases le_total (s+m-1) r with le|le
  · exact fun i => (inclusion (D.A i) le).1 (hr i)
  obtain ⟨_,_,hh⟩ := blockGain hc hm hq hs (s := s) (r := r) (by linarith)
  exact fun i => (inclusion (D.A i) (show s+m-1 ≤ s+m by linarith)).1 ((hh u v huv hv hr).1 i)

end IndexGeometry.GEO12.EllipticRegularity

namespace IndexGeometry.GEO12.EllipticRegularity
open scoped ContDiff
open Set MeasureTheory Psi Sobolev.Scale ClosedDuality Fredholm SobolevCore BundleCalculus Quantize
open Blocks (LocalSmooth)
open P102.U4 (WholeTests testToSchwartz)
open BundleProductKernel (single)
open LocalCalculus (values pairSection fitsDst)
open private synth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open private homogeneousBound from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
set_option maxHeartbeats 1800000

private lemma flatMap {n k : ℕ} (e : n = k) (s m : ℝ)
    {U : TopologicalSpace.Opens (E n)} {V : TopologicalSpace.Opens (E k)}
    (χ : TestSpace U) (η : TestSpace V)
    (g : E n × E k → ℂ) (hg : ContDiff ℝ ∞ g) :
    ∃ F : Hilbert k → Hilbert n, Continuous F ∧
    ∀ (u : WholeTests k ℂ) (v : WholeTests n ℂ),
      synth (s-m) (F (J s (testToSchwartz k ℂ u))) (testToSchwartz n ℂ v) =
        ∫ z, g z * ((v z.1 * χ z.1) * (u z.2 * η z.2))
          ∂(euclideanVolume n).prod (euclideanVolume k) := by
  subst k
  obtain ⟨p,hp,ep⟩ := ProperAction.smooth_amplitude hg ⊤ m
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit hp
  obtain ⟨d,hd,hs,he⟩ := ProperAction.localized_amplitude hp hL (ambientTest χ) (ambientTest η)
  obtain ⟨F,hc,hf⟩ := symbol_map hd (ambientTest χ).hasCompactSupport hs s
  refine ⟨F,hc,fun u v => ?_⟩
  rw [hf]
  change testPairing (JointExpansions.AN19.Op d u) v = _
  rw [← he,kernelAction,ep L hL]
  rfl

private lemma cutTwice {n : ℕ} {U : TopologicalSpace.Opens (E n)}
    (χ : TestSpace U) (v : WholeTests n ℂ) :
    cutBy (larger χ) (ambientTest (cutBy χ v)) = cutBy χ v := by
  ext t
  change v t * χ t * larger χ t = v t * χ t
  by_cases h : t ∈ tsupport χ
  · rw [larger_eq χ t h,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport h]

variable {M N : Manifold} {D U : SmoothBundle M ℂ} {V T : SmoothBundle N ℂ}
  (hM : Closed M) (hN : Closed N) (e : N.dim = M.dim)
  (C : Presentation D U) (H : Presentation V T)
  {d : IndexGeometry.GEO12.PositiveDensity M} {d' : IndexGeometry.GEO12.PositiveDensity N}
  (ν : Sobolev.DensityMeasure d) (μ : Sobolev.DensityMeasure d')
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s m : ℝ}
  (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d' B (s-m))
  (P : D.sections →ₗ[ℂ] T.sections) (hp : LocalSmooth C H P)

include hM e hp in
private lemma crossBlock {i : H.atlas.Index} {j : C.atlas.Index}
    (a : Fin T.rank) (b : Fin D.rank) (χ : TestSpace (patch H.atlas i))
    (η : TestSpace (patch C.atlas j)) :
    ∃ F : Ambient (localization hM A) D.rank → Hilbert N.dim, Continuous F ∧
      ∀ (f : D.sections) (x : X.V), Regular ν f.val (X.e.symm x).val →
      ∃ z : D.sections, sectionSupport z ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
        (∀ u, C.base u ∈ (C.atlas.chart j).source →
          D.coord (C.center j) u (z.val u) = Pi.single b
            (η (C.atlas.chart j (C.base u)) * D.coord (C.center j) u (f.val u) b)) ∧
        ∀ v : WholeTests N.dim ℂ,
          synth (s-m) (F (mc hM A X x)) (testToSchwartz N.dim ℂ v) =
            pairSection H (fitsDst H) i (single a (cutBy χ v)) (P z) := by
  let : CompactSpace (bundleAtlas D hM).Base := hM.1
  obtain ⟨g,hg,he⟩ := hp i j a b (larger χ) (larger η)
  obtain ⟨L,hc,hl⟩ := flatMap e s m χ η g hg
  let θ := widen hM C (larger η)
  refine ⟨fun w => L (reconstruct (localization hM A) s (frames D hM) b θ w),
    hc.comp (reconstruct_cont _ _ _ _ _),?_⟩
  intro f x hx
  let hf := smooth_fieldSection hM (E := D) f
  let φ := ambientTest (cutSection hf θ b)
  have eq : reconstruct (localization hM A) s (frames D hM) b θ (mc hM A X x) =
      J s (testToSchwartz M.dim ℂ φ) := by
    unfold mc
    erw [reconstruct_coords (Sobolev.Scale.localization hM A) (chartMember hM A s (X.e.symm x)) b θ]
    apply raw_regular (regular_repr hM A ν _ f hx)
    · intro t
      change θ t * chartValue (fieldSection hM f.val) _ t b = _
      simp [chartValue,t.property]
    · intro t ht
      change θ t * chartValue (fieldSection hM f.val) _ t b = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht (θ.tsupport_subset h)),zero_mul]
  obtain ⟨z,hz,ez⟩ := LocalCalculus.realizeTest C j b (cutBy η φ)
  refine ⟨z,hz,?_,?_⟩
  · intro u hu
    funext c
    rw [← ez u hu c]
    by_cases h : c = b
    · subst c
      simp only [single,if_true,Pi.single_eq_same]
      let t := C.atlas.chart j (C.base u)
      change θ t * chartValue (fieldSection hM f.val) (C.center j) t b * η t = η t * _
      by_cases ht : t ∈ tsupport η
      · have ht' := patchBack hM C j (η.tsupport_subset ht)
        rw [show θ t = 1 from larger_eq η t ht,one_mul,mul_comm]
        simp only [chartValue,ht'.1,indicator_of_mem]
        change _ * Sobolev.complexify (D.coord _ ((bundleChart D hM (C.center j)).symm t)
          (f.val _) b) = _
        rw [ht'.2,LocalCalculus.back_chart C j hu]
        rfl
      · simp [image_eq_zero_of_notMem_tsupport ht]
    · simp [single,h]
  · intro v
    dsimp only
    rw [eq,hl]
    have h := he (ambientTest (cutBy η φ)) (ambientTest (cutBy χ v)) z hz
    change (∀ x, _ → ∀ c, single b (cutBy (larger η) (ambientTest (cutBy η φ))) c _ = _) →
      pairSection H (fitsDst H) i (single a (cutBy (larger χ) (ambientTest (cutBy χ v)))) (P z) = _ at h
    rw [cutTwice,cutTwice] at h
    exact (h ez).symm

include hM hN e hp in
private lemma crossBound (i : H.atlas.Index) (k : Fin B.count) (a : Fin T.rank)
    (eq : B.center k = H.center i) (h : tsupport (localCut hN B k) ⊆ patch H.atlas i) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val → Regular μ (P f).val (Y.e.symm y).val →
      ‖mc hN B Y y (k,a)‖ ≤ R * ‖mc hM A X x‖ := by
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨L⟩ := ClosedDuality.localization C.atlas
  let χ : TestSpace (patch H.atlas i) :=
    ⟨localCut hN B k,(localCut hN B k).contDiff,(localCut hN B k).hasCompactSupport,h⟩
  choose F hc hf using fun l b => crossBlock (m := m) hM e C H ν X P hp a b χ (L.cut l)
  let G := fun w => factor N.dim • ∑ l, ∑ b, F l b w
  have cg : Continuous G := (continuous_finsetSum Finset.univ fun l _ =>
    continuous_finsetSum Finset.univ fun b _ => hc l b).const_smul (factor N.dim)
  have he (f : D.sections) (x : X.V) (y : Y.V) (hx : Regular ν f.val (X.e.symm x).val)
      (hy : Regular μ (P f).val (Y.e.symm y).val) : mc hN B Y y (k,a) = G (mc hM A X x) := by
    choose z hz ez he using fun l b => hf l b f x hx
    apply outputPiece hN H μ Y _ y hy i k a eq h
    intro v
    simp_rw [synth_sum,he]
    rw [← sumInputs C L.idx L.cut L.unity f z hz ez]
    simp only [map_sum]
    rfl
  obtain ⟨R,hR,hr⟩ := homogeneousBound G cg
  obtain ⟨u,_,hu⟩ := smoothMap hM ν X
  obtain ⟨v,_,hv⟩ := smoothMap hN μ Y
  refine ⟨R,hR,?_⟩
  intro f x y hx hy
  rw [he f x y hx hy]
  apply hr
  intro c
  have h1 : Regular ν (c • f).val (X.e.symm (c • x)).val := by
    rw [hu,map_smul,(hu f x).mp hx]
  have h2 : Regular μ (P (c • f)).val (Y.e.symm (c • y)).val := by
    rw [hv,map_smul,map_smul,(hv _ _).mp hy]
  have hx' : mc hM A X (c • x) = c • mc hM A X x := by
    simpa [show scalarHom ℂ c = c from rfl] using mc_comb hM A X x x c 0
  have hy' : mc hN B Y (c • y) = c • mc hN B Y y := by
    simpa [show scalarHom ℂ c = c from rfl] using mc_comb hN B Y y y c 0
  rw [← hx',← he _ _ _ h1 h2,hy',← he f x y hx hy]
  rfl

include hM hN e hp in
private lemma crossExtension {t : ℝ} (Z : Sobolev.Scale.Model d' B t) :
    ∃ L : X.V →L[ℂ] Z.V, ∀ (f : D.sections) (x : X.V),
      Regular ν f.val (X.e.symm x).val → Regular μ (P f).val (Z.e.symm (L x)).val := by
  obtain ⟨W,j,hj⟩ := outputPartition hN H
  obtain ⟨Y⟩ := model_exists (d := d') hN W (s-(s-t))
  have hb (i : Fin W.count × Fin T.rank) :=
    crossBound hM hN e C H ν μ X Y P hp (j i.1) i.1 i.2 (hj i.1).1 (hj i.1).2.2
  choose c hc h using hb
  let R := Real.sqrt (∑ i, c i ^ 2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨u,hd,hu⟩ := smoothMap hM ν X
  obtain ⟨v,_,hv⟩ := smoothMap hN μ Y
  have bnd (f : D.sections) : ‖(v.comp P) f‖ ≤ R * ‖u f‖ := by
    let y := v (P f)
    have hh : ‖mc hN W Y y‖ ≤ R * ‖mc hM A X (u f)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)),
        PiLp.norm_sq_eq_of_L2,mul_pow,show R ^ 2 = ∑ i, c i ^ 2 from
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i f _ _ ((hu _ _).mpr rfl) ((hv _ _).mpr rfl)) 2
    rw [mc_norm,mc_norm,e,mul_left_comm R] at hh
    exact (mul_le_mul_iff_right₀ (factor_pos M.dim)).mp hh
  let L := (v.comp P).extendOfNorm u
  have hl (f : D.sections) (x : X.V) (hx : Regular ν f.val (X.e.symm x).val) :
      Regular μ (P f).val (Y.e.symm (L x)).val := by
    unfold L
    rw [← (hu f x).mp hx,LinearMap.extendOfNorm_eq hd ⟨R,bnd⟩]
    exact (hv _ _).mpr rfl
  have transfer {l : ℝ} (Y' : Sobolev.Scale.Model d' W l) (Z' : Sobolev.Scale.Model d' B t)
      (eq : l = t) : ∃ J : Y'.V →L[ℂ] Z'.V, ∀ x, (Z'.e.symm (J x)).val = (Y'.e.symm x).val := by
    subst l
    exact changePartition hN Y' Z'
  obtain ⟨J,hJ⟩ := transfer Y Z (by ring)
  refine ⟨J.comp L,fun f x hx => ?_⟩
  rw [ContinuousLinearMap.comp_apply,hJ]
  exact hl f x hx

open Blocks in
theorem smoothMatrix : Specs.IndexGeometry.GEO12.EllipticRegularity.smoothMatrix := by
  intro ι inst N hc e b D T C R hr r t X Y
  choose L hl using fun i j => crossExtension (hc j) (hc i) (e i j) (C j) (C i)
    (b.ν j) (b.ν i) (X j) (R i j) (hr i j) (Y i)
  refine ⟨ContinuousLinearMap.pi fun i => ∑ j, (L i j).comp (ContinuousLinearMap.proj j),?_⟩
  intro f x hx i
  obtain ⟨v,_,hv⟩ := smoothMap (hc i) (b.ν i) (Y i)
  apply (hv _ _).mpr
  change v ((∑ j, (R i j).comp (LinearMap.proj j)) f) =
    (∑ j, (L i j).comp (ContinuousLinearMap.proj j)) x
  rw [LinearMap.sum_apply,map_sum,ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (hv _ _).mp (hl i j (f j) (x j) (hx j))

end IndexGeometry.GEO12.EllipticRegularity

namespace IndexGeometry.GEO12.EllipticRegularity
open scoped ContDiff
open MeasureTheory ProperCalculus ProperCalculus.Families Fredholm
open Psi Quantize LocalCalculus
open BundleProductKernel (single action_single)
open P102.U4 (WholeTests)
open private pairCLM pair_apply pair_comm pair_ext TestBound test_continuity extend_action
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
set_option maxHeartbeats 1800000
private abbrev WT (n : ℕ) := WholeTests n ℂ
variable {n k : ℕ}

private def integ (g : E n × E k → ℂ) (u : WT k) (v : WT n) :=
  ∫ z, g z * (v z.1 * u z.2) ∂(euclideanVolume n).prod (euclideanVolume k)

private def Transposable (S : WT n →L[ℂ] WT n) :=
  ∃ P : SF (⊤ : TopologicalSpace.Opens (E n)) →L[ℂ] SF (⊤ : TopologicalSpace.Opens (E n)),
    ∀ f (v : WT n), testPairing (P f).val v = testPairing f.val (S v)

private lemma moveOut (e : n = k) {S : WT n →L[ℂ] WT n} (h : Transposable S)
    {g : E n × E k → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∃ f : E n × E k → ℂ, ContDiff ℝ ∞ f ∧ ∀ u v, integ f u v = integ g u (S v) := by
  subst k
  obtain ⟨P,hp⟩ := h
  have h' : Families.Smooth ⊤ g := hg.contDiffOn
  have hf := field_smooth P h' []
  refine ⟨field P h' [],contDiffOn_univ.mp (by simpa [Families.Smooth,kernelDomain,Set.prod_univ] using hf),?_⟩
  intro u v
  have eq := action_field h' P S hp u v
  rw [kernelAction,kernelAction,smoothKernel_apply hf,smoothKernel_apply h'] at eq
  exact eq

private lemma swapInt (e : n = k) {g : E n × E k → ℂ} (hg : ContDiff ℝ ∞ g)
    (u : WT k) (v : WT n) : integ (g ∘ Prod.swap) v u = integ g u v := by
  subst k
  have h' : Families.Smooth ⊤ g := hg.contDiffOn
  have eq := action_swap h' v u
  rw [kernelAction,kernelAction,smoothKernel_apply (smooth_swap h'),smoothKernel_apply h'] at eq
  exact eq

private lemma moveIn (e : n = k) {S : WT k →L[ℂ] WT k} (h : Transposable S)
    {g : E n × E k → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∃ f : E n × E k → ℂ, ContDiff ℝ ∞ f ∧ ∀ u v, integ f u v = integ g (S u) v := by
  obtain ⟨f,hf,he⟩ := moveOut e.symm h (hg.comp (contDiff_snd.prodMk contDiff_fst))
  refine ⟨f ∘ Prod.swap,hf.comp (contDiff_snd.prodMk contDiff_fst),fun u v => ?_⟩
  rw [swapInt e.symm hf,he]
  exact swapInt e hg _ _

private lemma sumInt {ι : Type} [Fintype ι] (g : ι → E n × E k → ℂ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (u : WT k) (v : WT n) :
    integ (fun z => ∑ i, g i z) u v = ∑ i, integ (g i) u v := by
  unfold integ euclideanVolume
  simp_rw [Finset.sum_mul]
  apply integral_finsetSum
  intro i _
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hg i).continuous.mul ((v.continuous.comp continuous_fst).mul
      (u.continuous.comp continuous_snd))
  · apply (v.hasCompactSupport.prod u.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change g i z * (v z.1 * u z.2) ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hz)),
      subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩

private lemma adjointPair (t s : WT n → WT n) (bt : TestBound t) (bs : TestBound s)
    (adj : ∀ u v, pairCLM v (t u) = pairCLM (s v) u) :
    ∃ T : WT n →L[ℂ] WT n, Transposable T ∧ ∀ u, T u = t u := by
  have linear (f g : WT n → WT n) (h : ∀ u v, pairCLM v (f u) = pairCLM (g v) u) :
      ∃ L : WT n →ₗ[ℂ] WT n, ∀ u, L u = f u := by
    exact ⟨{ toFun := f
             map_add' := fun x y => pair_ext fun w => by rw [map_add,h,h,h,map_add]
             map_smul' := fun c x => pair_ext fun w => by rw [map_smul,h,h,map_smul]; rfl },fun _ => rfl⟩
  have adj' (u v) : pairCLM v (s u) = pairCLM (t v) u := by
    rw [pair_comm,← adj,pair_comm]
  obtain ⟨T,hT⟩ := linear t s adj
  obtain ⟨S,hS⟩ := linear s t adj'
  have bT : TestBound T := by simpa only [TestBound,hT] using bt
  have bS : TestBound S := by simpa only [TestBound,hS] using bs
  have a (u v) : pairCLM v (T u) = pairCLM (S v) u := by rw [hT,hS,adj]
  have b (u v) : pairCLM v (S u) = pairCLM (T v) u := by rw [hS,hT,adj']
  let F : WT n →L[ℂ] WT n := ⟨T,test_continuity T S bT a⟩
  let G : WT n →L[ℂ] WT n := ⟨S,test_continuity S T bS b⟩
  obtain ⟨P,_,hp⟩ := extend_action G F bT b
  exact ⟨F,⟨P,hp⟩,hT⟩

open ClosedDuality (larger larger_eq)
private lemma sandwich {U : TopologicalSpace.Opens (E n)} (χ : TestSpace U)
    (F : WT n → TestSpace U → ℂ)
    (h : ∀ u, BundleProductKernel.Local.Represents
      (fun v => F u (BundleProductKernel.Local.cut (larger χ) v))) :
    ∃ t : WT n → WT n, TestBound t ∧ ∀ u v, F u (cutBy χ v) = pairCLM v (t u) := by
  unfold BundleProductKernel.Local.Represents at h
  choose f hf using h
  refine ⟨fun u => ambientTest (cutBy χ (ambientTest (f u))),?_,?_⟩
  · intro C _ _
    exact ⟨tsupport χ,Set.subset_univ _,χ.hasCompactSupport,fun u _ => tsupport_mul_subset_right⟩
  intro u v
  have eq : BundleProductKernel.Local.cut (larger χ) (cutBy χ v) = cutBy χ v := cutTwice χ v
  have he := hf u (cutBy χ v)
  dsimp only at he
  rw [eq,pair_apply] at he
  rw [he,pair_apply]
  apply integral_congr_ae
  filter_upwards with x
  change f u x * (v x * χ x) = f u x * χ x * v x
  ring

private lemma localMaps {p q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A p}
    {B : FrameBundle A q} {K : BundleKernel D B} {m : ℝ} (hk : IsBundlePsi m K)
    {i j : A.Index} (a : Fin q) (b : Fin p)
    (χ : TestSpace (patch A i)) (η : TestSpace (patch A j)) :
    ∃ T S : WT n →L[ℂ] WT n, Transposable T ∧ Transposable S ∧
      ∀ u v, K.val i j a b (productTest (cutBy χ v) (cutBy η u)) = pairCLM v (T u) ∧
        K.val i j a b (productTest (cutBy χ v) (cutBy η u)) = pairCLM u (S v) := by
  obtain ⟨t,bt,ht⟩ := sandwich χ (fun u v => K.val i j a b (productTest v (cutBy η u)))
    fun u => BundleProductKernel.Local.forward hk i j a b _ _
  obtain ⟨s,bs,hs⟩ := sandwich η (fun v u => K.val i j a b (productTest (cutBy χ v) u))
    fun v => BundleProductKernel.Local.backward hk i j a b _ _
  obtain ⟨T,hT,eT⟩ := adjointPair t s bt bs fun u v =>
    (ht u v).symm.trans ((hs v u).trans (pair_comm _ _))
  obtain ⟨S,hS,eS⟩ := adjointPair s t bs bt fun v u =>
    (hs v u).symm.trans ((ht u v).trans (pair_comm _ _))
  exact ⟨T,S,hT,hS,fun u v => by rw [eT,eS]; exact ⟨ht u v,hs v u⟩⟩

variable {M N : Manifold} {D U : SmoothBundle M ℂ} {V T : SmoothBundle N ℂ}
  (C : Presentation D U) (H : Presentation V T)

private def Sample {j : C.atlas.Index} (b : Fin D.rank) (η : TestSpace (patch C.atlas j))
    (u : WT M.dim) (f : D.sections) :=
  sectionSupport f ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
    ∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ c,
      single b (cutBy η u) c (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (f.val x) c

private def probe {i : C.atlas.Index} (a : Fin U.rank) (χ : TestSpace (patch C.atlas i))
    (v : WT M.dim) := pairSection C (fitsDst C) i (single a (cutBy χ v))

private lemma entry {R : D.sections →ₗ[ℂ] T.sections} (h : Blocks.LocalSmooth C H R)
    {i : H.atlas.Index} {j : C.atlas.Index} (a : Fin T.rank) (b : Fin D.rank)
    (χ : TestSpace (patch H.atlas i)) (η : TestSpace (patch C.atlas j)) :
    ∃ g : E N.dim × E M.dim → ℂ, ContDiff ℝ ∞ g ∧
      ∀ u v f, Sample C b η u f → probe H a χ v (R f) = integ g u v := by
  obtain ⟨g,hg,he⟩ := h i j a b χ η
  exact ⟨g,hg,fun u v f hf => he u v f hf.1 hf.2⟩

private def readCut (hM : Closed M) {j : C.atlas.Index}
    (b : Fin D.rank) (η : TestSpace (patch C.atlas j)) (f : D.sections) :=
  ambientTest (inputCut hM C f η b)

private lemma readVal (hM : Closed M) {j : C.atlas.Index}
    (b : Fin D.rank) (η : TestSpace (patch C.atlas j)) (f : D.sections)
    {t : E M.dim} (ht : t ∈ patch C.atlas j) :
    readCut C hM b η f t = η t * values C D j f b t := by
  have ht' := patchBack hM C j ht
  change η t * chartValue (Sobolev.Scale.fieldSection hM f.val) (C.center j) t b = _
  simp only [chartValue,ht'.1]
  change η t * Sobolev.complexify (D.coord _ ((Sobolev.Scale.bundleChart D hM (C.center j)).symm t)
    (f.val _) b) = _
  rw [ht'.2]
  rfl

private lemma probe_read (hM : Closed M) {j : C.atlas.Index}
    (b : Fin D.rank) (η : TestSpace (patch C.atlas j)) (f : D.sections) (v : WT M.dim) :
    probe (reversePair C) b η v f = pairCLM v (readCut C hM b η f) := by
  unfold probe pairSection
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single b]
  · simp only [single,if_true,pair_apply]
    apply integral_congr_ae
    filter_upwards with t
    change values C D j f b t * (v t * η t) = readCut C hM b η f t * v t
    by_cases h : t ∈ tsupport η
    · rw [readVal C hM b η f (η.tsupport_subset h)]
      ring
    · have hz : readCut C hM b η f t = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => h (inputCut_sup hM C f η b ht))
      rw [hz,image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero,zero_mul]
  · intro c hc
    simp [single,hc,testPairing]

private lemma pieces (hM : Closed M) (L : FiniteLocalization C.atlas) (f : D.sections) :
    ∃ z : Fin L.count → Fin D.rank → D.sections, (∑ l, ∑ b, z l b) = f ∧
      ∀ l b, Sample C b (larger (L.cut l)) (readCut C hM b (L.cut l) f) (z l b) := by
  choose z hz ez using fun l b =>
    realizeTest C (L.idx l) b (cutBy (larger (L.cut l)) (readCut C hM b (L.cut l) f))
  refine ⟨z,?_,fun l b => ⟨hz l b,ez l b⟩⟩
  apply sumInputs C L.idx L.cut L.unity f z hz
  intro l b x hx
  funext c
  rw [← ez l b x hx c]
  by_cases h : c = b
  · subst c
    simp only [single,if_true,Pi.single_eq_same]
    let t := C.atlas.chart (L.idx l) (C.base x)
    change readCut C hM b (L.cut l) f t * larger (L.cut l) t = _
    rw [readVal C hM b (L.cut l) f ((C.atlas.chart (L.idx l)).map_source hx)]
    by_cases ht : t ∈ tsupport (L.cut l)
    · rw [larger_eq _ _ ht,mul_one]
      unfold values
      rw [back_chart C _ hx]
    · change L.cut l t * _ * _ = L.cut l t * _
      rw [image_eq_zero_of_notMem_tsupport ht,zero_mul,zero_mul,zero_mul]
  · simp [single,h]

private lemma testAction {Q : Action D U} (hq : Positioned C Q)
    {i j : C.atlas.Index} (a : Fin U.rank) (b : Fin D.rank)
    (χ : TestSpace (patch C.atlas i)) (η : TestSpace (patch C.atlas j)) :
    ∃ F G : WT M.dim →L[ℂ] WT M.dim, Transposable F ∧ Transposable G ∧
      ∀ u v f, Sample C b η u f →
        probe C a χ v (Q f) = pairCLM v (F u) ∧ probe C a χ v (Q f) = pairCLM u (G v) := by
  rcases hq with rfl | ⟨m,K,ha,hk⟩
  · have hz : Transposable (0 : WT M.dim →L[ℂ] WT M.dim) := by
      refine ⟨0,fun f v => ?_⟩
      change testPairing (fun _ => 0) v = testPairing f.val (fun _ => 0)
      simp [testPairing]
    exact ⟨0,0,hz,hz,fun u v f _ => by simp⟩
  obtain ⟨F,G,hF,hG,he⟩ := localMaps hk a b χ η
  refine ⟨F,G,hF,hG,fun u v f hf => ?_⟩
  have hh := he u v
  rw [← BundleProductKernel.action_single,ha i j f hf.1 _ hf.2] at hh
  exact hh

private lemma sumRows {r p : ℕ} (g : Fin r → Fin p → E n × E k → ℂ)
    (hg : ∀ l b, ContDiff ℝ ∞ (g l b)) :
    ∃ w : E n × E k → ℂ, ContDiff ℝ ∞ w ∧
      ∀ u v, integ w u v = ∑ l, ∑ b, integ (g l b) u v := by
  have h (l) : ContDiff ℝ ∞ (fun z => ∑ b, g l b z) :=
    ContDiff.sum fun b _ => hg l b
  refine ⟨fun z => ∑ l, ∑ b, g l b z,ContDiff.sum fun l _ => h l,fun u v => ?_⟩
  exact (sumInt _ h u v).trans (Finset.sum_congr rfl fun l _ => sumInt _ (hg l) u v)

private lemma postSmooth (hN : Closed N) (e : N.dim = M.dim)
    {R : D.sections →ₗ[ℂ] T.sections} (h : Blocks.LocalSmooth C H R)
    {Q : Action T V} (hq : Positioned (reversePair H) Q) :
    Blocks.LocalSmooth C (reversePair H) (Q.comp R) := by
  let := hN.1
  let : CompactSpace H.atlas.Base := H.base.compactSpace
  obtain ⟨L⟩ := ClosedDuality.localization H.atlas
  intro i j a b χ η
  choose F G _ hG he using fun l c =>
    testAction (reversePair H) hq a c χ (larger (L.cut l))
  choose g hg eg using fun l c => entry C H h c b (L.cut l) η
  choose w hw ew using fun l c => moveOut e (hG l c) (hg l c)
  obtain ⟨p,hp,ep⟩ := sumRows w hw
  refine ⟨p,hp,fun u v f hs hf => ?_⟩
  change probe (reversePair H) a χ v (Q (R f)) = integ p u v
  obtain ⟨z,hz,ez⟩ := pieces (reversePair H) hN L (R f)
  rw [← hz,map_sum,map_sum,ep]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(he l c _ v _ (ez l c)).2,ew,← eg l c u _ f ⟨hs,hf⟩]
  exact (pair_comm _ _).trans (probe_read (reversePair H) hN c (L.cut l) (R f) _).symm

private lemma preSmooth (hM : Closed M) (e : N.dim = M.dim)
    {R : D.sections →ₗ[ℂ] T.sections} (h : Blocks.LocalSmooth C H R)
    {Q : Action U D} (hq : Positioned (reversePair C) Q) :
    Blocks.LocalSmooth (reversePair C) H (R.comp Q) := by
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨L⟩ := ClosedDuality.localization C.atlas
  intro i j a b χ η
  choose F G hF _ he using fun l c => testAction (reversePair C) hq c b (L.cut l) η
  choose g hg eg using fun l c => entry C H h a c χ (larger (L.cut l))
  choose w hw ew using fun l c => moveIn e (hF l c) (hg l c)
  obtain ⟨p,hp,ep⟩ := sumRows w hw
  refine ⟨p,hp,fun u v f hs hf => ?_⟩
  change probe H a χ v (R (Q f)) = integ p u v
  obtain ⟨z,hz,ez⟩ := pieces C hM L (Q f)
  rw [← hz,map_sum,map_sum,ep]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have eq : readCut C hM c (L.cut l) (Q f) = F l c u := by
    apply pair_ext
    intro t
    exact (probe_read C hM c (L.cut l) (Q f) t).symm.trans (he l c u t f ⟨hs,hf⟩).1
  rw [ew,← eq]
  exact eg l c _ _ _ (ez l c)

open Blocks in
theorem smoothInverse : Specs.IndexGeometry.GEO12.EllipticRegularity.smoothInverse := by
  intro ι inst N hc e b D T m C P hp R hr
  choose Q hq pos ha hb using fun i => positionedInverse (hc i) (C i) (hp i)
  refine ⟨Q,hq,?_,?_⟩
  · erw [LinearMap.comp_add,rearrange]
    refine ⟨fun i => (Q i).comp (P i) - LinearMap.id,
      fun i j => (Q i).comp (R i j),?_,ha,fun i j =>
        ⟨T.E j,T.E i,C j,reversePair (C i),
         postSmooth (C j) (C i) (hc i) (e i j) (hr i j) (pos i)⟩⟩
    apply congrArg (fun S : Blocks.Op D D => (diag Q).comp (diag P) - LinearMap.id + S)
    apply LinearMap.ext
    intro f
    funext i
    change Q i ((∑ j, (R i j).comp (LinearMap.proj j)) f) =
      (∑ j, ((Q i).comp (R i j)).comp (LinearMap.proj j)) f
    rw [LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
    rfl
  · erw [LinearMap.add_comp,rearrange]
    refine ⟨fun i => (P i).comp (Q i) - LinearMap.id,
      fun i j => (R i j).comp (Q j),?_,hb,fun i j =>
        ⟨D.E j,D.E i,reversePair (C j),C i,
         preSmooth (C j) (C i) (hc j) (e i j) (hr i j) (pos j)⟩⟩
    apply congrArg (fun S : Blocks.Op T T => (diag P).comp (diag Q) - LinearMap.id + S)
    apply LinearMap.ext
    intro f
    funext i
    change (∑ j, (R i j).comp (LinearMap.proj j)) (diag Q f) =
      (∑ j, ((R i j).comp (Q j)).comp (LinearMap.proj j)) f
    rw [LinearMap.sum_apply,LinearMap.sum_apply]
    rfl

end IndexGeometry.GEO12.EllipticRegularity
