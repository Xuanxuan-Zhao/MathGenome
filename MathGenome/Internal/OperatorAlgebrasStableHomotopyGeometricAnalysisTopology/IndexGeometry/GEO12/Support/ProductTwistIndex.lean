import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductTwistIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftLocalizationTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol

noncomputable section
open scoped Manifold Topology ContDiff
namespace IndexGeometry.GEO12.CompactProduct.Twist
open LinearMap Module LiftBundleGeometry Psi Set
set_option maxHeartbeats 1200000

section
variable {X : Manifold} {E F : SmoothBundle X ℂ}

theorem adjointIndex (hc : Closed X) {B : Action E F} (he : Elliptic 1 B)
    {δ : PositiveDensity X} (μ : Sobolev.DensityMeasure δ)
    (h : E.Metric) (k : F.Metric) (C : Action F E)
    (adj : ∀ s t, Sobolev.l2Pair μ k univ (B s).val t.val =
      Sobolev.l2Pair μ h univ s.val (C t).val) :
    D01_01.HasIndex 1 B ((finrank ℂ (ker B) : ℤ) - finrank ℂ (ker C)) := by
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hc E
  obtain ⟨V⟩ := Sobolev.Scale.partition_exists hc F
  obtain ⟨K,hK,_,_,_,H⟩ := (C01_04.elliptic hc he μ h k U V).2.2
  have eq : K = ker C := by
    ext v
    exact (hK v).trans (C01_04.null_iff_adjoint hc U h k C adj v)
  obtain ⟨W⟩ := Sobolev.Scale.model_exists (d := δ) hc U (0+1)
  obtain ⟨Y⟩ := Sobolev.Scale.model_exists (d := δ) hc V 0
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := δ) hc V (-0)
  obtain ⟨i,j,_,_,L,hi,hj,_,_,hl,hf,_,_,⟨e,_⟩,_⟩ := H 0 W Y Z
  obtain ⟨c⟩ := D01_01.smoothCokernel hc he hl hf hi hj
  have hi' : D01_01.HasIndex 1 B B.index := D01_01.smoothIndex hc he
  rw [LinearMap.index_eq_finrank_sub,c.finrank_eq,e.finrank_eq,eq] at hi'
  exact @hi'

variable {G : CompactGroup} {P : Principal G X} {U : Type} [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G.G U} {A : Action E F}
  {S : TwistModel P E ρ} {T : TwistModel P F ρ}
  {B : Action S.bundle T.bundle}

lemma graphKernel (hg : ∀ s, TwistGraph A (S.read s) (T.read (B s))) (s : S.bundle.sections) :
    s ∈ ker B ↔ S.read s ∈ solutions P A ρ := by
  change B s = 0 ↔ TwistGraph A (S.read s) (0 : twisted P F ρ)
  constructor
  · intro hs
    simpa only [hs,map_zero] using hg s
  rintro ⟨v,hv,hp⟩
  obtain ⟨u,hu,ho⟩ := hg s
  have e : u = v := by
    funext i f
    apply Subtype.ext
    funext x
    rw [hu,hv]
  subst v
  apply T.read.injective
  rw [map_zero]
  apply Subtype.ext
  funext a q k
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub,ho,hp,sub_self]

def kernelEquiv (hg : ∀ s, TwistGraph A (S.read s) (T.read (B s))) :
    ker B ≃ₗ[ℂ] solutions P A ρ where
  toFun s := ⟨S.read s.val,(graphKernel hg _).mp s.property⟩
  invFun t := ⟨S.read.symm t.val,(graphKernel hg _).mpr (by simp [t.property])⟩
  left_inv s := Subtype.ext (S.read.symm_apply_apply _)
  right_inv t := Subtype.ext (S.read.apply_symm_apply _)
  map_add' s t := Subtype.ext (map_add S.read _ _)
  map_smul' r s := Subtype.ext (map_smul S.read _ _)

theorem countedIndex (hc : Closed X) {A' : Action F E} {i : ℤ} (count : Counts P A ρ A' i)
    (he : Elliptic 1 B) (hg : ∀ s, TwistGraph A (S.read s) (T.read (B s)))
    {C : Action T.bundle S.bundle} (hg' : ∀ t, TwistGraph A' (T.read t) (S.read (C t)))
    {δ : PositiveDensity X} (μ : Sobolev.DensityMeasure δ)
    (h : S.bundle.Metric) (k : T.bundle.Metric)
    (adj : ∀ s t, Sobolev.l2Pair μ k univ (B s).val t.val =
      Sobolev.l2Pair μ h univ s.val (C t).val) :
    D01_01.HasIndex 1 B i := by
  rw [count.2.2,← (kernelEquiv hg).finrank_eq,← (kernelEquiv hg').finrank_eq]
  exact adjointIndex hc he μ h k C adj
end
theorem finiteKernel {N : Manifold} {D T : SmoothBundle N ℂ}
    {m : ℝ} {P : Action D T} (hn : Closed N) (hp : Elliptic m P) :
    FiniteDimensional ℂ (ker P) := by
  let _ := hn.1
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hn
  let δ := D01_02.Density.ofMetric g
  obtain ⟨μ⟩ := D01_02.Density.existsMeasure δ (Sobolev.Scale.openTarget hn)
    (fun ha hb => Sobolev.Scale.rho_change δ ha hb)
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hn D
  obtain ⟨V⟩ := Sobolev.Scale.partition_exists hn T
  obtain ⟨_,_,_,fd,_⟩ := (C01_04.elliptic hn hp μ
    (D01_01.partitionMetric U) (D01_01.partitionMetric V) U V).2.2
  exact fd

theorem finiteFiberKernel (d : BundleData) : FiniteDimensional ℂ (ker d.B) :=
  finiteKernel d.hF (m := 1) ⟨d.β,d.pb,d.eb⟩
section
variable (d : BundleData) {E : Type} [AddCommGroup E] [Module ℂ E]
/-- Scalar observations of the fiber kernel in preferred frames. -/
def sample (p : d.F × Fin d.V.rank) : Module.Dual ℂ (ker d.B) where
  toFun v := d.V.coord p.1 p.1 (v.val.val p.1) p.2
  map_add' v w := by
    change d.V.coord _ _ (v.val.val _ + w.val.val _) _ = _
    rw [map_add]; rfl
  map_smul' c v := by
    change d.V.coord _ _ (c • v.val.val _) _ = _
    rw [map_smul]; rfl

lemma dual_full [FiniteDimensional ℂ E] (S : Submodule ℂ (Module.Dual ℂ E))
    (hz : S.dualCoannihilator = ⊥) : S = ⊤ := by
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℂ) (V := E) (W := S)).symm.trans
    (by rw [hz, Submodule.dualAnnihilator_bot])

lemma spanning_probes [FiniteDimensional ℂ E] {ι : Type} (f : ι → Module.Dual ℂ E)
    (sep : ∀ v, (∀ j, f j v = 0) → v = 0) :
    Submodule.span ℂ (Set.range f) = ⊤ := by
  apply dual_full
  apply eq_bot_iff.mpr
  intro v hv
  exact sep v (fun j => (Submodule.mem_dualCoannihilator v).mp hv (f j)
    (Submodule.subset_span (Set.mem_range_self _)))

lemma samples_span [FiniteDimensional ℂ (ker d.B)] :
    Submodule.span ℂ (Set.range (sample d)) = ⊤ := by
  refine spanning_probes (E := ↥(ker d.B)) (sample d) ?_
  intro v ev
  apply Subtype.ext
  apply Subtype.ext
  funext y
  change v.val.val y = 0
  apply (d.V.coord y y).injective
  rw [map_zero]
  funext j
  exact ev (y,j)

theorem smoothKernel (ρ : Representation ℂ d.K.G (ker d.B))
    (act : KernelAction (B := d.B) d.L ρ) (v : ker d.B) (f : Module.Dual ℂ (ker d.B)) :
    ScalarOn d.K.G univ (fun g => f (ρ g v)) := by
  let _ := finiteFiberKernel d
  have hf : f ∈ Submodule.span ℂ (Set.range (sample d)) := by rw [samples_span]; trivial
  induction hf using Submodule.span_induction with
  | zero => exact contMDiffOn_const
  | add f g _ _ h k => exact h.add k
  | smul c f _ h =>
    exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ c)) h
  | mem f hf =>
    obtain ⟨⟨y,j⟩,rfl⟩ := hf
    let r := fun g : d.K.G => d.r.act g⁻¹ y
    have hr : Smooth d.K.G d.F r :=
      d.r.smooth.comp (d.K.inv.prodMk contMDiff_const)
    have inv (g : d.K.G) : d.r.act g (r g) = y := by
      unfold r
      rw [← d.r.mul,mul_inv_cancel,d.r.one]
    apply contMDiffOn_of_locally_contMDiffOn
    intro p _
    let a := r p
    refine ⟨r ⁻¹' d.V.patch a,(d.V.opened a).preimage hr.continuous,d.V.covers a,?_⟩
    let W := univ ∩ r ⁻¹' d.V.patch a
    let A := fun g u => d.V.coord y _ (d.L.map g (r g) ((d.V.coord a (r g)).symm u)) j
    have ha (u) : ScalarOn d.K.G W (fun g => A g u) :=
      (d.L.smooth a y u j).comp (contMDiff_id.prodMk hr).contMDiffOn
        (fun g hg => ⟨hg.2,by change d.r.act g (r g) ∈ d.V.patch y; rw [inv]; exact d.V.covers y⟩)
    have hs (i) : ScalarOn d.K.G W (fun g => d.V.coord a (r g) (v.val.val (r g)) i) :=
      (v.val.property a i).comp hr.contMDiffOn (fun _ h => ⟨trivial,h.2⟩)
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
      ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
        (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩
    refine ContMDiffOn.congr (f := fun g => ∑ i, d.V.coord a (r g) (v.val.val (r g)) i *
      A g (Pi.single i 1)) (contMDiffOn_finsetSum fun i _ => (hs i).mul (ha _)) ?_
    intro g _
    have eq : sample d (y,j) (ρ g v) = A g (d.V.coord a (r g) (v.val.val (r g))) := by
      unfold A
      rw [LinearEquiv.symm_apply_apply,← act g v (r g),inv]
      rfl
    rw [eq]
    conv_lhs => arg 2; rw [pi_eq_sum_univ' (d.V.coord a (r g) (v.val.val (r g)))]
    simp only [A,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
end

open LiftAveraging

/-- Restrict the unitarized Sobolev product to smooth null vectors. -/
theorem invariantProduct (d : BundleData) (ρ : Representation ℂ d.K.G (ker d.B))
    (act : KernelAction (B := d.B) d.L ρ) :
    ∃ b : ker d.B → ker d.B → ℂ,
    (∀ u v w, b (u+v) w = b u w + b v w) ∧
    (∀ (c : ℂ) u v, b (c • u) v = c * b u v) ∧
    (∀ u v, b v u = star (b u v)) ∧ (∀ u, u ≠ 0 → 0 < (b u u).re) ∧
    ∀ g u v, b (ρ g u) (ρ g v) = b u v := by
  let _ := d.hF.1
  obtain ⟨m⟩ := OrderSymbolClass.metric_exists d.hF
  let δ := D01_02.Density.ofMetric m
  obtain ⟨μ⟩ := D01_02.Density.existsMeasure δ (Sobolev.Scale.openTarget d.hF)
    (fun ha hb => Sobolev.Scale.rho_change δ ha hb)
  obtain ⟨I⟩ := Sobolev.Scale.partition_exists d.hF d.V
  obtain ⟨Y⟩ := Sobolev.Scale.model_exists (d := δ) d.hF I 0
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := δ) d.hF I (-0)
  obtain ⟨e⟩ := C01_04.dualData d.hF μ (D01_01.partitionMetric I) Y Z
  obtain ⟨W⟩ := unitarizable d.hF d.L μ Y
  let J := W.l.toLinearEquiv.toLinearMap.comp (e.j.comp (ker d.B).subtype)
  have inj : Function.Injective J := W.l.injective.comp (e.hj.1.comp Subtype.val_injective)
  have intertwine (g) (v : ker d.B) : J (ρ g v) = W.u g (J v) := by
    have h : (ρ g v).val = translate d.L g v.val := by
      apply Subtype.ext
      funext x
      obtain ⟨y,rfl⟩ := onto d.r g x
      exact (act g v y).trans (translates d.L g v.val y).symm
    change W.l (e.j (ρ g v).val) = _
    rw [h]
    apply W.l.eq_symm_apply.mp
    exact (e.hj.2.2 _ _).mp (W.extendsTranslation g v.val _ ((e.hj.2.2 _ _).mpr rfl))
  refine ⟨fun u v => inner ℂ (J v) (J u),?_,?_,?_,?_,?_⟩
  · intros; simp only [map_add,inner_add_right]
  · intros; simp only [map_smul,inner_smul_right]
  · intro u v; exact (inner_conj_symm (𝕜 := ℂ) _ _).symm
  · intro u hu
    exact (re_inner_self_pos (𝕜 := ℂ)).mpr (fun hz => hu (inj (hz.trans (map_zero J).symm)))
  · intro g u v
    simp only [intertwine,LinearIsometryEquiv.inner_map_map]

section
variable {m n : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]

def amplify (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (u : Fin m → U) (k : Fin n) :=
  ∑ j, L (Pi.single j 1) k • u j

lemma amplify_eval (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (u : Fin m → U)
    (f : Module.Dual ℂ U) : f ∘ amplify L u = L (f ∘ u) := by
  funext k
  conv_rhs => rw [pi_eq_sum_univ' (f ∘ u)]
  simp only [Function.comp_apply,amplify,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma amplify_inv (L : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Function.LeftInverse (amplify (U := U) L.symm.toLinearMap) (amplify L.toLinearMap) := by
  intro u
  funext j
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub,sub_eq_zero]
  have h := amplify_eval L.symm.toLinearMap (amplify L.toLinearMap u) f
  rw [amplify_eval L.toLinearMap u f] at h
  exact congrFun (h.trans (L.symm_apply_apply _)) j

lemma amplify_bijective (L : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Function.Bijective (amplify (U := U) L.toLinearMap) :=
  ⟨(amplify_inv L).injective,(amplify_inv L.symm).surjective⟩

variable {G : CompactGroup} {X : Manifold} {P : Principal G X}
    {E F : SmoothBundle X ℂ} {ρ : Representation ℂ G.G U}
    {S : TwistModel P E ρ} {T : TwistModel P F ρ}
    {A : Action E F} {α : Symbol E F}
    {B : Action S.bundle T.bundle} {β : Symbol S.bundle T.bundle}

/-- A chart formula for the principal symbol suffices to deduce ellipticity,
including for a zero dimensional representation. -/
theorem finish (hc : Closed X) (a : AdjointData A α)
    (ea : ∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ))
    {i : ℤ} (count : Counts P A ρ a.op i)
    (hg : ∀ s, TwistGraph A (S.read s) (T.read (B s)))
    {C : Action T.bundle S.bundle} (hg' : ∀ t, TwistGraph a.op (T.read t) (S.read (C t)))
    (h : S.bundle.Metric) (k : T.bundle.Metric)
    (adj : ∀ s t, Sobolev.l2Pair a.μ k univ (B s).val t.val =
      Sobolev.l2Pair a.μ h univ s.val (C t).val)
    (pr : PrincipalSymbol 1 B β)
    (sym : ∀ q (ξ : Cotangent X (P.π q)), ξ ≠ 0 → ∀ v k,
      T.rows (P.π q) q (β _ ξ v) k =
        ∑ j, F.coord (P.π q) (P.π q) (α _ ξ
          ((E.coord (P.π q) (P.π q)).symm (Pi.single j 1))) k • S.rows (P.π q) q v j) :
    TwistIndex P A α ρ i := by
  have he : Elliptic 1 B := by
    refine ⟨β,pr,?_⟩
    intro x
    obtain ⟨l,hl⟩ := LiftBundleGeometry.Results.covers P x
    obtain ⟨q,rfl⟩ : ∃ q, P.π q = x := ⟨_,P.proj l x (P.supp l hl)⟩
    intro ξ hξ
    let y := P.π q
    let L := ((E.coord y y).symm.trans (LinearEquiv.ofBijective (α y ξ)
      (ea _ _ hξ))).trans (F.coord y y)
    have eq : ⇑(T.rows y q) ∘ ⇑(β y ξ) = amplify L.toLinearMap ∘ ⇑(S.rows y q) :=
      funext fun v => funext (sym q ξ hξ v)
    have hb := (amplify_bijective (U := U) L).comp (S.rows y q).bijective
    rw [← eq] at hb
    exact ⟨hb.injective.of_comp,fun w => by
      obtain ⟨v,hv⟩ := hb.surjective (T.rows y q w)
      exact ⟨v,(T.rows y q).injective hv⟩⟩
  exact ⟨S,T,B,β,hg,pr,he,countedIndex hc count he hg hg' a.μ h k adj,sym⟩
end

section Model
variable {G : CompactGroup} {X : Manifold} (P : Principal G X)
  (E : SmoothBundle X ℂ) {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ G.G U)

def chart (x : X) := (LiftBundleGeometry.Results.covers P x).choose
lemma chart_mem (x : X) : x ∈ P.U (chart P x) :=
  P.supp _ (LiftBundleGeometry.Results.covers P x).choose_spec

lemma gauge_mul {i : Fin P.n} (q : P.Q) (h : P.π q ∈ P.U i) (g : G.G) :
    P.gauge i (P.right q g) = P.gauge i q * g := by
  have e := P.unique i _ h (P.gauge i q * g)
  rwa [P.mul,P.trivial i q h] at e

lemma gauge_one (i : Fin P.n) (x : X) (h : x ∈ P.U i) :
    P.gauge i (P.sec i x) = 1 := by
  simpa only [P.one] using P.unique i x h 1

def frame (a b x : X) : (Fin E.rank → ℂ) ≃ₗ[ℂ] (Fin E.rank → ℂ) :=
  (E.coord b x).symm.trans (E.coord a x)

def change (a b x : X) : (Fin E.rank → U) ≃ₗ[ℂ] (Fin E.rank → U) where
  toFun := amplify (frame E a b x).toLinearMap
  invFun := amplify (frame E a b x).symm.toLinearMap
  left_inv := amplify_inv _
  right_inv := amplify_inv (frame E a b x).symm
  map_add' u v := by funext k; simp [amplify,smul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    funext k
    simp only [amplify,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma change_eval (a b x : X) (u : Fin E.rank → U) (f : Module.Dual ℂ U) :
    f ∘ change E a b x u = frame E a b x (f ∘ u) :=
  amplify_eval (frame E a b x).toLinearMap u f

lemma change_mul (a b c x : X) (u : Fin E.rank → U) :
    change E a b x (change E b c x u) = change E a c x u := by
  funext j
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub,sub_eq_zero]
  suffices f ∘ change E a b x (change E b c x u) = f ∘ change E a c x u from congrFun this j
  simp only [change_eval,frame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

lemma change_id (x a : X) (u : Fin E.rank → U) : change E a a x u = u := by
  apply (change E a a x).injective
  exact change_mul E a a a x u

def rotate (g : G.G) : (Fin E.rank → U) ≃ₗ[ℂ] (Fin E.rank → U) where
  toFun u k := ρ g (u k)
  invFun u k := ρ g⁻¹ (u k)
  left_inv u := by funext k; simp [← Module.End.mul_apply,← _root_.map_mul]
  right_inv u := by funext k; simp [← Module.End.mul_apply,← _root_.map_mul]
  map_add' u v := by funext k; simp
  map_smul' c u := by funext k; simp

lemma rotate_change (g : G.G) (a b x : X) (u : Fin E.rank → U) :
    rotate E ρ g (change E a b x u) = change E a b x (rotate E ρ g u) := by
  funext k
  change ρ g (∑ j, frame E a b x (Pi.single j 1) k • u j) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

def rows (a x : X) (q : P.Q) : (Fin E.rank → U) ≃ₗ[ℂ] (Fin E.rank → U) :=
  (rotate E ρ (P.gauge (chart P x) q)⁻¹).trans (change E a x x)

lemma rows_right (a x : X) (q : P.Q) (hq : P.π q = x) (g : G.G) (u : Fin E.rank → U) :
    rotate E ρ g (rows P E ρ a x (P.right q g) u) = rows P E ρ a x q u := by
  subst x
  simp only [rows,LinearEquiv.trans_apply,rotate_change,gauge_mul P q (chart_mem P _)]
  congr 1
  funext k
  change ρ g (ρ _ (u k)) = ρ _ (u k)
  rw [← Module.End.mul_apply,← _root_.map_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

lemma rows_transition (a b x : X) (i j : Fin P.n) (hi : x ∈ P.U i) (hj : x ∈ P.U j)
    (u : Fin E.rank → U) :
    rows P E ρ a x (P.sec i x) u =
      change E a b x (rotate E ρ (P.gauge i (P.sec j x)) (rows P E ρ b x (P.sec j x) u)) := by
  have h := rows_right P E ρ b x _ (P.proj i x hi) (P.gauge i (P.sec j x)) u
  have e := P.trivial i (P.sec j x) (by rwa [P.proj j x hj])
  rw [P.proj j x hj] at e
  rw [e] at h
  rw [h]
  exact (change_mul E a b x x _).symm

def SmoothRep := ∀ (v : U) (f : Module.Dual ℂ U),
  ScalarOn G.G univ (fun g => f (ρ g v))

lemma row_test {W : Set X} (v : X → Fin E.rank → U)
    (hv : ∀ k (f : Module.Dual ℂ U), ScalarOn X W (fun x => f (v x k)))
    (F : Module.Dual ℂ (Fin E.rank → U)) : ScalarOn X W (fun x => F (v x)) := by
  have e : (fun x => F (v x)) = fun x => ∑ k, F (Pi.single k (v x k)) := by
    funext x
    rw [← map_sum]
    congr 1
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact contMDiffOn_finsetSum fun k _ => hv k (F.comp (LinearMap.single ℂ (fun _ => U) k))

lemma transition_smooth (hr : SmoothRep ρ) (a b : X) (i j : Fin P.n)
    {W : Set X} (ha : W ⊆ P.U i ∩ E.patch a) (hb : W ⊆ P.U j ∩ E.patch b)
    (v : Fin E.rank → U) (F : Module.Dual ℂ (Fin E.rank → U)) :
    ScalarOn X W (fun x => F (rows P E ρ a x (P.sec i x)
      ((rows P E ρ b x (P.sec j x)).symm v))) := by
  have hg : ContMDiffOn X.model G.G.model ∞ (P.gauge i ∘ P.sec j) W :=
    (P.gaugeSmooth i).comp ((P.secSmooth j).mono fun _ hx => (hb hx).1)
      (fun x hx => by
        change P.π (P.sec j x) ∈ P.U i
        rw [P.proj j x (hb hx).1]
        exact (ha hx).1)
  apply row_test
  intro k f
  refine ContMDiffOn.congr (f := fun x => ∑ l,
      E.coord a x ((E.coord b x).symm (Pi.single l 1)) k * f (ρ (P.gauge i (P.sec j x)) (v l))) ?_ ?_
  · exact contMDiffOn_finsetSum fun l _ =>
      ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
        ((E.transition a b (Pi.single l 1) k).mono fun _ hx => ⟨(ha hx).2,(hb hx).2⟩)).clm_apply
          ((hr (v l) f).comp hg (fun _ _ => trivial))
  · intro x hx
    rw [rows_transition P E ρ a b x i j (ha hx).1 (hb hx).1,LinearEquiv.apply_symm_apply]
    change f (∑ l, frame E a b x (Pi.single l 1) k • ρ (P.gauge i (P.sec j x)) (v l)) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl

variable {n : ℕ} (c : (Fin E.rank → U) ≃ₗ[ℂ] (Fin n → ℂ))

def bundle (hr : SmoothRep ρ) : SmoothBundle X ℂ where
  rank := n
  fiber _ := Fin E.rank → U
  patch a := P.U (chart P a) ∩ E.patch a
  opened a := (P.opened _).inter (E.opened a)
  covers a := ⟨chart_mem P a,E.covers a⟩
  coord a x := (rows P E ρ a x (P.sec (chart P a) x)).trans c
  transition a b v k := transition_smooth P E ρ hr a b _ _ inter_subset_left inter_subset_right
    (c.symm v) ((LinearMap.proj k).comp c.toLinearMap)

variable (hr : SmoothRep ρ)

lemma readSmooth (s : (bundle P E ρ c hr).sections) (i : Fin P.n) (a : X)
    (k : Fin E.rank) (f : Module.Dual ℂ U) :
    ScalarOn X (P.U i ∩ E.patch a) (fun x =>
      f (rows P E ρ a x (P.sec i x) (s.val x) k)) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro b _
  let B := bundle P E ρ c hr
  refine ⟨B.patch b,B.opened b,B.covers b,?_⟩
  let W := (P.U i ∩ E.patch a) ∩ B.patch b
  let p := fun x => (f.comp (LinearMap.proj k)).comp
    ((rows P E ρ a x (P.sec i x)).toLinearMap.comp (B.coord b x).symm.toLinearMap)
  have H (v) : ScalarOn X W (fun x => p x v) :=
    transition_smooth P E ρ hr a b i (chart P b) inter_subset_left inter_subset_right
      (c.symm v) (f.comp (LinearMap.proj k))
  have ht := Forget.Proof.smoothEval (fun x => B.coord b x (s.val x))
    (fun l => (s.property b l).mono fun _ hx => ⟨trivial,hx.2⟩) p H
  refine ht.congr fun x _ => ?_
  exact congrArg (fun v => f (rows P E ρ a x (P.sec i x) v k))
    ((B.coord b x).symm_apply_apply (s.val x)).symm

def read : (bundle P E ρ c hr).sections →ₗ[ℂ] twisted P E ρ where
  toFun s := ⟨fun a q => rows P E ρ a (P.π q) q (s.val _),by
    refine ⟨?_,?_,?_⟩
    · intro a q k
      exact congrFun (change_mul E a (P.π q) (P.π q) (P.π q)
        (rotate E ρ (P.gauge (chart P (P.π q)) q)⁻¹ (s.val (P.π q)))).symm k
    · intro a q k g
      let v : X → Fin E.rank → U := s.val
      change ρ g (rows P E ρ a (P.π (P.right q g)) (P.right q g) (v (P.π (P.right q g))) k) = _
      rw [P.invariant]
      exact congrFun (rows_right P E ρ a _ q rfl g (s.val (P.π q))) k
    · intro i a k f
      refine (readSmooth P E ρ c hr s i a k f).congr fun x hx => ?_
      let v : X → Fin E.rank → U := s.val
      change f (rows P E ρ a (P.π (P.sec i x)) (P.sec i x) (v (P.π (P.sec i x))) k) = _
      rw [P.proj i x hx.1]⟩
  map_add' s t := by
    apply Subtype.ext
    funext a q
    exact map_add (rows P E ρ a (P.π q) q) (s.val _) (t.val _)
  map_smul' z s := by
    apply Subtype.ext
    funext a q
    exact map_smul (rows P E ρ a (P.π q) q) z (s.val _)

def preferred (r : twisted P E ρ) (x : X) := r.val x (P.sec (chart P x) x)

lemma preferred_rows (r : twisted P E ρ) (a : X) (q : P.Q) :
    rows P E ρ a (P.π q) q (preferred P E ρ r (P.π q)) = r.val a q := by
  let x := P.π q
  let g := P.gauge (chart P x) q
  have h : rotate E ρ g (r.val x q) = preferred P E ρ r x := by
    funext k
    have e := r.property.2.1 x (P.sec (chart P x) x) k g
    have eq : P.right (P.sec (chart P x) x) g = q := P.trivial _ _ (chart_mem P x)
    rw [eq] at e
    exact e
  have e : rotate E ρ g⁻¹ (preferred P E ρ r x) = r.val x q :=
    (rotate E ρ g).symm_apply_eq.mpr h.symm
  change change E a x x (rotate E ρ g⁻¹ (preferred P E ρ r x)) = _
  rw [e]
  exact (funext (r.property.1 a q)).symm

def model : TwistModel P E ρ where
  bundle := bundle P E ρ c hr
  rows a q := rows P E ρ a (P.π q) q
  read := LinearEquiv.ofBijective (read P E ρ c hr) (by
    constructor
    · intro s t h
      apply Subtype.ext
      funext x
      obtain ⟨q,rfl⟩ : ∃ q, P.π q = x := ⟨_,P.proj _ x (chart_mem P x)⟩
      exact (rows P E ρ (P.π q) _ q).injective
        (congrArg (fun r : twisted P E ρ => r.val (P.π q) q) h)
    · intro r
      have hs : (bundle P E ρ c hr).SectionOn univ (preferred P E ρ r) := by
        intro a k
        let i := chart P a
        have sm := row_test E (fun x => r.val a (P.sec i x))
          (fun j f => r.property.2.2 i a j f) ((LinearMap.proj k).comp c.toLinearMap)
        refine (sm.mono (fun _ h => h.2)).congr fun x hx => ?_
        change c (rows P E ρ a x (P.sec i x) (preferred P E ρ r x)) k =
          c (r.val a (P.sec i x)) k
        have hh := preferred_rows P E ρ r a (P.sec i x)
        rw [P.proj i x hx.2.1] at hh
        rw [hh]
      exact ⟨⟨_,hs⟩,Subtype.ext (funext fun a => funext fun q => preferred_rows P E ρ r a q)⟩)
  eval _ _ _ := rfl

def associated [FiniteDimensional ℂ U] (hρ : SmoothRep ρ) : TwistModel P E ρ :=
  model P E ρ (Module.finBasis ℂ (Fin E.rank → U)).equivFun hρ
end Model

open LiftLocalization.Results.Spatial
set_option backward.isDefEq.respectTransparency false
section Maps
variable {G : CompactGroup} {X : Manifold} (P : Principal G X)
    (E : SmoothBundle X ℂ) {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G.G U) {n : ℕ}
    (c : (Fin E.rank → U) ≃ₗ[ℂ] (Fin n → ℂ)) (hr : SmoothRep ρ)

lemma cutoff (i : Fin P.n) {W : Set X} {f : X → ℂ}
    (hf : ScalarOn X (P.U i ∩ W) f) : ScalarOn X W (fun x => (P.φ i x : ℂ) * f x) := by
  intro x hx
  by_cases h : x ∈ P.U i
  · have hm := Complex.ofRealCLM.contMDiff.comp_contMDiffOn
      ((P.scalar i).mono (Set.subset_univ (P.U i ∩ W)))
    have ht := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hm).clm_apply hf
    exact (ht x ⟨h,hx⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds ((P.opened i).mem_nhds h)) self_mem_nhdsWithin)
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hx : x ∉ tsupport (P.φ i) := fun h₀ => h (P.supp i h₀)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show P.φ i y = 0 from hy]

def contract (f : Module.Dual ℂ U) (x : X) : (Fin E.rank → U) →ₗ[ℂ] E.fiber x :=
  (E.coord x x).symm.toLinearMap.comp (LinearMap.pi fun j => f.comp (LinearMap.proj j))

def insert (u : U) (x : X) : E.fiber x →ₗ[ℂ] (Fin E.rank → U) :=
  LinearMap.pi fun j => ((LinearMap.proj j).comp (E.coord x x).toLinearMap).smulRight u

def input (i : Fin P.n) (f : Module.Dual ℂ U) : Map (bundle P E ρ c hr) E where
  val x := (P.φ i x : ℂ) • (contract E f x).comp (rows P E ρ x x (P.sec i x)).toLinearMap
  smooth a b v k := by
    let B := bundle P E ρ c hr
    let w : X → Fin E.rank → U := fun x => (B.coord b x).symm v
    have ht := transition_smooth P E ρ hr a b i (chart P b)
      (W := P.U i ∩ (E.patch a ∩ B.patch b)) (fun _ h => ⟨h.1,h.2.1⟩)
      (fun _ h => h.2.2) (c.symm v) (f.comp (LinearMap.proj k))
    refine (cutoff P i ht).congr fun x _ => ?_
    change E.coord a x ((P.φ i x : ℂ) • contract E f x (rows P E ρ x x (P.sec i x) (w x))) k = _
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    congr 1
    have H := change_eval E a x x (rows P E ρ x x (P.sec i x) (w x)) f
    unfold rows at H
    simp only [LinearEquiv.trans_apply,change_mul] at H
    exact (congrFun H k).symm

lemma insert_change (a x : X) (v : E.fiber x) (u : U) :
    change E a x x (insert E u x v) = fun k => E.coord a x v k • u := by
  funext k
  change (∑ j, frame E a x x (Pi.single j 1) k • (E.coord x x v j • u)) = _
  have h : E.coord a x v k = ∑ j, frame E a x x (Pi.single j 1) k * E.coord x x v j := by
    conv_lhs => rw [← (E.coord x x).symm_apply_apply v,pi_eq_sum_univ' (E.coord x x v)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h,Finset.sum_smul]
  simp only [mul_smul]

def output (i : Fin P.n) (u : U) : Map E (bundle P E ρ c hr) where
  val x := (P.φ i x : ℂ) • (rows P E ρ x x (P.sec i x)).symm.toLinearMap.comp (insert E u x)
  smooth a b v k := by
    let B := bundle P E ρ c hr
    let W := P.U i ∩ (B.patch a ∩ E.patch b)
    have ht := transition_smooth P E ρ hr a b (chart P a) i (W := W)
      (fun _ h => h.2.1) (fun _ h => ⟨h.1,h.2.2⟩) (fun j => v j • u)
      ((LinearMap.proj k).comp c.toLinearMap)
    refine (cutoff P i ht).congr fun x _ => ?_
    change c (rows P E ρ a x (P.sec (chart P a) x) ((P.φ i x : ℂ) • (rows P E ρ x x (P.sec i x)).symm (insert E u x ((E.coord b x).symm v)))) k = _
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    have e : (rows P E ρ x x (P.sec i x)).symm (insert E u x ((E.coord b x).symm v)) =
        (rows P E ρ b x (P.sec i x)).symm (fun j => v j • u) := by
      apply (rows P E ρ b x (P.sec i x)).injective
      rw [LinearEquiv.apply_symm_apply]
      have eq (w : Fin E.rank → U) : rows P E ρ b x (P.sec i x) w =
          change E b x x (rows P E ρ x x (P.sec i x) w) := (change_mul E b x x x _).symm
      rw [eq,LinearEquiv.apply_symm_apply,insert_change,LinearEquiv.apply_symm_apply]
    exact congrArg (fun z => (P.φ i x : ℂ) * B.coord a x z k) e
end Maps

section Sums
variable {X : Manifold} {D T E F : SmoothBundle X ℂ}

lemma principalSum (hc : Closed X) {A : Action E F} {α : Symbol E F}
    (pa : PrincipalSymbol 1 A α) {ι : Type} [Fintype ι] (L : ι → Map D E) (R : ι → Map F T) :
    PrincipalSymbol 1 (∑ i, (R i).act.comp (A.comp (L i).act))
      (∑ i, (fun x ξ => ((R i).val x).comp ((α x ξ).comp ((L i).val x)) : Symbol D T)) := by
  classical
  have hz : PrincipalSymbol 1 (0 : Action D T) (0 : Symbol D T) := by
    let l : Map D E := ⟨fun _ => 0,by
      intro a b u i
      simp only [LinearMap.zero_apply,map_zero,Pi.zero_apply]
      exact contMDiffOn_const⟩
    let r : Map F T := ⟨fun _ => 0,by
      intro a b u i
      simp only [LinearMap.zero_apply,map_zero,Pi.zero_apply]
      exact contMDiffOn_const⟩
    have H := CalkinSymbol.principalSub hc (sandwich hc l r pa) (sandwich hc l r pa)
    have e (p : Action D T) : p - p = 0 := by
      apply LinearMap.ext
      intro s
      exact sub_self (p s)
    rw [e,sub_self] at H
    exact H
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have H :=
      CalkinSymbol.principalSub hc (sandwich hc (L i) (R i) pa) (CalkinSymbol.principalSub hc hz ih)
    have e (p q : Action D T) : p - (0 - q) = p + q := by
      apply LinearMap.ext
      intro t
      change p t - (0 - q t) = p t + q t
      rw [zero_sub,sub_neg_eq_add]
    rw [e,zero_sub,sub_neg_eq_add] at H
    exact H
end Sums

section Operator
variable {G : CompactGroup} {X : Manifold} (P : Principal G X)
    (E : SmoothBundle X ℂ) {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G.G U) {n : ℕ}
    (c : (Fin E.rank → U) ≃ₗ[ℂ] (Fin n → ℂ)) (hr : SmoothRep ρ)

lemma rows_gauge (q : P.Q) (i : Fin P.n) (hi : P.π q ∈ P.U i) (v : Fin E.rank → U) (a : X) :
    rows P E ρ a (P.π q) q v =
    rotate E ρ (P.gauge i q)⁻¹ (rows P E ρ a (P.π q) (P.sec i (P.π q)) v) := by
  have e := rows_right P E ρ a _ _ (P.proj i _ hi) (P.gauge i q) v
  rw [P.trivial i q hi] at e
  exact (rotate E ρ _).eq_symm_apply.mpr e

lemma output_rows (i : Fin P.n) (u : U) (q : P.Q) (hi : P.π q ∈ P.U i)
    (v : E.fiber (P.π q)) (a : X) (k : Fin E.rank) :
    rows P E ρ a (P.π q) q ((output P E ρ c hr i u).val (P.π q) v) k =
      (P.φ i (P.π q) : ℂ) • E.coord a (P.π q) v k • ρ (P.gauge i q)⁻¹ u := by
  rw [rows_gauge P E ρ q i hi]
  let x := P.π q
  let t := rows P E ρ x x (P.sec i x)
  have eq (w : Fin E.rank → U) : rows P E ρ a x (P.sec i x) w =
      change E a x x (t w) := (change_mul E a x x x _).symm
  change rotate E ρ _ (rows P E ρ a x (P.sec i x)
    ((P.φ i x : ℂ) • t.symm (insert E u x v))) k = _
  rw [eq,map_smul,LinearEquiv.apply_symm_apply,map_smul,insert_change]
  exact (map_smul (ρ (P.gauge i q)⁻¹) _ _).trans
    (congrArg ((P.φ i x : ℂ) • ·) (map_smul _ _ _))

open Classical in
lemma input_eval (i : Fin P.n) (f : Module.Dual ℂ U) (s : (bundle P E ρ c hr).sections) (x : X) :
    ((input P E ρ c hr i f).act s).val x = if x ∈ P.U i then
      (P.φ i x : ℂ) • (E.coord x x).symm
        (fun k => f (((model P E ρ c hr).read s).val x (P.sec i x) k)) else 0 := by
  split
  · rename_i hx
    let w : X → Fin E.rank → U := s.val
    change _ = (P.φ i x : ℂ) • (E.coord x x).symm (fun k =>
      f (rows P E ρ x (P.π (P.sec i x)) (P.sec i x) (w (P.π (P.sec i x))) k))
    rw [P.proj i x hx]
    rfl
  · rename_i hx
    have h : P.φ i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (P.supp _ h))
    change (P.φ i x : ℂ) • contract E f x (rows P E ρ x x (P.sec i x) (s.val x)) = 0
    rw [h,Complex.ofReal_zero,zero_smul]

variable {E} {F : SmoothBundle X ℂ} {m : ℕ}
    (e : (Fin F.rank → U) ≃ₗ[ℂ] (Fin m → ℂ)) {r : ℕ} (b : Basis (Fin r) ℂ U)

def operator (A : Action E F) : Action (bundle P E ρ c hr) (bundle P F ρ e hr) :=
  ∑ z : Fin P.n × Fin r, (output P F ρ e hr z.1 (b z.2)).act.comp
    (A.comp (input P E ρ c hr z.1 (b.coord z.2)).act)

def symbol (α : Symbol E F) : Symbol (bundle P E ρ c hr) (bundle P F ρ e hr) :=
  ∑ z : Fin P.n × Fin r, (fun x ξ => ((output P F ρ e hr z.1 (b z.2)).val x).comp
    ((α x ξ).comp ((input P E ρ c hr z.1 (b.coord z.2)).val x)) : Psi.Symbol (bundle P E ρ c hr) (bundle P F ρ e hr))

theorem principal (hc : Closed X) {A : Action E F} {α : Symbol E F}
    (pa : PrincipalSymbol 1 A α) :
    PrincipalSymbol 1 (operator P ρ c hr e b A) (symbol P ρ c hr e b α) :=
  principalSum hc pa (fun z : Fin P.n × Fin r => input P E ρ c hr z.1 (b.coord z.2))
    (fun z => output P F ρ e hr z.1 (b z.2))

lemma input_sum (s : (bundle P E ρ c hr).sections) (i : Fin P.n) (f : Module.Dual ℂ U) :
    (input P E ρ c hr i f).act s =
      ∑ j, f (b j) • (input P E ρ c hr i (b.coord j)).act s := by
  apply Subtype.ext
  funext x
  let v := rows P E ρ x x (P.sec i x) (s.val x)
  change (P.φ i x : ℂ) • (E.coord x x).symm (fun k => f (v k)) = _
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply]
  change _ = ∑ j, f (b j) • ((P.φ i x : ℂ) • (E.coord x x).symm (fun k => b.coord j (v k)))
  simp_rw [smul_comm (f (b _)) (P.φ i x : ℂ)]
  rw [← Finset.smul_sum]
  apply congrArg ((P.φ i x : ℂ) • ·)
  simp_rw [← map_smul]
  rw [← map_sum]
  apply congrArg (E.coord x x).symm
  funext k
  rw [Finset.sum_apply]
  have h := congrArg f (b.sum_repr (v k))
  rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact mul_comm _ _)

theorem graph (A : Action E F) (s : (bundle P E ρ c hr).sections) :
    TwistGraph A ((model P E ρ c hr).read s)
      ((model P F ρ e hr).read (operator P ρ c hr e b A s)) := by
  refine ⟨fun i f => (input P E ρ c hr i f).act s,(fun i f => input_eval P E ρ c hr i f s),?_⟩
  intro a q k f
  let x := P.π q
  let L := f.comp ((LinearMap.proj k).comp (rows P F ρ a x q).toLinearMap)
  let ev : (bundle P F ρ e hr).sections →ₗ[ℂ] ℂ :=
    L.comp ((LinearMap.proj x).comp (bundle P F ρ e hr).sections.subtype)
  change ev (operator P ρ c hr e b A s) = _
  rw [operator,LinearMap.sum_apply,map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi
    dsimp only
    rw [input_sum P ρ c hr b s i,map_sum,Submodule.coe_sum,Finset.sum_apply,map_sum,
      Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let t := A ((input P E ρ c hr i (b.coord j)).act s)
    change f (rows P F ρ a x q ((output P F ρ e hr i (b j)).val x (t.val x)) k) = _
    rw [output_rows P F ρ e hr i (b j) q hi]
    simp only [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,LinearMap.comp_apply]
    unfold t x
    ring
  · rename_i hi
    apply Finset.sum_eq_zero
    intro j _
    have hz : P.φ i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hi (P.supp i h))
    let t := A ((input P E ρ c hr i (b.coord j)).act s)
    change L ((P.φ i x : ℂ) • (rows P F ρ x x (P.sec i x)).symm (insert F (b j) x (t.val x))) = 0
    rw [hz,Complex.ofReal_zero,zero_smul,map_zero]

lemma expand (x : X) (L : E.fiber x →ₗ[ℂ] F.fiber x) (v : Fin E.rank → U) (k : Fin F.rank) :
    ∑ j, F.coord x x (L (contract E (b.coord j) x v)) k • b j =
      ∑ l, F.coord x x (L ((E.coord x x).symm (Pi.single l 1))) k • v l := by
  have h (j) : F.coord x x (L (contract E (b.coord j) x v)) k =
      ∑ l, F.coord x x (L ((E.coord x x).symm (Pi.single l 1))) k * b.coord j (v l) := by
    change F.coord x x (L ((E.coord x x).symm (fun l => b.coord j (v l)))) k = _
    conv_lhs => rw [pi_eq_sum_univ' (fun l => b.coord j (v l))]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [h,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finset.smul_sum]; exact congrArg (_ • ·) (b.sum_repr _)

theorem symbol_formula (α : Symbol E F) (q : P.Q) (ξ : Cotangent X (P.π q))
    (v : (bundle P E ρ c hr).fiber (P.π q)) (k : Fin F.rank) :
    rows P F ρ (P.π q) (P.π q) q (symbol P ρ c hr e b α _ ξ v) k =
      ∑ l, F.coord (P.π q) (P.π q) (α _ ξ
          ((E.coord (P.π q) (P.π q)).symm (Pi.single l 1))) k • rows P E ρ (P.π q) (P.π q) q v l := by
  let x := P.π q
  let M := fun l => F.coord x x (α x ξ ((E.coord x x).symm (Pi.single l 1))) k
  let z := ∑ l, M l • rows P E ρ x x q v l
  have part : ∑ i, (P.φ i x : ℂ)^2 = 1 := by exact_mod_cast P.squares x
  change _ = z
  conv_rhs => rw [← one_smul ℂ z,← part,Finset.sum_smul]
  rw [symbol,Finset.sum_apply,Finset.sum_apply,LinearMap.sum_apply,map_sum,Finset.sum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x ∈ P.U i
  · let w := rows P E ρ x x (P.sec i x) v
    let g := (P.gauge i q)⁻¹
    have hz : z = ρ g (∑ l, M l • w l) := by
      unfold z
      rw [rows_gauge P E ρ q i hi,map_sum]
      simp only [map_smul]
      rfl
    rw [hz,← expand b x (α x ξ) w k,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change rows P F ρ x x q ((output P F ρ e hr i (b j)).val x
      (α x ξ ((P.φ i x : ℂ) • contract E (b.coord j) x w))) k = _
    rw [output_rows P F ρ e hr i (b j) q hi]
    simp only [map_smul,Pi.smul_apply,pow_two,mul_smul,smul_eq_mul]
    rfl
  · have hz : P.φ i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hi (P.supp i h))
    rw [hz,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_smul]
    apply Finset.sum_eq_zero
    intro j _
    let t := α x ξ ((input P E ρ c hr i (b.coord j)).val x v)
    change rows P F ρ x x q ((P.φ i x : ℂ) • (rows P F ρ x x (P.sec i x)).symm
      (insert F (b j) x t)) k = 0
    rw [hz,Complex.ofReal_zero,zero_smul,map_zero]
    rfl
end Operator

section Pairing
variable {G : CompactGroup} {X : Manifold} {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ G.G U) {r : ℕ} (b : Basis (Fin r) ℂ U)

def Unitary : Prop := ∀ g u v, ∑ j, b.coord j (ρ g u) * star (b.coord j (ρ g v)) =
    ∑ j, b.coord j u * star (b.coord j v)

lemma invariantBasis [FiniteDimensional ℂ U] (B : U → U → ℂ)
    (add : ∀ u v w, B (u+v) w = B u w + B v w)
    (lin : ∀ (c : ℂ) u v, B (c • u) v = c * B u v)
    (herm : ∀ u v, B v u = star (B u v)) (pos : ∀ u, u ≠ 0 → 0 < (B u u).re)
    (inv : ∀ g u v, B (ρ g u) (ρ g v) = B u v) :
    ∃ b : Basis (Fin (finrank ℂ U)) ℂ U, Unitary ρ b := by
  let core : InnerProductSpace.Core ℂ U := {
    inner x y := B y x
    conj_inner_symm x y := (herm x y).symm
    re_inner_nonneg x := by
      by_cases hx : x = 0
      · subst x
        have h := lin 0 0 0
        rw [zero_smul,zero_mul] at h
        simp [h]
      exact (pos x hx).le
    add_left x y z := by rw [herm _ z,add,star_add,← herm,← herm]
    smul_left x y c := by rw [herm _ y,lin,star_mul,← herm,mul_comm]; rfl
    definite x h := by
      by_contra hx
      have ht := pos x hx
      rw [h] at ht
      exact lt_irrefl _ ht }
  let := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore core.toCore
  let o := stdOrthonormalBasis ℂ U
  have eq (u v : U) : ∑ j, o.toBasis.coord j u * star (o.toBasis.coord j v) = B u v := by
    refine Eq.trans ?_ (o.sum_inner_mul_inner v u)
    apply Finset.sum_congr rfl
    intro j _
    change o.toBasis.repr u j * star (o.toBasis.repr v j) = _
    rw [o.coe_toBasis_repr_apply,o.coe_toBasis_repr_apply,o.repr_apply_apply,o.repr_apply_apply,
      mul_comm]
    exact congrArg (· * _) (inner_conj_symm (𝕜 := ℂ) _ _)
  refine ⟨o.toBasis,fun g u v => ?_⟩
  rw [eq,eq,inv]

variable (E : SmoothBundle X ℂ) (h : E.Metric)

def form (x : X) (w : E.fiber x) : E.fiber x →ₗ[ℂ] ℂ where
  toFun v := h.h x v w
  map_add' v z := h.add x v z w
  map_smul' c v := h.linear x c v w

lemma metric_expand (x : X) (v w : Fin E.rank → ℂ) :
    h.h x ((E.coord x x).symm v) ((E.coord x x).symm w) =
    ∑ k, ∑ l, (v k * star (w l)) *
      h.h x ((E.coord x x).symm (Pi.single k 1)) ((E.coord x x).symm (Pi.single l 1)) := by
  have eq (z : E.fiber x) (u : Fin E.rank → ℂ) :
      h.h x ((E.coord x x).symm u) z =
        ∑ j, u j * h.h x ((E.coord x x).symm (Pi.single j 1)) z := by
    change form E h x z ((E.coord x x).symm u) = _
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.hermitian,eq,star_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [star_mul,← h.hermitian]
  ring

def pair (x : X) (v w : Fin E.rank → U) :=
  ∑ j, h.h x (contract E (b.coord j) x v) (contract E (b.coord j) x w)

lemma pair_expand (x : X) (v w : Fin E.rank → U) :
    pair b E h x v w = ∑ k, ∑ l, (∑ j, b.coord j (v k) * star (b.coord j (w l))) *
      h.h x ((E.coord x x).symm (Pi.single k 1)) ((E.coord x x).symm (Pi.single l 1)) := by
  change (∑ j, h.h x ((E.coord x x).symm (fun k => b.coord j (v k)))
      ((E.coord x x).symm (fun k => b.coord j (w k)))) = _
  conv_lhs => arg 2; ext j; rw [metric_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

lemma pair_rotate (hb : Unitary ρ b) (x : X) (g : G.G) (v w : Fin E.rank → U) :
    pair b E h x (rotate E ρ g v) (rotate E ρ g w) = pair b E h x v w := by
  rw [pair_expand,pair_expand]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    congrArg (· * _) (hb g (v k) (w l))

lemma pair_positive (x : X) (v : Fin E.rank → U) (hv : v ≠ 0) :
    0 < (pair b E h x v v).re := by
  have ex : ∃ j, contract E (b.coord j) x v ≠ 0 := by
    by_contra! he
    apply hv
    funext k
    apply b.ext_elem
    intro j
    rw [Pi.zero_apply,map_zero,Finsupp.zero_apply]
    have e := congrArg (E.coord x x) (he j)
    change E.coord x x ((E.coord x x).symm (fun l => b.coord j (v l))) = _ at e
    rw [LinearEquiv.apply_symm_apply,map_zero] at e
    exact congrFun e k
  unfold pair
  rw [Complex.re_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ?_
  · by_cases he : contract E (b.coord j) x v = 0
    · rw [he,show h.h x 0 0 = 0 from map_zero (form E h x 0)]
      exact le_rfl
    exact (h.positive _ _ he).le
  · obtain ⟨j,hj⟩ := ex
    exact ⟨j,Finset.mem_univ _,h.positive _ _ hj⟩

variable (P : Principal G X) {n : ℕ}
    (c : (Fin E.rank → U) ≃ₗ[ℂ] (Fin n → ℂ)) (hr : SmoothRep ρ)

lemma pair_input (hb : Unitary ρ b) (x : X) (v w : Fin E.rank → U) (i : Fin P.n) :
    ∑ j, h.h x ((input P E ρ c hr i (b.coord j)).val x v)
      ((input P E ρ c hr i (b.coord j)).val x w) =
        (P.φ i x : ℂ)^2 * pair b E h x v w := by
  let t := rows P E ρ x x (P.sec i x)
  have ht (z) : t z = rotate E ρ (P.gauge (chart P x) (P.sec i x))⁻¹ z :=
    change_id E x x _
  have eq : pair b E h x (t v) (t w) = pair b E h x v w := by
    rw [ht,ht,pair_rotate ρ b E h hb]
  rw [← eq,pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let u := contract E (b.coord j) x (t v)
  let z := contract E (b.coord j) x (t w)
  change h.h x ((P.φ i x : ℂ) • u) ((P.φ i x : ℂ) • z) = _ * h.h x u z
  rw [h.linear,h.hermitian x _ u,h.linear,star_mul,← h.hermitian]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

lemma section_map {D T : SmoothBundle X ℂ} (L : Map D T) {W : Set X}
    (s : ∀ x, D.fiber x) (hs : D.SectionOn W s) :
    T.SectionOn W (fun x => L.val x (s x)) := by
  intro a i
  exact contraction (G := D) s
    (fun x => (LinearMap.proj i).comp ((T.coord a x).toLinearMap.comp (L.val x)))
    (fun d j => (hs d j).mono fun _ h => ⟨h.1.1,h.2⟩)
    (fun d v => (L.smooth a d v i).mono fun _ h => ⟨h.1.2,h.2⟩)

def metric (hb : Unitary ρ b) : (bundle P E ρ c hr).Metric where
  h := pair b E h
  add x u v w := by
    simp only [pair,map_add,h.add,Finset.sum_add_distrib]
  linear x z u v := by
    simp only [pair,map_smul,h.linear,Finset.mul_sum]
  hermitian x v w := by
    rw [pair,pair,star_sum]
    exact Finset.sum_congr rfl fun _ _ => h.hermitian _ _ _
  positive x v hv := pair_positive b E h x v hv
  smooth W ho s t hs ht := by
    let L := fun i j => input P E ρ c hr i (b.coord j)
    have hu (i j) := h.smooth W ho _ _ (section_map (L i j) s hs) (section_map (L i j) t ht)
    have sm : ScalarOn X W (fun x => ∑ i, ∑ j, h.h x ((L i j).val x (s x)) ((L i j).val x (t x))) :=
      contMDiffOn_finsetSum fun i _ => contMDiffOn_finsetSum fun j _ => hu i j
    refine sm.congr fun x _ => ?_
    dsimp only [L]
    simp_rw [pair_input ρ b E h P c hr hb]
    have one : ∑ i, (P.φ i x : ℂ)^2 = 1 := by exact_mod_cast P.squares x
    rw [← Finset.sum_mul,one,one_mul]

lemma pair_insert (x : X) (j : Fin r) (u : E.fiber x) (w : Fin E.rank → U) :
    pair b E h x (insert E (b j) x u) w = h.h x u (contract E (b.coord j) x w) := by
  have eq (l) : contract E (b.coord l) x (insert E (b j) x u) = if j = l then u else 0 := by
    change (E.coord x x).symm (fun k => b.coord l (E.coord x x u k • b j)) = _
    split
    · rename_i he
      subst l
      simp
    · rename_i he
      simp only [map_smul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right he,smul_zero]
      simp; rfl
  unfold pair
  rw [Fintype.sum_eq_single j]
  · rw [eq,ite_eq_left rfl]
  · intro l hl
    rw [eq,ite_eq_right (Ne.symm hl)]
    exact map_zero (form E h x _)

lemma point_adj (hb : Unitary ρ b) (i : Fin P.n) (j : Fin r) (x : X)
    (u : E.fiber x) (v : Fin E.rank → U) :
    (metric ρ b E h P c hr hb).h x ((output P E ρ c hr i (b j)).val x u) v =
      h.h x u ((input P E ρ c hr i (b.coord j)).val x v) := by
  let t := rows P E ρ x x (P.sec i x)
  have ht (z) : t z = rotate E ρ (P.gauge (chart P x) (P.sec i x))⁻¹ z :=
    change_id E x x _
  have eq (w) : pair b E h x (t w) (t v) = pair b E h x w v := by
    rw [ht,ht,pair_rotate ρ b E h hb]
  change pair b E h x ((P.φ i x : ℂ) • t.symm (insert E (b j) x u)) v =
    h.h x u ((P.φ i x : ℂ) • contract E (b.coord j) x (t v))
  rw [← eq,map_smul,LinearEquiv.apply_symm_apply]
  have lin (w : Fin E.rank → U) (z : ℂ) :
      pair b E h x (z • w) (t v) = z * pair b E h x w (t v) := by
    simp only [pair,map_smul,h.linear,Finset.mul_sum]
  rw [lin,pair_insert,h.hermitian x ((P.φ i x : ℂ) • contract E (b.coord j) x (t v)) u,h.linear,star_mul,← h.hermitian]
  simp only [Complex.star_def,Complex.conj_ofReal,mul_comm]
end Pairing

section Integration
open MeasureTheory
variable {X : Manifold} {E : SmoothBundle X ℂ} {δ : PositiveDensity X}
    (hc : Closed X) (μ : Sobolev.DensityMeasure δ) (h : E.Metric)
    {ι : Type} [Fintype ι]

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

include hc in
lemma integrable (s t : E.sections) :
    Integrable (fun x => h.h x (s.val x) (t.val x)) μ.μ := by
  let := hc.1
  let := finite_density hc μ
  have H := h.smooth univ isOpen_univ _ _ s.property t.property
  exact (continuousOn_univ.mp H.continuousOn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma sum_form (s : ι → E.sections) (t : E.sections) (x : X) :
    h.h x ((∑ j, s j).val x) (t.val x) = ∑ j, h.h x ((s j).val x) (t.val x) := by
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact map_sum (form E h x (t.val x)) _ _

include hc in
lemma pair_sum_left (s : ι → E.sections) (t : E.sections) :
    Sobolev.l2Pair μ h univ (∑ j, s j).val t.val =
      ∑ j, Sobolev.l2Pair μ h univ (s j).val t.val := by
  simp only [Sobolev.l2Pair,Measure.restrict_univ,sum_form]
  exact integral_finsetSum _ fun i _ => integrable hc μ h (s i) t

include hc in
lemma pair_sum_right (s : E.sections) (t : ι → E.sections) :
    Sobolev.l2Pair μ h univ s.val (∑ j, t j).val =
      ∑ j, Sobolev.l2Pair μ h univ s.val (t j).val := by
  have eq (x) : h.h x (s.val x) ((∑ j, t j).val x) =
      ∑ j, h.h x (s.val x) ((t j).val x) := by
    rw [h.hermitian,sum_form,star_sum]
    exact Finset.sum_congr rfl fun _ _ => (h.hermitian _ _ _).symm
  simp only [Sobolev.l2Pair,Measure.restrict_univ,eq]
  exact integral_finsetSum _ fun i _ => integrable hc μ h s (t i)
end Integration

section Adjoint
variable {G : CompactGroup} {X : Manifold} (P : Principal G X)
    {E F : SmoothBundle X ℂ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G.G U) {n m : ℕ}
    (c : (Fin E.rank → U) ≃ₗ[ℂ] (Fin n → ℂ)) (hr : SmoothRep ρ)
    (e : (Fin F.rank → U) ≃ₗ[ℂ] (Fin m → ℂ)) {r : ℕ} (b : Basis (Fin r) ℂ U)
    (hb : Unitary ρ b)

lemma output_adj {δ : PositiveDensity X} (μ : Sobolev.DensityMeasure δ) (h : E.Metric)
    (i : Fin P.n) (j : Fin r) (s : E.sections) (t : (bundle P E ρ c hr).sections) :
    Sobolev.l2Pair μ (metric ρ b E h P c hr hb) univ
      ((output P E ρ c hr i (b j)).act s).val t.val =
    Sobolev.l2Pair μ h univ s.val ((input P E ρ c hr i (b.coord j)).act t).val := by
  unfold Sobolev.l2Pair
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => point_adj ρ b E h P c hr hb i j x (s.val x) (t.val x)

lemma input_adj {δ : PositiveDensity X} (μ : Sobolev.DensityMeasure δ) (h : E.Metric)
    (i : Fin P.n) (j : Fin r) (s : (bundle P E ρ c hr).sections) (t : E.sections) :
    Sobolev.l2Pair μ h univ ((input P E ρ c hr i (b.coord j)).act s).val t.val =
    Sobolev.l2Pair μ (metric ρ b E h P c hr hb) univ s.val
      ((output P E ρ c hr i (b j)).act t).val := by
  unfold Sobolev.l2Pair
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [h.hermitian,(metric ρ b E h P c hr hb).hermitian]
  exact congrArg star (point_adj ρ b E h P c hr hb i j x (t.val x) (s.val x)).symm

theorem adjoint (hc : Closed X) {A : Action E F} {α : Symbol E F} (a : AdjointData A α)
    (s : (bundle P E ρ c hr).sections) (t : (bundle P F ρ e hr).sections) :
    Sobolev.l2Pair a.μ (metric ρ b F a.k P e hr hb) univ
      (operator P ρ c hr e b A s).val t.val =
    Sobolev.l2Pair a.μ (metric ρ b E a.h P c hr hb) univ s.val
      (operator P ρ e hr c b a.op t).val := by
  unfold operator
  rw [LinearMap.sum_apply,LinearMap.sum_apply,pair_sum_left hc,pair_sum_right hc]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [LinearMap.comp_apply]
  rw [output_adj,a.adj,input_adj P ρ c hr b hb]
end Adjoint

/-- Assemble the associated bundles and both operators in a common unitary basis. -/
theorem realize {G : CompactGroup} {X : Manifold} (P : Principal G X)
    {E F : SmoothBundle X ℂ} {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G.G U) (hr : SmoothRep ρ)
    {r : ℕ} (b : Basis (Fin r) ℂ U) (hb : Unitary ρ b)
    (hc : Closed X) {A : Action E F} {α : Symbol E F} (a : AdjointData A α)
    (pa : PrincipalSymbol 1 A α) (ea : ∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ))
    {i : ℤ} (count : Counts P A ρ a.op i) : TwistIndex P A α ρ i := by
  let c := (Module.finBasis ℂ (Fin E.rank → U)).equivFun
  let e := (Module.finBasis ℂ (Fin F.rank → U)).equivFun
  exact finish (P := P) (S := model P E ρ c hr) (T := model P F ρ e hr)
    (B := operator P ρ c hr e b A) (β := symbol P ρ c hr e b α)
    (C := operator P ρ e hr c b a.op) hc a ea count (graph P ρ c hr e b A) (graph P ρ e hr c b a.op)
    (metric ρ b E a.h P c hr hb) (metric ρ b F a.k P e hr hb)
    (adjoint P ρ c hr e b hb hc a) (principal P ρ c hr e b hc pa)
    (fun q ξ _ v k => symbol_formula P ρ c hr e b α q ξ v k)

end IndexGeometry.GEO12.CompactProduct.Twist

namespace IndexGeometry.GEO12.CompactProduct
open LinearMap LiftBundleGeometry Twist
set_option maxHeartbeats 1600000

theorem ofInvariant {G : CompactGroup} {X : Manifold} (P : Principal G X)
    {E F : SmoothBundle X ℂ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G.G U) (fd : FiniteDimensional ℂ U)
    (hr : ∀ (v : U) (f : Module.Dual ℂ U), ScalarOn G.G Set.univ (fun g => f (ρ g v)))
    (inv : ∃ B : U → U → ℂ,
      (∀ u v w, B (u+v) w = B u w + B v w) ∧
      (∀ (c : ℂ) u v, B (c • u) v = c * B u v) ∧
      (∀ u v, B v u = star (B u v)) ∧ (∀ u, u ≠ 0 → 0 < (B u u).re) ∧
      ∀ g u v, B (ρ g u) (ρ g v) = B u v)
    (hc : Closed X) {A : Psi.Action E F} {α : Psi.Symbol E F} (a : AdjointData A α)
    (pa : Psi.PrincipalSymbol 1 A α) (ea : ∀ x ξ, ξ ≠ 0 → Function.Bijective (α x ξ))
    {i : ℤ} (count : Counts P A ρ a.op i) : TwistIndex P A α ρ i := by
  obtain ⟨B,ha,hl,hh,hp,hi⟩ := inv
  obtain ⟨b,hb⟩ := invariantBasis ρ B ha hl hh hp hi
  exact realize P ρ hr b hb hc a pa ea count

theorem productTwistIndex : Spec.productTwistIndex :=
  fun d a ρ act i count =>
    ofInvariant (G := d.K) (X := d.X) (E := d.E) (F := d.E') (A := d.A) (α := d.α)
      (i := i) (U := ↥(ker d.B)) d.P ρ (finiteFiberKernel d)
      (smoothKernel d ρ act) (invariantProduct d ρ act) d.hX a d.pa d.ea count

end IndexGeometry.GEO12.CompactProduct
