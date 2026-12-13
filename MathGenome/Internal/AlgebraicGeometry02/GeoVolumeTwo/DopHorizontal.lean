import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.ContinuousMap.Compact
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopHorizontal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopHorizontalFields
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopHorizontalScalars
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopHorizontalConnection
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Filter Topology
namespace GeoVolumeTwo.HorizontalComparison
open CategoryTheory.Limits Analytification GeoVolumeTwo.Differential AnalyticD Spencer SpencerHomComparison
set_option backward.isDefEq.respectTransparency false

lemma poincareZero {n : ℕ} {p : Coord n} {f : Coord n → ℂ} (hf : AnalyticAt ℂ f p)
    (h : ∀ᶠ z in 𝓝 p, fderiv ℂ f z = 0) : ∀ᶠ z in 𝓝 p, f z = f p := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
  filter_upwards [Metric.ball_mem_nhds p hr] with z hz
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
    (fun _ hy => (hs hy).1.differentiableAt.differentiableWithinAt)
    (fun _ hy => (hs hy).2) hz (Metric.mem_ball_self hr)

theorem naturality : Naturality := by
  intro T O A M A' M' H H' R R' K K' u u' hu hu' a b l hl f g hf hg
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (atZero H.F)).mp
  apply (cancel_mono (K'.ident 0).hom).mp
  simp only [HomologicalComplex.comp_f, Category.assoc]
  have hf0 : atZero H.F ≫ ((CochainComplex.singleFunctor (Sh T) 0).map f).f 0 =
      f ≫ atZero H'.F := by
    unfold atZero
    rw [HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hf0]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨U⟩ := V
  apply ConcreteCategory.hom_ext
  intro s
  apply (K'.e 0).inj U
  funext W
  apply LinearMap.ext
  intro t
  change (K'.e 0).e U ((g.f 0 ≫ (K'.ident 0).hom).hom.app (op U)
    ((atZero H.F ≫ u.f 0).hom.app (op U) s)) W t =
    (K'.e 0).e U ((atZero H'.F ≫ u'.f 0 ≫ (K'.ident 0).hom).hom.app (op U)
      (f.hom.app (op U) s)) W t
  rw [hg,hu',hf]
  change l.hom.app (op W.val) ((K.e 0).e U
    ((atZero H.F ≫ u.f 0 ≫ (K.ident 0).hom).hom.app (op U) s) W _) = _
  rw [hu]
  exact congrArg (fun z : M.F ⟶ (R'.term 0).F =>
    z.hom.app (op W.val) (H.e U s W (a.hom.app (op W.val) t))) hl

section Radial
open ContinuousAlternatingMap
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def weighted (p : FormalMultilinearSeries ℂ E F) (k : ℕ) :
    FormalMultilinearSeries ℂ E F :=
  fun n => ((n + k : ℕ) : ℂ)⁻¹ • p n

lemma weighted_radius (p : FormalMultilinearSeries ℂ E F) (k : ℕ) :
    p.radius ≤ (weighted p k).radius := by
  apply FormalMultilinearSeries.radius_le_of_le
  intro n
  rw [weighted,norm_smul,norm_inv,Complex.norm_natCast]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases h : n + k = 0
  · simp [h]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

lemma deriv_diag (p : FormalMultilinearSeries ℂ E F) (n : ℕ) (x : E) :
    p.derivSeries n (fun _ => x) x = (n+1) • p (n+1) (fun _ => x) := by
  change (p.changeOriginSeries 1 n (fun _ => x)) (fun _ => x) = _
  simp only [FormalMultilinearSeries.changeOriginSeries, _root_.sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply, Finset.piecewise_same,
    Finset.sum_const,Finset.card_univ,Fintype.card_finset_len,Fintype.card_fin]
  simp [Nat.add_comm 1, Nat.choose_succ_self_right]
  exact congrArg ((n+1) • ·) (congrArg (fun m => p m (fun _ => x)) (Nat.add_comm 1 n))

lemma weighted_deriv (p : FormalMultilinearSeries ℂ E F) (k n : ℕ) :
    (weighted p k).derivSeries n = ((n+1+k : ℕ) : ℂ)⁻¹ • p.derivSeries n := by
  have e : (weighted p k).changeOriginSeries 1 n =
      ((n+1+k : ℕ) : ℂ)⁻¹ • p.changeOriginSeries 1 n := by
    unfold FormalMultilinearSeries.changeOriginSeries
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [FormalMultilinearSeries.changeOriginSeriesTerm,weighted,add_comm]
  ext v x
  simp [FormalMultilinearSeries.derivSeries,e]


variable {p b : FormalMultilinearSeries ℂ E F} {x : E} {r : ENNReal}
  {w u : E → F}

lemma weighted_series [CompleteSpace F] (h : HasFPowerSeriesOnBall w p x r) (k : ℕ) :
    ∃ u, HasFPowerSeriesOnBall u (weighted p k) x r := by
  have le := h.r_le.trans (weighted_radius p k)
  have a := (((weighted p k).hasFPowerSeriesOnBall
    (h.r_pos.trans_le le)).mono h.r_pos le).comp_sub x
  rw [zero_add] at a
  exact ⟨_,a⟩

lemma weighted_euler [CompleteSpace F] (h : HasFPowerSeriesOnBall w p x r)
    {k : ℕ} (hk : k ≠ 0) (a : HasFPowerSeriesOnBall u (weighted p k) x r)
    (y : E) (hy : y ∈ Metric.eball 0 r) :
    k • u (x+y) + fderiv ℂ u (x+y) y = w (x+y) := by
  have d : HasSum (fun i => i • (weighted p k i (fun _ => y))) (fderiv ℂ u (x+y) y) := by
    have s := (ContinuousLinearMap.apply ℂ F y).hasSum (a.fderiv.hasSum hy)
    have t := (hasSum_nat_add_iff (f := fun i => i • (weighted p k i (fun _ => y)))
      (g := fderiv ℂ u (x+y) y) 1).mp (by
        simpa only [ContinuousLinearMap.apply_apply,Function.comp_def,deriv_diag] using s)
    simpa using t
  refine HasSum.unique ?_ (h.hasSum hy)
  refine ((a.hasSum hy).const_smul k |>.add d).congr_fun ?_
  intro i
  simp only [← add_smul, Nat.add_comm k i, weighted,
    _root_.smul_apply]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀]
  exact_mod_cast (show i + k ≠ 0 by omega)


lemma weighted_closed [CompleteSpace F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (h : HasFPowerSeriesOnBall w p x r) {k : ℕ}
    (a : HasFPowerSeriesOnBall u (weighted p k) x r)
    (L : (E →L[ℂ] F) →L[ℂ] G) (hw : ∀ᶠ z in 𝓝 x, L (fderiv ℂ w z) = 0)
    (y : E) (hy : y ∈ Metric.eball 0 r) : L (fderiv ℂ u (x+y)) = 0 := by
  have hz : HasFPowerSeriesAt 0 (L.compFormalMultilinearSeries p.derivSeries) x :=
    (L.comp_hasFPowerSeriesOnBall h.fderiv).hasFPowerSeriesAt.congr hw
  refine HasSum.unique ((L.comp_hasFPowerSeriesOnBall a.fderiv).hasSum hy) ?_
  refine hasSum_zero.congr_fun ?_
  intro i
  change L ((weighted p k).derivSeries i (fun _ => y)) = 0
  have hi : L (p.derivSeries i (fun _ => y)) = 0 := hz.apply_eq_zero i y
  rw [weighted_deriv, _root_.smul_apply, map_smul,hi,smul_zero]

variable {q : ℕ}
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℂ] ℂ

abbrev cur : Form E (q+1) →L[ℂ] E →L[ℂ] Form E q := curryLeftLI.toContinuousLinearMap

lemma alt_contract (D : E →L[ℂ] Form E (q+1)) (h : alternatizeUncurryFin D = 0) (y : E) :
    alternatizeUncurryFin ((cur ∘L D).flip y) = D y := by
  ext v
  have z := congrArg (fun a : Form E (q+2) => a (Matrix.vecCons y v)) h
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_succ] at z
  rw [alternatizeUncurryFin_apply]
  have he (i : Fin (q+1)) : i.succ.removeNth (Matrix.vecCons y v) =
      Matrix.vecCons y (i.removeNth v) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
  simp [he,pow_succ,Fin.removeNth_zero] at z
  simp [cur,curryLeft_apply_apply]
  exact (sub_eq_zero.mp z).symm

lemma compose_linear {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) {f : E → F} {z : E} (a : AnalyticAt ℂ f z) :
    HasFDerivAt (fun t => L (f t)) (L ∘L fderiv ℂ f z) z :=
  L.hasFDerivAt.comp z a.differentiableAt.hasFDerivAt

lemma radial_primitive {u : E → Form E (q+1)} {z : E}
    (a : AnalyticAt ℂ u z) (h : extDeriv u z = 0) (x : E) :
    extDeriv (fun t => (u t).curryLeft (t-x)) z =
      (q+1) • u z + fderiv ℂ u z (z-x) := by
  have d₁ : HasFDerivAt (fun t => (u t).curryLeft) (cur ∘L fderiv ℂ u z) z :=
    compose_linear (G := E →L[ℂ] Form E q) cur a
  have d := d₁.clm_apply ((hasFDerivAt_id (𝕜 := ℂ) z).sub_const x)
  simp only [id_eq] at d
  unfold extDeriv
  rw [d.fderiv,alternatizeUncurryFin_add,alt_contract _ h]
  exact congrArg (· + fderiv ℂ u z (z-x)) (alternatizeUncurryFin_curryLeft (u z))

lemma poincarePositive [CompleteSpace E] (w : E → Form E (q+1)) (hw : AnalyticAt ℂ w x)
    (hc : ∀ᶠ z in 𝓝 x, extDeriv w z = 0) :
    ∃ v : E → Form E q, AnalyticAt ℂ v x ∧ ∀ᶠ z in 𝓝 x, extDeriv v z = w z := by
  obtain ⟨p,r,h⟩ := hw
  obtain ⟨u,a⟩ := weighted_series h (q+1)
  refine ⟨fun t => (u t).curryLeft (t-x),?_,?_⟩
  · exact ((cur (E := E) (q := q)).analyticAt_bilinear _).comp
      (a.analyticAt.prod (analyticAt_id.sub analyticAt_const))
  have hn : ∀ᶠ z in 𝓝 x, z - x ∈ Metric.eball 0 r := by
    have ht := (continuousAt_id (x := x)).sub (continuousAt_const (y := x))
    exact ht.preimage_mem_nhds (by simpa using Metric.eball_mem_nhds (0 : E) h.r_pos)
  filter_upwards [hn,a.analyticAt.eventually_analyticAt] with z hz az
  have c : extDeriv u (x + (z-x)) = 0 :=
    weighted_closed h a (alternatizeUncurryFinCLM ℂ E ℂ) hc _ hz
  have e := weighted_euler h (Nat.succ_ne_zero q) a _ hz
  rw [add_sub_cancel] at c e
  exact (radial_primitive az c x).trans e
end Radial

theorem poincare : Poincare := by
  intro n p
  exact ⟨fun _ => poincareZero,fun _ => poincarePositive⟩

section Comparison
open Spencer.Internal
variable {T : TopCat.{0}} {O : Functions T} (A M : DModule O)

def homSheaf : Represents A M where
  F := sheaf A M
  e U := (maps A M U).subtype
  inj _ := Subtype.val_injective
  range U f := ⟨by rintro ⟨x,rfl⟩; exact x.property,fun e => ⟨⟨f,e⟩,rfl⟩⟩
  res _ _ _ _ _ := rfl

variable {M} (R : Resolution M)

def injModel : Model A R where
  C := injComplex A R
  e i := homSheaf A (R.term i)
  ident _ := Iso.refl _
  diff _ _ _ _ _ _ := rfl

def comparisonMap : single (sheaf A M) ⟶ injComplex A R :=
  HomologicalComplex.mkHomFromSingle (post A (aug R) R.augLinear) (by
    intro k _
    apply postSquare
    · exact R.linear 0 k
    have h := R.aug.comm 0 k
    rw [HomologicalComplex.single_obj_d, zero_comp] at h
    simp [aug, reassoc_of% h])

lemma comparisonCanonical :
    Canonical (homSheaf A M) (injModel A R) (comparisonMap A R) := by
  intro U s W t
  have h : atZero (sheaf A M) ≫ (comparisonMap A R).f 0 =
      post A (aug R) R.augLinear := by
    unfold comparisonMap atZero
    rw [HomologicalComplex.mkHomFromSingle_f,Iso.inv_hom_id_assoc]
  change ((maps A (R.term 0) U).subtype
    ((atZero (sheaf A M) ≫ (comparisonMap A R).f 0).hom.app (op U) s)) W t = _
  rw [h]
  rfl

open HomologicalComplex
lemma aug_zero : aug R ≫ delta R 0 1 = 0 := by
  have h := R.aug.comm 0 1
  rw [HomologicalComplex.single_obj_d,zero_comp] at h
  simp [aug,SpencerHomComparison.delta,reassoc_of% h]

lemma zero_lift (U : Opens T) (s : Sec (R.term 0).F U)
    (hs : (delta R 0 1).hom.app (op U) s = 0) :
    ∃ t, (aug R).hom.app (op U) t = s := by
  have : Mono (aug R) := (zero_exact R).2
  choose V k h t ht using fun x : U => (zero_exact R).1 U s hs x.val x.property
  have cov : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,h ⟨x,hx⟩⟩
  have hc : TopCat.Presheaf.IsCompatible M.F.obj V t := by
    intro i j
    apply (ModuleCat.mono_iff_injective ((aug R).hom.app (op (V i ⊓ V j)))).mp (by infer_instance)
    change (aug R).hom.app _ (restrict M.F inf_le_left (t i)) =
      (aug R).hom.app _ (restrict M.F inf_le_right (t j))
    change ∀ i, (aug R).hom.app (op (V i)) (t i) = _ at ht
    rw [← natural,← natural,ht,ht,res_res,res_res]
  obtain ⟨u,hu⟩ := (M.F.existsUnique_gluing' V U (fun i => homOfLE (k i)) cov t hc).exists
  refine ⟨u,(R.term 0).F.eq_of_locally_eq' V U (fun i => homOfLE (k i)) cov _ _ ?_⟩
  intro i
  change restrict (R.term 0).F (k i) ((aug R).hom.app _ u) = _
  rw [natural,show restrict M.F (k i) u = t i from hu i]
  exact ht i

lemma post_exact : LocallyExact (post A (aug R) R.augLinear) ((injComplex A R).d 0 1) := by
  have : Mono (aug R) := (zero_exact R).2
  have inj (V : Opens T) := (ModuleCat.mono_iff_injective
    ((aug R).hom.app (op V))).mp (by infer_instance)
  intro U s hs x hx
  let f : maps A (R.term 0) U := s
  have cycle (W : Set.Iic U) (t : Sec A.F W.val) :
      (SpencerHomComparison.delta R 0 1).hom.app (op W.val) (f.val W t) = 0 :=
    congrArg (fun a : maps A (R.term 1) U => a.val W t) hs
  choose u hu using fun W t => zero_lift R W.val (f.val W t) (cycle W t)
  let g : Family A M U := fun W => {
    toFun := u W
    map_add' := by
      intro a b
      apply inj W.val
      rw [map_add,hu,hu,hu,map_add]
    map_smul' := by
      intro a b
      apply inj W.val
      simp only [map_smul,hu,RingHom.id_apply] }
  have hg : LocalHom A M g := by
    intro V h t
    constructor
    · intro W k
      apply inj W
      change (aug R).hom.app (op W) (restrict M.F k (u ⟨V,h⟩ t)) =
        (aug R).hom.app (op W) (u ⟨W,k.trans h⟩ _)
      rw [← natural,hu ⟨V,h⟩,hu ⟨W,k.trans h⟩]
      exact (f.property V h t).1 W k
    · intro P p
      apply inj V
      change (aug R).hom.app (op V) (u ⟨V,h⟩ (A.act P t)) =
        (aug R).hom.app (op V) (M.act P (u ⟨V,h⟩ t))
      have l : LinearOverD (L := M) (N := R.term 0) (aug R) := R.augLinear
      rw [l P p,hu ⟨V,h⟩,hu ⟨V,h⟩]
      exact (f.property V h t).2 P p
  refine ⟨U,le_rfl,hx,show maps A M U from ⟨g,hg⟩,?_⟩
  rw [res_id]
  apply Subtype.ext
  funext W
  exact LinearMap.ext (hu W)

lemma neg_zero (i : ℤ) (hi : i < 0) : IsZero ((injComplex A R).X i) := by
  rw [IsZero.iff_id_eq_zero]
  apply Internal.homExt
  intro U s W t
  have hz := (R.nonneg i hi).of_iso (R.iso i).symm
  have h := congrArg (fun z : (R.term i).F ⟶ (R.term i).F =>
    z.hom.app (op W.val) ((show maps A (R.term i) U from s).val W t))
    (hz.eq_of_src (𝟙 _) 0)
  exact h

lemma quasi_zero : QuasiIsoAt (comparisonMap A R) 0 := by
  have : Mono (aug R) := (zero_exact R).2
  have mon : Mono (post A (aug R) R.augLinear) :=
    Represents.post_mono (R := homSheaf A M) (S := homSheaf A (R.term 0))
      (u := aug R) (fun _ _ _ _ => rfl)
  let S := ShortComplex.mk (post A (aug R) R.augLinear) ((injComplex A R).d 0 1)
    (by apply postSquare
        · exact R.linear 0 1
        · exact aug_zero R)
  have ex : S.Exact := (exact_iff_local S).mpr (post_exact A R)
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),ShortComplex.quasiIso_iff_of_zeros]
  · simp only [shortComplexFunctor'_map_τ₂, shortComplexFunctor'_obj_g, comparisonMap,
      mkHomFromSingle_f]
    refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨ex,mon⟩
    exact ShortComplex.isoMk (singleObjXSelf (ComplexShape.up ℤ) 0 (sheaf A M))
      (Iso.refl _) (Iso.refl _) (by simp [S]) (by simp [S])
  · rfl
  · rfl
  · exact (neg_zero A R (-1) (by decide)).eq_of_src _ _

lemma quasi_of_positive (h : ∀ i : ℤ, 0 < i → (injComplex A R).ExactAt i) :
    QuasiIso (comparisonMap A R) := by
  constructor
  intro i
  by_cases e : i = 0
  · subst i
    exact quasi_zero A R
  rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ i e)]
  rcases lt_or_gt_of_ne e with hi | hi
  · exact ExactAt.of_isZero (neg_zero A R i hi)
  · exact h i hi

lemma computes_of_quasi (hq : ∀ J : Resolution M, QuasiIso (comparisonMap A J)) :
    Computes (homSheaf A M) :=
  fun J => ⟨injModel A J,homComplex A J,comparisonMap A J,comparisonCanonical A J,hq J⟩

variable {A}

lemma computes_iff (H : Represents A M) (h : Computes H) (P : D T) :
    RHom A M P ↔ Nonempty (DerivedCategory.Q.obj (single H.F) ≅ P) := by
  have eq (J : Resolution M) : Nonempty (DerivedCategory.Q.obj (single H.F) ≅
      DerivedCategory.Q.obj (injComplex A J)) := by
    obtain ⟨K,hK,u,_,hu⟩ := h J
    obtain ⟨e⟩ := injIso J hK
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ u).mpr hu
    exact ⟨asIso (DerivedCategory.Q.map u) ≪≫ DerivedCategory.Q.mapIso e⟩
  rw [rhom_iff]
  constructor
  · rintro ⟨J,⟨e⟩⟩
    obtain ⟨i⟩ := eq J
    exact ⟨i ≪≫ e⟩
  · rintro ⟨e⟩
    have ops := Internal.operators O
    obtain ⟨J⟩ := SpencerInjectives.existence O ops.add ops.comp ops.res ops.mul M
    obtain ⟨i⟩ := eq J
    exact ⟨J,⟨i.symm ≪≫ e⟩⟩

variable {B : DModule O}

def changeTarget (e : B.F ≅ M.F) (he : LinearOverD (L := B) (N := M) e.hom) :
    Resolution B where
  I := R.I
  term := R.term
  iso := R.iso
  inj := R.inj
  nonneg := R.nonneg
  linear := R.linear
  aug := (CochainComplex.singleFunctor (Sh T) 0).map e.hom ≫ R.aug
  exact := by
    have := R.exact
    infer_instance
  augLinear := by
    rw [HomologicalComplex.comp_f,HomologicalComplex.single_map_f_self]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    intro U P hp s
    change (aug R).hom.app (op U) (e.hom.hom.app (op U) (B.act P s)) = _
    rw [he P hp]
    exact R.augLinear P hp _

lemma structureIso (a : StructureModule A) (b : StructureModule B) :
    ∃ e : A.F ≅ B.F, LinearOverD (L := A) (N := B) e.hom := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i ≪≫ j.symm,?_⟩
  intro U P hp s
  have t (u : Sec O.F U) : j.hom.hom.app (op U) (j.inv.hom.app (op U) u) = u :=
    congrArg (fun f : O.F ⟶ O.F => f.hom.app (op U) u) j.inv_hom_id
  apply (ConcreteCategory.bijective_of_isIso (j.hom.hom.app (op U))).1
  rw [hj P hp]
  change j.hom.hom.app (op U) (j.inv.hom.app (op U) (i.hom.hom.app (op U) _)) =
    P ⟨U,show U ≤ U from le_rfl⟩ (j.hom.hom.app (op U) (j.inv.hom.app (op U) (i.hom.hom.app (op U) _)))
  rw [t,t,hi P hp]

lemma sol_iff (n : ℕ) (a : StructureModule A) (L : Represents M A) (h : Computes L)
    (P : D T) : Sol n M P ↔ Nonempty (shift n L.F ≅ P) := by
  constructor
  · rintro ⟨B,K,b,⟨J,C,hC,i⟩,⟨p⟩⟩
    obtain ⟨e,he⟩ := structureIso a b
    have r : RHom M A K := ⟨changeTarget J e he,C,hC,i⟩
    obtain ⟨u⟩ := (computes_iff L h K).mp r
    exact ⟨(shiftFunctor (D T) (n : ℤ)).mapIso u ≪≫ p⟩
  · exact fun p => ⟨A,_,a,(computes_iff L h _).mpr ⟨Iso.refl _⟩,p⟩

lemma dr_iff (n : ℕ) (a : StructureModule A) (H : Represents A M) (h : Computes H)
    (S : Hol.Data O) (hs : Hol.Resolves S n) (P : D T) :
    DR n M P ↔ Nonempty (shift n H.F ≅ P) := by
  have ops := Internal.operators O
  have compareAll (L : DModule O) (hl : StructureModule L) (K : D T)
      (r : RHom L M K) :
      Nonempty (K ≅ DerivedCategory.Q.obj (complex M hs.1)) := by
    obtain ⟨J,C,hC,⟨i⟩⟩ := r
    obtain ⟨j⟩ := SpencerHomComparison.compare ops Internal.represents M L hl J C hC
      S.term (Internal.augmented hs) n (Internal.localBases hs) _ (spencerHom M hs.1)
    exact ⟨i.symm ≪≫ j⟩
  have r := (computes_iff H h _).mpr ⟨Iso.refl _⟩
  constructor
  · rintro ⟨L,K,hl,hK,⟨p⟩⟩
    obtain ⟨i⟩ := compareAll A a _ r
    obtain ⟨j⟩ := compareAll L hl _ hK
    exact ⟨(shiftFunctor (D T) (n : ℤ)).mapIso (i ≪≫ j.symm) ≪≫ p⟩
  · exact fun p => ⟨A,_,a,r,p⟩

lemma comparisonAt_of_quasi {n : ℕ} (S : Hol.Data O) (hs : Hol.Resolves S n)
    (a : StructureModule A) (c : Connection M.toOModule)
    (hc : Induces M c) (hf : Flat c) (hb : Framed c)
    (he : SectionsComparison A M c (homSheaf A M) (homSheaf M A))
    (hd : ∀ J : Resolution M, QuasiIso (comparisonMap A J))
    (hl : ∀ J : Resolution A, QuasiIso (comparisonMap M J)) :
    ComparisonAt n M := by
  have d := computes_of_quasi A hd
  have l := computes_of_quasi M hl
  exact ⟨A,c,_,_,a,hc,hf,hb,he,d,l,fun P =>
    ⟨dr_iff n a _ d S hs P, sol_iff n a _ l P⟩⟩

lemma horizontal_of_sections {c : Connection M.toOModule}
    {H : Represents A M} {L : Represents M A} (h : SectionsComparison A M c H L) :
    Horizontal c H.F := by
  obtain ⟨_,_,_,_,_,j,hj,_,r⟩ := h
  exact ⟨j,hj,r⟩

lemma algebraic_of_analytic (h : AnalyticComparison)
    (existence : ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
      SmoothOfRelativeDimension n X.hom → ∀ A : LeftModule X, IsFiniteLocallyFree A.M →
      ∃ (O : Functions (An X)) (M : DModule O), Analytifies n A M)
    (bundle : ∀ (X : Space) [Fact (good X)] (n : ℕ) (A : LeftModule X),
      IsFiniteLocallyFree A.M → ∀ (O : Functions (An X)) (M : DModule O),
      Analytifies n A M → Bundle M.toOModule) : AlgebraicComparison := by
  intro X _ n hs hn A ha
  refine ⟨existence X n hs hn A ha,?_⟩
  intro O M hm
  have hb := bundle X n A ha O M hm
  obtain ⟨_,_,B,ho,_⟩ := hm
  exact ⟨hb,h X n hs hn B O ho M hb⟩

end Comparison

namespace PathODE
open scoped unitInterval
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
abbrev PathSpace (E : Type) [TopologicalSpace E] := C(I,E)

omit [NormedSpace ℂ E] in
lemma update_eval {n : ℕ} [DecidableEq (Fin n)] (m : Fin n → PathSpace E) (i : Fin n) (v : PathSpace E) (s : I) :
    (fun j => (Function.update m i v j) s) = Function.update (fun j => m j s) i (v s) := by
  funext j
  by_cases h : j = i <;> simp [h]

def liftTerm {n : ℕ} (P : E [×n]→L[ℂ] F) :
    MultilinearMap ℂ (fun _ : Fin n => PathSpace E) (PathSpace F) where
  toFun m := ⟨fun s => P (fun i => m i s), P.cont.comp (continuous_pi fun i => (m i).continuous)⟩
  map_update_add' m i a b := by
    ext s
    change P (fun j => (Function.update m i (a+b) j) s) =
      P (fun j => (Function.update m i a j) s) + P (fun j => (Function.update m i b j) s)
    rw [update_eval,update_eval,update_eval,ContinuousMap.add_apply,P.map_update_add]
  map_update_smul' m i c a := by
    ext s
    change P (fun j => (Function.update m i (c • a) j) s) =
      c • P (fun j => (Function.update m i a j) s)
    rw [update_eval,update_eval,ContinuousMap.smul_apply,P.map_update_smul]

lemma liftBound {n : ℕ} (P : E [×n]→L[ℂ] F) (m : Fin n → PathSpace E) :
    ‖liftTerm P m‖ ≤ ‖P‖ * ∏ i, ‖m i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  refine (P.le_opNorm (fun i => m i s)).trans ?_
  gcongr with i
  exact (m i).norm_coe_le_norm s

def pathSeries (p : FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ (PathSpace E) (PathSpace F) :=
  fun n => (liftTerm (p n)).mkContinuous ‖p n‖ (liftBound _)

lemma analytic_paths [CompleteSpace F] {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) :
    ∃ g : PathSpace E → PathSpace F, AnalyticAt ℂ g (ContinuousMap.const I x) ∧
      ∀ᶠ u in 𝓝 (ContinuousMap.const I x), ∀ s : I, g u s = f (u s) := by
  obtain ⟨p,r,h⟩ := hf
  have le : r ≤ (pathSeries p).radius :=
    h.r_le.trans (FormalMultilinearSeries.radius_le_of_le (fun n =>
      (liftTerm (p n)).mkContinuous_norm_le (norm_nonneg _) (liftBound _)))
  let a := ContinuousMap.const I x
  have ha := (((pathSeries p).hasFPowerSeriesOnBall
    (h.r_pos.trans_le le)).mono h.r_pos le).comp_sub a
  rw [zero_add] at ha
  refine ⟨_,ha.analyticAt,?_⟩
  filter_upwards [Metric.eball_mem_nhds a h.r_pos] with u hu
  intro s
  let v := u - a
  have hv : v ∈ Metric.eball 0 r := by
    simpa [Metric.mem_eball,edist_eq_enorm_sub,v] using hu
  have hs : v s ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball,edist_zero_right, ← ofReal_norm] at hv ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (v.norm_coe_le_norm s)) hv
  have eq := HasSum.unique ((ContinuousMap.evalCLM ℂ s).hasSum (ha.hasSum hv)) (h.hasSum hs)
  change (pathSeries p).sum (a+v-a) s = f (x + v s) at eq
  have e : a + v = u := add_sub_cancel _ _
  rw [show x + v s = u s from congrArg (fun b : PathSpace E => b s) e,e] at eq
  exact eq


abbrev EndPath (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  PathSpace F →L[ℂ] PathSpace F

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
def pointwise : PathSpace (F →L[ℂ] F) →L[ℂ] EndPath F := by
  let f (a : PathSpace (F →L[ℂ] F)) (b : PathSpace F) : PathSpace F :=
    ⟨_,a.continuous.clm_apply b.continuous⟩
  refine LinearMap.mkContinuous₂ (𝕜 := ℂ) (𝕜₂ := ℂ) (𝕜₃ := ℂ) (σ₁₃ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) (E := PathSpace (F →L[ℂ] F)) (F := PathSpace F) (G := PathSpace F) (LinearMap.mk₂ ℂ f (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ ?_) 1 ?_
  · intro a b c
    ext s
    exact map_add (a s) _ _
  · intro c a b
    ext s
    exact map_smul (a s) c _
  · intro a b
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact ((a t).le_opNorm (b t)).trans (mul_le_mul (a.norm_coe_le_norm t)
      (b.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg a))

variable [CompleteSpace F]
abbrev clip := Set.projIcc (0:ℝ) 1 zero_le_one

lemma fundamental (v : PathSpace F) (b : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, v (clip s)) (v (clip b)) b := by
  have h : Continuous (fun t => v (clip t)) := v.continuous.comp continuous_projIcc
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

def primitive : EndPath F := by
  let L : PathSpace F →ₗ[ℂ] PathSpace F := {
    toFun v := ⟨fun t => ∫ s in (0:ℝ)..t.val, v (clip s),
      (continuous_iff_continuousAt.mpr fun t => (fundamental v t).continuousAt).comp
        continuous_subtype_val⟩
    map_add' v w := by
      ext t
      exact intervalIntegral.integral_add
        ((v.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((w.continuous.comp continuous_projIcc).intervalIntegrable _ _)
    map_smul' c v := by
      ext t
      exact intervalIntegral.integral_smul c (fun s => v (clip s)) }
  refine L.mkContinuous 1 ?_
  intro v
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖∫ s in (0:ℝ)..t.val, v (clip s)‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖v‖) (fun s _ => v.norm_coe_le_norm (clip s))).trans
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2


lemma analytic_solve {x : E} {L : E → F →L[ℂ] F} {b : E → F}
    (hL : AnalyticAt ℂ L x) (hz : L x = 0) (hb : AnalyticAt ℂ b x) :
    ∃ v : E → F, AnalyticAt ℂ v x ∧ ∀ᶠ y in 𝓝 x,
      ∀ w, w = b y + L y w ↔ w = v y := by
  let G := fun y => Ring.inverse (1 - L y)
  have hG : AnalyticAt ℂ G x := by
    have h := analyticAt_inverse_one_sub ℂ (F →L[ℂ] F)
    rw [← hz] at h
    exact h.comp hL
  refine ⟨fun y => G y (b y),?_,?_⟩
  · exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp (hG.prod hb)
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (1 - L y) :=
    (continuousAt_const.sub hL.continuousAt).eventually
      (Units.isOpen.eventually_mem (by simp [hz]))
  filter_upwards [hu] with y hy
  intro w
  rw [← sub_eq_iff_eq_add]
  change (1 - L y) w = b y ↔ w = G y (b y)
  have left (w : F) : G y ((1-L y) w) = w :=
    congrArg (fun e : F →L[ℂ] F => e w) (Ring.inverse_mul_cancel _ hy)
  have right (w : F) : (1-L y) (G y w) = w :=
    congrArg (fun e : F →L[ℂ] F => e w) (Ring.mul_inverse_cancel _ hy)
  exact ⟨fun h => (left w).symm.trans (congrArg (G y) h), fun h => h ▸ right _⟩

def segment (t : ℂ) (z : E × ℂ) : PathSpace (E × ℂ) :=
  ⟨fun s => (z.1,t + (s.val : ℂ) * (z.2-t)),by fun_prop⟩

omit [NormedSpace ℂ E] in
lemma segment_base (p : E) (t : ℂ) : segment t (p,t) = ContinuousMap.const I (p,t) := by
  ext s <;> simp [segment]

lemma analytic_segment (p : E) (t : ℂ) : AnalyticAt ℂ (segment (E := E) t) (p,t) := by
  let u : PathSpace (E × ℂ) := ⟨fun s => (0,(s.val : ℂ)),by fun_prop⟩
  have h : segment (E := E) t = fun z : E × ℂ =>
      ContinuousMap.const I (z.1,t) + (z.2-t) • u := by
    funext z
    ext s <;> simp [segment,u,mul_comm]
  rw [h]
  exact (((ContinuousLinearMap.const ℂ (M := E × ℂ) I).analyticAt _).comp
    (analyticAt_fst.prod analyticAt_const)).add
      ((analyticAt_snd.sub analyticAt_const).smul analyticAt_const)


variable (A : E × ℂ → F →L[ℂ] F) (g : E → F) (t : ℂ)

omit [CompleteSpace F] in
lemma analytic_scale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {u : E × ℂ → F} {p : E} (L : F →L[ℂ] Y) (h : AnalyticAt ℂ u (p,t)) :
    AnalyticAt ℂ (fun z => (z.2-t) • L (u z)) (p,t) :=
  (analyticAt_snd.sub analyticAt_const).smul ((L.analyticAt _).comp h)

def Good (z : E × ℂ) (u : PathSpace F) : Prop :=
  ∃ a : PathSpace (F →L[ℂ] F), (∀ s, a s = A (segment t z s)) ∧
    ∀ v : PathSpace F, (∀ s : I, v s = g z.1 + (z.2-t) •
      primitive (pointwise a v) s) ↔ v = u

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
lemma paths (p : E) (ha : AnalyticAt ℂ A (p,t)) (hg : AnalyticAt ℂ g p) :
    ∃ v : E × ℂ → PathSpace F, AnalyticAt ℂ v (p,t) ∧
      ∀ᶠ z in 𝓝 (p,t), Good A g t z (v z) := by
  obtain ⟨a,ah,ae⟩ := analytic_paths ha
  rw [← segment_base] at ah ae
  let B : PathSpace (F →L[ℂ] F) →L[ℂ] EndPath F :=
    (ContinuousLinearMap.compL ℂ _ _ _ primitive) ∘L pointwise
  let L : E × ℂ → EndPath F := fun z => (z.2-t) • B (a (segment t z))
  have hL : AnalyticAt ℂ L (p,t) :=
    analytic_scale t (Y := EndPath F) B (ah.comp (analytic_segment p t))
  have hz : L (p,t) = 0 := by
    ext v s
    change (t-t) • _ = (0 : F)
    rw [sub_self,zero_smul]
  have hb : AnalyticAt ℂ (fun z : E × ℂ => ContinuousMap.const I (g z.1)) (p,t) :=
    ((ContinuousLinearMap.const ℂ (M := F) I).analyticAt _).comp (hg.comp analyticAt_fst)
  obtain ⟨v,hv,h⟩ := analytic_solve hL hz hb
  refine ⟨v,hv,?_⟩
  filter_upwards [h,(analytic_segment p t).continuousAt.eventually ae] with z h₁ h₂
  refine ⟨_,h₂,fun w => ?_⟩
  rw [← h₁ w]
  exact ⟨fun e => ContinuousMap.ext e,fun e s =>
    congrArg (fun m : PathSpace F => m s) e⟩


def reparam (v : PathSpace F) (q : I) : PathSpace F :=
  ⟨fun s => v (q*s),v.continuous.comp (continuous_const.mul continuous_id)⟩

lemma primitive_scale (v : PathSpace F) (q s : I) :
    primitive v (q*s) = (q.val : ℂ) • primitive (reparam v q) s := by
  rw [Complex.coe_smul]
  change (∫ u in (0:ℝ)..q.val*s.val, v (clip u)) =
    q.val • ∫ u in (0:ℝ)..s.val, v (q * clip u)
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := s.val) (fun u => v (clip u)) q.val
  rw [mul_zero] at h
  rw [← h]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le s.property.1] at hx
  have hx' : x ∈ I := ⟨hx.1,hx.2.trans s.property.2⟩
  change v (clip (q.val*x)) = v (q * clip x)
  unfold clip
  rw [Set.projIcc_of_mem _ hx',Set.projIcc_of_mem _ (unitInterval.mul_mem q.property hx')]
  rfl

omit [NormedSpace ℂ E] in
lemma segment_mul (z : E × ℂ) (q s : I) :
    segment t (segment t z q) s = segment t z (q*s) := by
  change (z.1,t + (s.val : ℂ) * (t + (q.val : ℂ) * (z.2-t)-t)) =
    (z.1,t + ((q.val*s.val : ℝ) : ℂ) * (z.2-t))
  rw [Complex.ofReal_mul]
  congr 1
  ring

omit [NormedSpace ℂ E] in
lemma good_scale {z : E × ℂ} {v w : PathSpace F} (q : I)
    (hv : Good A g t z v) (hw : Good A g t (segment t z q) w) :
    w 1 = v q := by
  obtain ⟨a,ha,h⟩ := hv
  obtain ⟨b,hb,k⟩ := hw
  have e : pointwise b (reparam v q) = reparam (pointwise a v) q := by
    ext s
    change b s (v (q*s)) = a (q*s) (v (q*s))
    rw [hb,ha,segment_mul]
  have eq : reparam v q = w := by
    apply (k _).mp
    intro s
    rw [e]
    change v (q*s) = g z.1 + (t + (q.val : ℂ) * (z.2-t)-t) • _
    rw [(h v).mpr rfl (q*s),primitive_scale,add_sub_cancel_left,mul_comm,mul_smul]
  rw [← eq]
  change v (q * 1) = v q
  rw [mul_one]


omit [NormedSpace ℂ E] in
lemma segment_end (z : E × ℂ) : segment t z 1 = z := by
  change (z.1,t + ((1:ℝ) : ℂ) * (z.2-t)) = z
  simp

omit [NormedSpace ℂ E] in
lemma along {v : E × ℂ → PathSpace F} (z : E × ℂ)
    (h : ∀ᶠ w in 𝓝 z, Good A g t w (v w))
    (hd : DifferentiableAt ℂ (fun s => v (z.1,s) 1) z.2) (hne : z.2 ≠ t) :
    deriv (fun s => v (z.1,s) 1) z.2 = A z (v z 1) := by
  let f := fun s => v (z.1,s) 1
  let line := fun r : ℝ => t + (r : ℂ) * (z.2-t)
  have hl : line 1 = z.2 := by simp [line]
  have dl : HasDerivAt line (z.2-t) 1 := by
    have d : HasDerivAt (fun r : ℂ => t + r * (z.2-t)) (z.2-t) ((1:ℝ) : ℂ) := by
      simpa using (((hasDerivAt_id' ((1:ℝ) : ℂ)).mul_const (z.2-t)).const_add t)
    exact d.comp_ofReal
  have df : HasDerivAt f (deriv f z.2) (line 1) := hl.symm ▸ hd.hasDerivAt
  have df' := df.scomp 1 dl
  obtain ⟨a,ha,k⟩ := h.self_of_nhds
  let b := pointwise a (v z)
  have db := ((fundamental b 1).fun_const_smul (z.2-t)).const_add (g z.1)
  have hc : clip 1 = 1 := Set.projIcc_of_mem _ unitInterval.one_mem
  have hb : b (clip 1) = A z (v z 1) := by
    rw [hc]
    change a 1 (v z 1) = _
    rw [ha,segment_end]
  rw [hb] at db
  have hp : Tendsto (fun r => (z.1,line r)) (𝓝 1) (𝓝 z) := by
    simpa only [hl,Prod.mk.eta] using (tendsto_const_nhds (x := z.1)).prodMk_nhds dl.continuousAt
  have eq : f ∘ line =ᶠ[𝓝[I] (1:ℝ)] (fun r => g z.1 + (z.2-t) •
      ∫ s in (0:ℝ)..r, b (clip s)) := by
    filter_upwards [self_mem_nhdsWithin, (hp.eventually h).filter_mono nhdsWithin_le_nhds]
      with r hr hw
    exact (good_scale A g t (z := z) (v := v z) (w := v (z.1,line r))
      ⟨r,hr⟩ h.self_of_nhds hw).trans ((k _).mpr rfl ⟨r,hr⟩)
  have ud := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) 1 unitInterval.one_mem
  have dd := db.hasDerivWithinAt.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin unitInterval.one_mem)
  exact smul_right_injective F (sub_ne_zero.mpr hne)
    ((df'.hasDerivWithinAt.derivWithin ud).symm.trans (dd.derivWithin ud))


lemma endpoint {p : E} (ha : AnalyticAt ℂ A (p,t))
    {v : E × ℂ → PathSpace F} (hv : AnalyticAt ℂ v (p,t))
    (h : ∀ᶠ z in 𝓝 (p,t), Good A g t z (v z)) :
    ∀ᶠ z in 𝓝 (p,t), HasDerivAt (fun s => v (z.1,s) 1) (A z (v z 1)) z.2 := by
  have e : AnalyticAt ℂ (fun z => v z 1) (p,t) :=
    ((ContinuousMap.evalCLM ℂ (M := F) (1:I)).analyticAt _).comp hv
  have h' : ∀ᶠ z in 𝓝 (p,t), AnalyticAt ℂ (fun s => v (z.1,s) 1) z.2 := by
    filter_upwards [e.eventually_analyticAt] with z hz
    exact hz.comp (f := fun s => (z.1,s)) (analyticAt_const.prod analyticAt_id)
  filter_upwards [h.eventually_nhds,h'.eventually_nhds,ha.eventually_analyticAt] with z hz he hzA
  let f := fun s => v (z.1,s) 1
  have af : AnalyticAt ℂ f z.2 := he.self_of_nhds
  have da : ContinuousAt (fun s => A (z.1,s) (f s)) z.2 :=
    (hzA.continuousAt.comp (f := fun s => (z.1,s))
      (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply af.continuousAt
  have eq : deriv f z.2 = A z (v z 1) := by
    by_cases hne : z.2 ≠ t
    · exact along A g t z hz af.differentiableAt hne
    apply tendsto_nhds_unique_of_eventuallyEq
      (af.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z.2}ᶜ)))
      (da.tendsto.mono_left nhdsWithin_le_nhds)
    have ht : ContinuousAt (fun s => (z.1,s)) z.2 := continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [self_mem_nhdsWithin,(ht.eventually hz.eventually_nhds).filter_mono
      nhdsWithin_le_nhds,(ht.eventually he).filter_mono nhdsWithin_le_nhds] with s hs h₁ h₂
    exact along A g t (z.1,s) h₁ h₂.differentiableAt (by
      change s ≠ z.2 at hs
      exact hs.trans_eq (not_ne_iff.mp hne))
  rw [← eq]
  exact af.differentiableAt.hasDerivAt

end PathODE

open scoped unitInterval in
theorem transport : Transport := by
  intro m r p t A g ha hg
  obtain ⟨v,hv,h⟩ := PathODE.paths A g t p ha hg
  refine ⟨fun z => v z 1,?_,?_,PathODE.endpoint A g t ha hv h⟩
  · exact ((ContinuousMap.evalCLM ℂ (M := Coord r) (1:I)).analyticAt _).comp hv
  · have ht : Tendsto (fun y => (y,t)) (𝓝 p) (𝓝 (p,t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually h] with y hy
    obtain ⟨a,_,eq⟩ := hy
    simpa using (eq _).mpr (Eq.refl (v (y,t))) 1

section HorizontalKernel
open Spencer.Internal
variable {T : TopCat.{0}} {O : Functions T} {M : DModule O}
open Spencer.Coordinates
variable {U V : Opens T}

lemma one_res (O : Functions T) (h : V ≤ U) :
    restrict O.F h (O.one U) = O.one V := by
  apply O.faithful
  funext x
  rw [O.natural,O.unit,O.unit]
  rfl

lemma right_unit (f : Sec O.F U) : O.mul f (O.one U) = f := by
  apply O.faithful
  rw [O.product,O.unit,mul_one]

lemma field_unit {P : Operator O U} (p : VectorField P) :
    P ⟨U,show U ≤ U from le_rfl⟩ (O.one U) = 0 := by
  have e := p.2 U le_rfl (O.one U) (O.one U)
  rw [right_unit,right_unit,mulComm (O.one U),right_unit] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

lemma structure_act {P : Operator O U} (p : DifferentialOperator P) (f : Sec O.F U) :
    (structureSheaf O).act P f = P ⟨U,show U ≤ U from le_rfl⟩ f := by
  simp only [structureSheaf,ite_eq_left p]
  rfl

def Respects (M : DModule O) (s : Sec M.F U) (P : Operator O U) := DifferentialOperator P ∧ ∀ f : Sec O.F U,
    M.act P (M.mul f s) = M.mul (P ⟨U,show U ≤ U from le_rfl⟩ f) s
lemma respects_times (M : DModule O) (s : Sec M.F U) (g : Sec O.F U) :
    Respects M s (times O g) := by
    refine ⟨timesD _,fun f => ?_⟩
    rw [M.functions]
    change _ = M.mul (O.mul (restrict O.F (le_refl U) g) f) s
    rw [res_id,M.product]
    rfl

def actionSubalgebra (M : DModule O) (s : Sec M.F U) :
    Subalgebra ℂ (Operator O U) := by
  have sc := respects_times M s
  refine { carrier := {P | Respects M s P}
           algebraMap_mem' := fun c => by rw [constantTimes]; exact sc _
           zero_mem' := by rw [← timesZero]; exact sc _
           one_mem' := by rw [← timesUnit]; exact sc _
           add_mem' := ?_
           mul_mem' := ?_ }
  · intro P Q p q
    refine ⟨diffMul p.1 q.1,fun f => ?_⟩
    rw [M.comp _ _ p.1 q.1,Module.End.mul_apply,q.2,p.2]
    rfl
  · intro P Q p q
    refine ⟨diffAdd p.1 q.1,fun f => ?_⟩
    rw [M.add _ _ p.1 q.1,LinearMap.add_apply,p.2,q.2,Pi.add_apply,LinearMap.add_apply,map_add]
    rfl

variable {c : Connection M.toOModule}

lemma parallel_action (atlas : HasCharts O) (hc : Induces M c)
    {s : Sec M.F U} (hs : Parallel c U s) (h : V ≤ U)
    {P : Operator O V} (hp : DifferentialOperator P) (f : Sec O.F V) :
    M.act P (M.mul f (restrict M.F h s)) =
      M.mul (P ⟨V,show V ≤ V from le_rfl⟩ f) (restrict M.F h s) := by
  apply TopCat.Presheaf.IsSheaf.section_ext M.F.property
  intro z hz
  obtain ⟨W,k,hw,g⟩ := localGeneration atlas hp z hz
  let t := restrict M.F (k.trans h) s
  have d (Q : Operator O W) (q : VectorField Q) : Respects M t Q := by
    refine ⟨vectorD q,fun r => ?_⟩
    rw [← hc Q q,c.leibniz _ _ q,show c.nabla Q t = 0 from hs _ _ _ q,map_zero,add_zero]
  have a : Respects M t (cut k P) :=
    g (actionSubalgebra M t) (respects_times M t) d
  refine ⟨W,k,hw,?_⟩
  change restrict M.F k (M.act P _) = restrict M.F k (M.mul _ _)
  rw [M.localAction k _ hp,M.natural,M.natural,res_res,hp.1 V le_rfl W k f]
  exact a.2 _

abbrev unitHom (M : DModule O) := homSheaf (structureSheaf O) M

def evUnit (M : DModule O) (U : Opens T) : Sec (unitHom M).F U →ₗ[ℂ] Sec M.F U where
  toFun s := (unitHom M).e U s ⟨U,show U ≤ U from le_rfl⟩ (O.one U)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evUnit_res (s : Sec (unitHom M).F U) (h : V ≤ U) :
    restrict M.F h (evUnit M U s) = evUnit M V (restrict (unitHom M).F h s) := by
  let u := (unitHom M).e U s
  have hu : LocalHom (structureSheaf O) M u := ((unitHom M).range _ _).mp ⟨s,rfl⟩
  have e := (hu U le_rfl (O.one U)).1 V h
  change _ = u ⟨V,h⟩ (restrict O.F h (O.one U)) at e
  rw [one_res] at e
  exact e

def evaluation (M : DModule O) : (unitHom M).F ⟶ M.F :=
  ⟨{app := fun V => ModuleCat.ofHom (evUnit M V.unop)
    naturality := by
      intro V W k
      exact ConcreteCategory.hom_ext _ _ (fun s => (evUnit_res s (leOfHom k.unop)).symm)}⟩

lemma evUnit_formula (s : Sec (unitHom M).F U) (W : Set.Iic U) (f : Sec O.F W.val) :
    (unitHom M).e U s W f = M.mul f (restrict M.F W.property (evUnit M U s)) := by
  rw [evUnit_res]
  let u := (unitHom M).e U s
  have hu : LocalHom (structureSheaf O) M u := ((unitHom M).range _ _).mp ⟨s,rfl⟩
  have e := (hu W.val W.property (O.one W.val)).2 (times O f) (timesD _)
  rw [structure_act (timesD _),M.functions] at e
  change u W (O.mul (restrict O.F (le_refl W.val) f) (O.one W.val)) = _ at e
  rw [res_id,right_unit] at e
  exact e

instance evaluation_mono (M : DModule O) : Mono (evaluation M) where
  right_cancellation := by
    intro Z a b h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    obtain ⟨U⟩ := W
    apply ConcreteCategory.hom_ext
    intro s
    apply (unitHom M).inj U
    funext V
    apply LinearMap.ext
    intro f
    rw [evUnit_formula,evUnit_formula]
    have he : evUnit M U (a.hom.app (op U) s) = evUnit M U (b.hom.app (op U) s) :=
      congrArg (fun z : Z ⟶ M.F => z.hom.app (op U) s) h
    rw [he]

lemma evUnit_parallel (hc : Induces M c) (s : Sec (unitHom M).F U) :
    Parallel c U (evUnit M U s) := by
  intro V h P hp
  rw [evUnit_res,hc P hp]
  let u := (unitHom M).e U s
  have hu : LocalHom (structureSheaf O) M u := ((unitHom M).range _ _).mp ⟨s,rfl⟩
  have e := (hu V h (O.one V)).2 P (vectorD hp)
  rw [structure_act (vectorD hp),field_unit hp,map_zero] at e
  exact e.symm

lemma evUnit_range (atlas : HasCharts O) (hc : Induces M c) (s : Sec M.F U) :
    s ∈ Set.range ((evaluation M).hom.app (op U)) ↔ Parallel c U s := by
  constructor
  · rintro ⟨a,rfl⟩
    exact evUnit_parallel hc a
  intro hs
  let u : Family (structureSheaf O) M U := fun W =>
    (M.mul (U := W.val)).flip (restrict M.F W.property s)
  have hu : LocalHom (structureSheaf O) M u := by
    intro V h f
    constructor
    · intro W k
      change restrict M.F k (M.mul f (restrict M.F h s)) =
        M.mul (restrict O.F k f) (restrict M.F (k.trans h) s)
      rw [M.natural,res_res]
    · intro P hp
      rw [structure_act hp]
      exact (parallel_action atlas hc hs h hp f).symm
  obtain ⟨b,hb⟩ := ((unitHom M).range _ _).mpr hu
  refine ⟨b,?_⟩
  change (unitHom M).e U b ⟨U,show U ≤ U from le_rfl⟩ (O.one U) = s
  rw [hb]
  change M.mul (O.one U) (restrict M.F (le_refl U) s) = s
  rw [M.unit,res_id]
  rfl

theorem horizontal_unit (atlas : HasCharts O) (hc : Induces M c) :
    Horizontal c (unitHom M).F :=
  ⟨evaluation M,inferInstance,fun _ s => evUnit_range atlas hc s⟩

end HorizontalKernel
section Positive
open Spencer.Internal Spencer.Coordinates
variable {T : TopCat.{0}} {O : Functions T} {A B M N : DModule O} {U V : Opens T}

lemma quasi_of_spencer {n : ℕ} (S : Hol.Data O) (h : Hol.Resolves S n)
    (ex : ∀ i : ℤ, 0 < i → (complex M h.1).ExactAt i)
    (R : Resolution M) : QuasiIso (comparisonMap (structureSheaf O) R) := by
  obtain ⟨e⟩ := SpencerHomComparison.compare (Internal.operators O) Internal.represents M _
    (isStructureSheaf O) R _ (homComplex _ R) S.term (Internal.augmented h) n
      (Internal.localBases h) _ (spencerHom M h.1)
  apply quasi_of_positive
  intro i hi
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  apply ((ex i hi).isZero_homology).of_iso
  exact (DerivedCategory.homologyFunctorFactors (Sh T) i).symm.app _ ≪≫
    (DerivedCategory.homologyFunctor (Sh T) i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors (Sh T) i).app _

def DFrame (M : DModule O) (U : Opens T) (r : ℕ) :=
  ∃ b : Fin r → maps (structureSheaf O) M U, ∀ W : Set.Iic U,
    Function.Bijective (fun a : Fin r → Sec O.F W.val => ∑ i, (b i).val W (a i))

lemma frame_at (atlas : HasCharts O) {c : Connection M.toOModule} (hc : Induces M c)
    (hb : Framed c) (x : T) : ∃ U : Opens T, x ∈ U ∧ ∃ r, DFrame M U r := by
  obtain ⟨U,hx,r,b,hb,bij⟩ := hb x
  choose v hv using fun i => (evUnit_range atlas hc (b i)).mpr (hb i)
  refine ⟨U,hx,r,v,fun W => ?_⟩
  have eq : (fun a : Fin r → Sec O.F W.val =>
      ∑ i, (unitHom M).e U (v i) W (a i)) = (fun a =>
      ∑ i, M.mul (a i) (restrict M.F W.property (b i))) := by
    funext a
    apply Finset.sum_congr rfl
    intro i _
    rw [evUnit_formula,show evUnit M U (v i) = b i from hv i]
  exact eq.symm ▸ bij W.val W.property

def localComp (u : maps A B U) (v : maps B M U) : maps A M U := by
  refine ⟨fun W => (v.val W).comp (u.val W),?_⟩
  intro V h s
  constructor
  · intro W k
    simp only [LinearMap.comp_apply,(v.property V h _).1 W k,(u.property V h s).1 W k]
  · intro P hp
    simp only [LinearMap.comp_apply,(u.property V h s).2 P hp,(v.property V h _).2 P hp]

variable {r : ℕ} (b : Fin r → maps (structureSheaf O) M U)

def frameMap (W : Set.Iic U) :
    (Fin r → Sec O.F W.val) →ₗ[ℂ] Sec M.F W.val :=
  ∑ i, (b i).val W ∘ₗ LinearMap.proj i

lemma frameMap_apply (W : Set.Iic U) (a : Fin r → Sec O.F W.val) :
    frameMap b W a = ∑ i, (b i).val W (a i) := by
  simp [frameMap]
  rfl

variable (bij : ∀ W, Function.Bijective (frameMap b W))

def coeffMap (W : Set.Iic U) := (LinearEquiv.ofBijective (frameMap b W) (bij W)).symm

lemma reconstruct (W : Set.Iic U) (s : Sec M.F W.val) :
    (∑ i, (b i).val W (coeffMap b bij W s i)) = s := by
  rw [← frameMap_apply]
  exact (LinearEquiv.ofBijective (frameMap b W) (bij W)).apply_symm_apply _

def projection (i : Fin r) : maps M (structureSheaf O) U := by
  refine ⟨fun W => LinearMap.proj i ∘ₗ (coeffMap b bij W).toLinearMap,?_⟩
  intro V h s
  let Y : Set.Iic U := ⟨V,h⟩
  constructor
  · intro W k
    let Z : Set.Iic U := ⟨W,k.trans h⟩
    suffices (fun j => restrict O.F k (coeffMap b bij Y s j)) =
        coeffMap b bij Z (restrict M.F k s) from congrFun this i
    apply (bij Z).1
    rw [frameMap_apply,frameMap_apply,reconstruct,← reconstruct b bij Y s]
    conv => lhs; rw [reconstruct]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => ((b j).property V h _).1 W k |>.symm
  · intro P hp
    suffices coeffMap b bij Y (M.act P s) =
        (fun j => (structureSheaf O).act P (coeffMap b bij Y s j)) from congrFun this i
    apply (bij Y).1
    rw [frameMap_apply,frameMap_apply,reconstruct,← reconstruct b bij Y s]
    conv => rhs; rw [reconstruct]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => ((b j).property V h _).2 P hp |>.symm

variable {C : DModule O} {p : A.F ⟶ B.F} {d : B.F ⟶ C.F}

lemma framed_lift (x : T) (hx : x ∈ U)
    (free : DFrame M U r)
    (hp : LinearOverD (L := A) (N := B) p) (hd : LinearOverD (L := B) (N := C) d)
    (ex : LocallyExact (post (structureSheaf O) p hp) (post (structureSheaf O) d hd))
    (f : maps M B U) (hf : ∀ W s, d.hom.app (op W.val) (f.val W s) = 0) :
    ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∃ g : maps M A V, ∀ (W : Set.Iic V) s,
      p.hom.app (op W.val) (g.val W s) = f.val ⟨W.val,W.property.trans h⟩ s := by
  obtain ⟨b,hb⟩ := free
  have bij (W : Set.Iic U) : Function.Bijective (frameMap b W) := by
    rw [show ⇑(frameMap b W) = _ from funext (frameMap_apply b W)]
    exact hb W
  let a := structureSheaf O
  let l (i : Fin r) := localComp (b i) f
  let S := sheaf a B
  let P (i : Fin r) (V : Opens T) (h : V ≤ U) :=
    ∃ y : maps a A V, (post a p hp).hom.app (op V) y = restrict S h (l i)
  have res (i V h) (e : P i V h) (W) (k : W ≤ V) : P i W (k.trans h) := by
    obtain ⟨y,hy⟩ := e
    refine ⟨restrict (sheaf a A) k y,?_⟩
    rw [← natural,hy,res_res]
  have loc (i) : ∃ V, ∃ h : V ≤ U, x ∈ V ∧ P i V h := by
    apply ex U (l i) _ x hx
    apply Subtype.ext
    funext W
    exact LinearMap.ext (fun t => hf W ((b i).val W t))
  obtain ⟨V,h,hv,u⟩ := common x hx P res loc
  choose y hy using u
  let proj (i) := restrictMap M a h (projection b bij i)
  let g := ∑ i, localComp (proj i) (y i)
  refine ⟨V,h,hv,g,fun W s => ?_⟩
  let Z : Set.Iic U := ⟨W.val,W.property.trans h⟩
  have he (i) (t : Sec O.F W.val) :
      p.hom.app (op W.val) ((y i).val W t) = f.val Z ((b i).val Z t) :=
    congrArg (fun z : maps a B V => z.val W t) (hy i)
  have eg : g.val W s = ∑ i, (y i).val W (coeffMap b bij Z s i) := by
    simp only [g,Submodule.coe_sum,Finset.sum_apply,LinearMap.sum_apply]
    rfl
  rw [eg,map_sum]
  change _ = f.val Z s
  conv => rhs; rw [← reconstruct b bij Z s,map_sum]
  exact Finset.sum_congr rfl fun i _ => he i _

lemma framed_exact
    (frames : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r, DFrame M U r)
    (hp : LinearOverD (L := A) (N := B) p) (hd : LinearOverD (L := B) (N := C) d)
    (ex : LocallyExact (post (structureSheaf O) p hp) (post (structureSheaf O) d hd)) :
    LocallyExact (post M p hp) (post M d hd) := by
  intro U s hs x hx
  obtain ⟨V,hv,r,b,hb⟩ := frames x
  let W := U ⊓ V
  let i : W ≤ U := inf_le_left
  let j : W ≤ V := inf_le_right
  have free : DFrame M W r :=
    ⟨fun k => restrictMap _ _ j (b k),fun Z => hb ⟨Z.val,Z.property.trans j⟩⟩
  let f := restrictMap M B i s
  have hf (Z : Set.Iic W) (t) : d.hom.app (op Z.val) (f.val Z t) = 0 :=
    congrArg (fun a : maps M C U => a.val ⟨Z.val,Z.property.trans i⟩ t) hs
  obtain ⟨Y,l,hy,g,hg⟩ := framed_lift (U := W) x ⟨hx,hv⟩ free hp hd ex f hf
  refine ⟨Y,l.trans i,hy,g,?_⟩
  apply Subtype.ext
  funext Z
  exact LinearMap.ext (hg Z)

lemma quasi_framed (atlas : HasCharts O) {c : Connection M.toOModule} (hc : Induces M c)
    (hb : Framed c) {n : ℕ} (S : Hol.Data O) (h : Hol.Resolves S n)
    (ex : ∀ i : ℤ, 0 < i → (complex N h.1).ExactAt i) (R : Resolution N) :
    QuasiIso (comparisonMap M R) := by
  have := quasi_of_spencer S h ex R
  apply quasi_of_positive
  intro i hi
  have H := (exactAt_iff_of_quasiIsoAt
    (comparisonMap (structureSheaf O) R) i).mp
    (HomologicalComplex.exactAt_single_obj _ _ _ i hi.ne')
  rw [HomologicalComplex.exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp)] at H ⊢
  exact (exact_iff_local _).mpr
    (framed_exact (frame_at atlas hc hb) (R.linear (i-1) i) (R.linear i (i+1))
      ((exact_iff_local _).mp H))

lemma comparisonAt_of_spencer (atlas : HasCharts O) {c : Connection M.toOModule}
    (hc : Induces M c) (hf : Flat c) (hb : Framed c)
    {n : ℕ} (S : Hol.Data O) (h : Hol.Resolves S n)
    (hs : SectionsComparison (structureSheaf O) M c (unitHom M)
      (homSheaf M (structureSheaf O)))
    (ex : ∀ i : ℤ, 0 < i → (complex M h.1).ExactAt i)
    (ex₀ : ∀ i : ℤ, 0 < i → (complex (structureSheaf O) h.1).ExactAt i) :
    ComparisonAt n M :=
  comparisonAt_of_quasi S h (isStructureSheaf O) c hc hf hb hs
    (quasi_of_spencer S h ex) (quasi_framed atlas hc hb S h ex₀)

variable {S : Hol.Data O} (h : Hol.Laws S)

lemma local_spencer_iff (q : ℕ) :
    (complex M h).ExactAt (↑(q+1 : ℕ)) ↔
      LocallyExact (pre M h q) (pre M h (q+1)) := by
  rw [HomologicalComplex.exactAt_iff' _ (q : ℤ) _ (↑(q+2 : ℕ)) (by simp) (by simp; omega),
    exact_iff_local]
  change LocallyExact ((complex M h).d q (↑(q+1 : ℕ))) ((complex M h).d (↑(q+1 : ℕ)) (↑(q+2 : ℕ))) ↔ _
  rw [delta_eq,delta_eq]

lemma local_spencer_framed (q : ℕ)
    (frames : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r, DFrame M U r)
    (ex : LocallyExact (pre (structureSheaf O) h q) (pre (structureSheaf O) h (q+1))) :
    LocallyExact (pre M h q) (pre M h (q+1)) := by
  intro U s hs x hx
  obtain ⟨V,hv,r,b,hb⟩ := frames x
  have bij (W : Set.Iic V) : Function.Bijective (frameMap b W) := by
    rw [show ⇑(frameMap b W) = _ from funext (frameMap_apply b W)]
    exact hb W
  let W := U ⊓ V
  let i : W ≤ U := inf_le_left
  let j : W ≤ V := inf_le_right
  let a := structureSheaf O
  let f := restrictMap (S.term (q+1)) M i s
  let l (k : Fin r) := localComp f (restrictMap M a j (projection b bij k))
  let P (k : Fin r) (Y : Opens T) (u : Y ≤ W) :=
    ∃ y : maps (S.term q) a Y, (pre a h q).hom.app (op Y) y =
      restrict (sheaf (S.term (q+1)) a) u (l k)
  have res (k Y u) (e : P k Y u) (Z) (t : Z ≤ Y) : P k Z (t.trans u) := by
    obtain ⟨y,hy⟩ := e
    refine ⟨restrict (sheaf (S.term q) a) t y,?_⟩
    rw [← natural,hy,res_res]
  have loc (k) : ∃ Y, ∃ u : Y ≤ W, x ∈ Y ∧ P k Y u := by
    apply ex W (l k) _ x ⟨hx,hv⟩
    apply Subtype.ext
    funext Z
    apply LinearMap.ext
    intro t
    let L := (projection b bij k).val ⟨Z.val,Z.property.trans j⟩
    have e : f.val Z (S.d (q+1) Z.val t) = 0 :=
      congrArg (fun z : maps (S.term (q+2)) M U => z.val ⟨Z.val,Z.property.trans i⟩ t) hs
    exact (congrArg L e).trans (map_zero L)
  obtain ⟨Y,u,hy,m⟩ := common x (show x ∈ W from ⟨hx,hv⟩) P res loc
  choose y e using m
  let g := ∑ k, localComp (y k) (restrictMap a M (u.trans j) (b k))
  refine ⟨Y,u.trans i,hy,g,?_⟩
  apply Subtype.ext
  funext Z
  apply LinearMap.ext
  intro t
  let ZV : Set.Iic V := ⟨Z.val,Z.property.trans (u.trans j)⟩
  let ZW : Set.Iic W := ⟨Z.val,Z.property.trans u⟩
  have he (k) : (y k).val Z (S.d q Z.val t) =
      coeffMap b bij ZV (f.val ZW t) k :=
    congrArg (fun a : maps (S.term (q+1)) (structureSheaf O) Y => a.val Z t) (e k)
  change g.val Z (S.d q Z.val t) = f.val ZW t
  simp only [g,Submodule.coe_sum,Finset.sum_apply,LinearMap.sum_apply]
  refine Eq.trans (b := ∑ k, (b k).val ZV (coeffMap b bij ZV (f.val ZW t) k)) ?_
    (reconstruct b bij ZV _)
  exact Finset.sum_congr rfl fun k _ => congrArg ((b k).val ZV) (he k)

lemma positive_framed
    (frames : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r, DFrame M U r)
    (ex : ∀ i : ℤ, 0 < i → (complex (structureSheaf O) h).ExactAt i) :
    ∀ i : ℤ, 0 < i → (complex M h).ExactAt i := by
  intro i hi
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, i = ↑(q+1 : ℕ) := ⟨i.toNat-1,by omega⟩
  exact (local_spencer_iff h q).mpr (local_spencer_framed h q frames
    ((local_spencer_iff h q).mp (ex _ hi)))

lemma analytic_reduction (fr : Frames)
    (sections : ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
      SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
      Holomorphic X B O → ∀ M : DModule O,
      ∀ c : Connection M.toOModule, Induces M c → Framed c →
      SectionsComparison (structureSheaf O) M c (unitHom M) (homSheaf M (structureSheaf O)))
    (scalar : ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
      SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
      Holomorphic X B O → ∃ S : Hol.Data O, ∃ h : Hol.Resolves S n,
        ∀ i : ℤ, 0 < i → (complex (structureSheaf O) h.1).ExactAt i) :
    AnalyticComparison := by
  intro X _ n hs hn B O ho M hb
  obtain ⟨S,h,e⟩ := scalar X n hs hn B O ho
  obtain ⟨c,⟨hc,hf⟩,_⟩ := anForward M
  have ha := hasCharts hs ho
  have f := fr X hs B O ho _ hb c hf
  exact comparisonAt_of_spencer ha hc hf f S h (sections X n hs hn B O ho M c hc f)
    (positive_framed h.1 (frame_at ha hc f) e) e

end Positive
open Spencer.Coordinates
namespace Gauge
variable {n r : ℕ} {p : Coord n}

def reset (i : Fin n) (y : Coord n) (u : ℂ) : Coord n := y + (u - y i) • axis i

lemma reset_val (i : Fin n) (y : Coord n) (u : ℂ) (k : Fin n) :
    reset i y u k = if k = i then u else y k := by
  by_cases e : k = i <;> simp [reset,axis,e]

@[simp] lemma reset_self (i : Fin n) (y : Coord n) : reset i y (y i) = y := by
  simp [reset]

lemma reset_deriv (i : Fin n) (y : Coord n) (u : ℂ) :
    HasDerivAt (reset i y) (axis i) u := by
  simpa only [one_smul] using! ((((hasDerivAt_id' u).sub_const (y i)).smul_const (axis i)).const_add y)

lemma reset_analytic (i : Fin n) (x : Coord n × ℂ) :
    AnalyticAt ℂ (fun z : Coord n × ℂ => reset i z.1 z.2) x := by
  have a : AnalyticAt ℂ (fun z : Coord n × ℂ => z.1 i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp
      analyticAt_fst
  exact analyticAt_fst.add ((analyticAt_snd.sub a).smul analyticAt_const)

def freeze (s : Finset (Fin n)) (p y : Coord n) : Coord n :=
  fun i => if i ∈ s then p i else y i

@[simp] lemma freeze_self (s : Finset (Fin n)) (p : Coord n) : freeze s p p = p := by
  ext i
  simp [freeze]

lemma freeze_analytic (s : Finset (Fin n)) (p y : Coord n) : AnalyticAt ℂ (freeze s p) y := by
  apply AnalyticAt.pi (f := fun i x => freeze s p x i)
  intro i
  by_cases hi : i ∈ s
  · simp only [freeze,hi,ite_true]
    exact analyticAt_const
  · simp only [freeze,hi,ite_false]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : Coord n → F}

lemma axis_deriv (i : Fin n) (y : Coord n) (h : DifferentiableAt ℂ f y) :
    HasDerivAt (fun u => f (reset i y u)) (fderiv ℂ f y (axis i)) (y i) := by
  have e : HasFDerivAt f (fderiv ℂ f y) (reset i y (y i)) := by
    rw [reset_self]
    exact h.hasFDerivAt
  exact e.comp_hasDerivAt _ (reset_deriv _ _ _)

lemma reset_const [CompleteSpace F] (i : Fin n) (hf : AnalyticAt ℂ f p)
    (h : ∀ᶠ y in 𝓝 p, fderiv ℂ f y (axis i) = 0) :
    ∀ᶠ y in 𝓝 p, f (reset i y (p i)) = f y := by
  have a := (reset_analytic i (p,p i)).continuousAt
  have he : ∀ᶠ z : Coord n × ℂ in 𝓝 (p,p i),
      AnalyticAt ℂ f (reset i z.1 z.2) ∧ fderiv ℂ f (reset i z.1 z.2) (axis i) = 0 :=
    a.eventually (p := fun y => AnalyticAt ℂ f y ∧ fderiv ℂ f y (axis i) = 0) (by simpa using hf.eventually_analyticAt.and h)
  rw [nhds_prod_eq] at he
  obtain ⟨S,hS,T,hT,hST⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  filter_upwards [hS, (continuous_apply i).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (p i) hr)] with y hy hy'
  have H (u) (hu : u ∈ Metric.ball (p i) r) :
      HasDerivAt (fun z => f (reset i y z)) 0 u := by
    have b : AnalyticAt ℂ f (reset i y u) ∧ fderiv ℂ f (reset i y u) (axis i) = 0 :=
      hST (show (y,u) ∈ S ×ˢ T from ⟨hy,ht hu⟩)
    rw [← b.2]
    exact b.1.differentiableAt.hasFDerivAt.comp_hasDerivAt u (reset_deriv _ _ _)
  simpa only [reset_self] using Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (f := fun z => f (reset i y z)) (convex_ball (p i) r).isPreconnected
    (fun u hu => (H u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (H u hu).deriv) (Metric.mem_ball_self hr) hy'

lemma freeze_const [CompleteSpace F] (s : Finset (Fin n)) (hf : AnalyticAt ℂ f p)
    (h : ∀ i ∈ s, ∀ᶠ y in 𝓝 p, fderiv ℂ f y (axis i) = 0) :
    ∀ᶠ y in 𝓝 p, f (freeze s p y) = f y := by
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun y => congrArg f (funext fun i => by simp [freeze])
  | @insert i s hi ih =>
    have ht : Tendsto (freeze s p) (𝓝 p) (𝓝 p) := by
      simpa using (freeze_analytic s p p).continuousAt.tendsto
    filter_upwards [ht.eventually (reset_const i hf (h i (by simp))),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))] with y e a
    have he : freeze (insert i s) p y = reset i (freeze s p y) (p i) := by
      funext j
      rw [reset_val]
      by_cases hj : j = i <;> simp [freeze,hj]
    rw [he,e,a]

abbrev Mat (r : ℕ) := Coord r →L[ℂ] Coord r

lemma projAn (i : Fin n) (p : Coord n) : AnalyticAt ℂ (fun y : Coord n => y i) p :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _

lemma solve_column (tr : Transport) (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s)
    (A : Coord n → Mat r) (hA : AnalyticAt ℂ A p)
    (h : ∀ᶠ y in 𝓝 p, A (freeze s p y) = A y) (v : Coord r) :
    ∃ u : Coord n → Coord r, AnalyticAt ℂ u p ∧ u p = v ∧
      ∀ᶠ y in 𝓝 p, fderiv ℂ u y (axis j) = A y (u y) ∧
        ∀ i ∈ s, fderiv ℂ u y (axis i) = 0 := by
  have a : AnalyticAt ℂ (fun z : Coord n × ℂ => A (reset j z.1 z.2)) (p,p j) :=
    AnalyticAt.comp (f := fun z : Coord n × ℂ => reset j z.1 z.2) (by simpa using hA) (reset_analytic j _)
  obtain ⟨g,ag,ig,dg⟩ := tr n r p (p j) _ (fun _ => v) a analyticAt_const
  let S := insert j s
  let b := fun y : Coord n => (freeze S p y,y j)
  have bp : b p = (p,p j) := by simp [b]
  have ab : AnalyticAt ℂ b p := (freeze_analytic S p p).prod (projAn j p)
  let u := g ∘ b
  have au : AnalyticAt ℂ u p := AnalyticAt.comp (by rw [bp]; exact ag) ab
  refine ⟨u,au,by simp only [u,Function.comp_apply,bp]; exact ig.self_of_nhds,?_⟩
  have ht : Tendsto b (𝓝 p) (𝓝 (p,p j)) := bp ▸ ab.continuousAt.tendsto
  filter_upwards [h,ht.eventually dg,au.eventually_analyticAt] with y hy hd hu
  have fix (i) (hi : i ∈ S) (z) : freeze S p (reset i y z) = freeze S p y := by
    ext k
    simp only [freeze,reset_val]
    by_cases hk : k = i
    · subst k; simp [hi]
    · simp [hk]
  constructor
  · have eq : (fun z => u (reset j y z)) = (fun z => g (freeze S p y,z)) := by
      ext z
      simp [u,b,fix j (show j ∈ S by simp [S]),reset_val]
    have eq' : reset j (freeze S p y) (y j) = freeze s p y := by
      ext k
      rw [reset_val]
      by_cases hk : k = j <;> simp [hk,S,freeze,hj]
    have e := axis_deriv j y hu.differentiableAt
    rw [eq] at e
    change HasDerivAt (fun z => g (freeze S p y,z))
      (A (reset j (freeze S p y) (y j)) (u y)) (y j) at hd
    rw [eq',hy] at hd
    exact e.unique hd
  · intro i hi
    have eq : (fun z => u (reset i y z)) = (fun _ : ℂ => u y) := by
      funext z
      have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [u,b,fix i (show i ∈ S from Finset.mem_insert_of_mem hi),reset_val,ne]
    have e := axis_deriv i y hu.differentiableAt
    rw [eq] at e
    exact e.unique (hasDerivAt_const _ _)

def columns (u : Fin r → Coord r) : Mat r :=
  ∑ i, (ContinuousLinearMap.smulRightL ℂ (Coord r) (Coord r)
    (ContinuousLinearMap.proj i)) (u i)

lemma columns_apply (u : Fin r → Coord r) (v : Coord r) :
    columns u v = ∑ i, v i • u i := by
  rw [columns,_root_.sum_apply]
  rfl

lemma columns_axis : columns (fun i : Fin r => axis i) = 1 := by
  ext v k
  simp [columns_apply,axis,Finset.sum_apply,Pi.single_apply]

lemma columns_an {u : Fin r → Coord n → Coord r} (hu : ∀ i, AnalyticAt ℂ (u i) p) :
    AnalyticAt ℂ (fun y => columns (fun i => u i y)) p := by
  let L (i : Fin r) := ContinuousLinearMap.smulRightL ℂ (Coord r) (Coord r)
    (ContinuousLinearMap.proj i)
  exact Finset.analyticAt_fun_sum (f := fun i y => L i (u i y)) Finset.univ
    (fun i _ => ((L i).analyticAt _).comp (hu i))

lemma gauge_solution (tr : Transport) (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s)
    (A : Coord n → Mat r) (hA : AnalyticAt ℂ A p)
    (h : ∀ᶠ y in 𝓝 p, A (freeze s p y) = A y) :
    ∃ u : Fin r → Coord n → Coord r,
      ∀ᶠ y in 𝓝 p, IsUnit (columns (fun k => u k y)) ∧
        ∀ k, AnalyticAt ℂ (u k) y ∧ fderiv ℂ (u k) y (axis j) = A y (u k y) ∧
        ∀ i ∈ s, fderiv ℂ (u k) y (axis i) = 0 := by
  choose u hu e hd using fun k : Fin r => solve_column tr s j hj A hA h (axis k)
  refine ⟨u,?_⟩
  apply Eventually.and
  · exact (columns_an hu).continuousAt.eventually (Units.isOpen.eventually_mem
      (by simp [e,columns_axis]))
  · exact eventually_all.mpr fun k => (hu k).eventually_analyticAt.and (hd k)

lemma inv_an {L : Coord n → Mat r} (h : AnalyticAt ℂ L p) (hu : IsUnit (L p)) :
    AnalyticAt ℂ (fun y => Ring.inverse (L y)) p :=
  (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := L) h

lemma apply_an {L : Coord n → Mat r} {v : Coord n → Coord r}
    (h : AnalyticAt ℂ L p) (hv : AnalyticAt ℂ v p) :
    AnalyticAt ℂ (fun y => L y (v y)) p :=
  ((ContinuousLinearMap.id ℂ (Mat r)).analyticAt_bilinear _).comp (h.prod hv)

lemma entry_deriv {u : Coord n → Coord r} (h : AnalyticAt ℂ u p) (k : Fin r) (i : Fin n) :
    fderiv ℂ (fun z => u z k) p (axis i) = fderiv ℂ u p (axis i) k := by
  let π := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) k
  have hd := π.hasFDerivAt.comp p h.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv (axis i)


open AnalyticD Spencer
variable {T : TopCat.{0}} {O : Functions T} {E : OModule O} {U V W : Opens T}

abbrev Tup (O : Functions T) (U : Opens T) (r : ℕ) := Fin r → Sec O.F U
abbrev ListSec (E : OModule O) (U : Opens T) (r : ℕ) := Fin r → Sec E.F U
def lin (E : OModule O) (b : ListSec E U r) : Tup O U r →ₗ[ℂ] Sec E.F U :=
  ∑ i, (E.mul.flip (b i)) ∘ₗ LinearMap.proj i

lemma lin_apply (b : ListSec E U r) (a : Tup O U r) :
    lin E b a = ∑ i, E.mul (a i) (b i) := by
  rw [lin,LinearMap.sum_apply]
  rfl

def basisOn (E : OModule O) (b : ListSec E U r) : Prop :=
  ∀ V (h : V ≤ U), Function.Bijective (lin E (fun i => restrict E.F h (b i)))

def mult (O : Functions T) (C : Fin r → Tup O U r) (v : Tup O U r) : Tup O U r :=
  fun j => ∑ i, O.mul (v i) (C i j)

lemma lin_mult (b : ListSec E U r) (C : Fin r → Tup O U r) (v : Tup O U r) :
    lin E (fun i => lin E b (C i)) v = lin E b (mult O C v) := by
  simp only [lin_apply,mult,map_sum,E.product,Module.End.mul_apply,LinearMap.sum_apply]
  exact Finset.sum_comm

lemma lin_deriv (c : Connection E) (b : ListSec E U r) (v : Tup O U r)
    (D : Operator O U) (h : VectorField D) :
    c.nabla D (lin E b v) =
      lin E b (fun i => D ⟨U,show U ≤ U from le_rfl⟩ (v i)) +
      lin E (fun i => c.nabla D (b i)) v := by
  simp only [lin_apply,map_sum,c.leibniz D _ h,Finset.sum_add_distrib]

def value (O : Functions T) (v : Tup O U r) (z : U) : Coord r :=
  fun i => O.ev U (v i) z

lemma val_mult (C : Fin r → Tup O U r) (v : Tup O U r) (z : U) :
    value O (mult O C v) z = columns (fun i => value O (C i) z) (value O v z) := by
  ext j
  simp only [value,mult,columns_apply,map_sum,Finset.sum_apply,O.product,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul]

lemma val_inj {a b : Tup O U r} (h : ∀ z, value O a z = value O b z) : a = b := by
  funext i
  apply O.faithful
  exact funext fun z => congrFun (h z) i

lemma val_zero {a : Tup O U r} (h : ∀ z, value O a z = 0) : a = 0 := by
  apply val_inj
  intro z
  rw [h z]
  ext i
  simp [value]

lemma lin_res (b : ListSec E U r) (v : Tup O U r) (h : V ≤ U) :
    restrict E.F h (lin E b v) =
      lin E (fun i => restrict E.F h (b i)) (fun i => restrict O.F h (v i)) := by
  simp only [lin_apply,map_sum,E.natural]

lemma basis_change (b : ListSec E U r) (hb : basisOn E b) (C : Fin r → Tup O U r)
    (hc : ∀ V (h : V ≤ U), Function.Bijective
      (mult O (fun i j => restrict O.F h (C i j)))) :
    basisOn E (fun i => lin E b (C i)) := by
  intro V h
  let R := fun i => restrict E.F h (b i)
  let D := fun i j => restrict O.F h (C i j)
  have e : ⇑(lin E (fun i => restrict E.F h (lin E b (C i)))) =
      ⇑(lin E R) ∘ mult O D := by
    funext v
    simp only [lin_res]
    exact lin_mult R D v
  rw [e]
  exact (hb V h).comp (hc V h)


variable {e : OpenPartialHomeomorph T (Coord n)}

def RepresentsVec (e : OpenPartialHomeomorph T (Coord n)) (O : Functions T)
    (U : Opens T) : Prop :=
  ∀ r (f : Coord n → Coord r), (∀ x : U, AnalyticAt ℂ f (e x.val)) →
    ∃ a : Tup O U r, ∀ x : U, value O a x = f (e x.val)

lemma mult_bijective (C : Fin r → Tup O U r) (L : Coord n → Mat r)
    (he : ∀ x : U, columns (fun i => value O (C i) x) = L (e x.val))
    (hl : ∀ x : U, AnalyticAt ℂ L (e x.val) ∧ IsUnit (L (e x.val)))
    (rep : RepresentsVec e O U)
    (exp : ∀ a : Tup O U r, ∃ f : Coord n → Coord r,
      ∀ x : U, AnalyticAt ℂ f (e x.val) ∧ value O a x = f (e x.val)) :
    Function.Bijective (mult O C) := by
  have left (x : U) (v : Coord r) :
      Ring.inverse (L (e x.val)) (L (e x.val) v) = v :=
    congrArg (fun a : Mat r => a v) (Ring.inverse_mul_cancel _ (hl x).2)
  constructor
  · intro a b h
    apply val_inj
    intro x
    have eq := congrArg (fun v => value O v x) h
    rw [val_mult,val_mult,he] at eq
    exact (left x _).symm.trans ((congrArg (fun v => Ring.inverse (L (e x.val)) v) eq).trans (left x _))
  · intro a
    obtain ⟨f,hf⟩ := exp a
    obtain ⟨b,hb⟩ := rep r (fun y => Ring.inverse (L y) (f y)) (fun x =>
      apply_an (inv_an (hl x).1 (hl x).2) (hf x).1)
    refine ⟨b,val_inj fun x => ?_⟩
    rw [val_mult,he,hb,(hf x).2]
    exact congrArg (fun a : Mat r => a (f (e x.val))) (Ring.mul_inverse_cancel _ (hl x).2)

lemma restrict_value (v : Tup O U r) (h : V ≤ U) (y : V) :
    value O (fun i => restrict O.F h (v i)) y = value O v ⟨y.val,h y.property⟩ :=
  funext fun i => O.natural h (v i) y

lemma change_parallel (c : Connection E) (D : Operator O U) (hd : VectorField D)
    (b : ListSec E U r) (a : Fin r → Tup O U r) (v : Tup O U r)
    (ha : ∀ i, c.nabla D (b i) = lin E b (a i))
    (hv : ∀ x : U, value O (fun i => D ⟨U,show U ≤ U from le_rfl⟩ (v i)) x =
       -columns (fun i => value O (a i) x) (value O v x)) :
    c.nabla D (lin E b v) = 0 := by
  rw [lin_deriv c b v D hd]
  simp only [ha]
  rw [lin_mult,← map_add]
  have h : (fun i => D ⟨U,show U ≤ U from le_rfl⟩ (v i)) + mult O a v = 0 := by
    apply val_zero
    intro x
    rw [show ∀ u w : Tup O U r, value O (u+w) x = value O u x + value O w x by
      intro u w; ext; simp [value],hv,val_mult,neg_add_cancel]
  rw [h,map_zero]

lemma lin_zero_deriv (c : Connection E) (D : Operator O U) (hd : VectorField D)
    (b : ListSec E U r) (v : Tup O U r) (hb : ∀ i, c.nabla D (b i) = 0) :
    c.nabla D (lin E b v) = lin E b (fun i => D ⟨U,show U ≤ U from le_rfl⟩ (v i)) := by
  rw [lin_deriv c b v D hd]
  simp [hb,lin_apply]


lemma val_matrix_an
    {g : Fin r → Coord n → Coord r} (ha : ∀ k, AnalyticAt ℂ (g k) p) :
    AnalyticAt ℂ (fun y => -columns (fun k => g k y)) p :=
  (columns_an ha).neg

lemma matrix_freeze (s : Finset (Fin n)) (a : Fin r → Coord n → Coord r)
    (ha : ∀ k, AnalyticAt ℂ (a k) p)
    (h : ∀ i ∈ s, ∀ k l, ∀ᶠ y in 𝓝 p, fderiv ℂ (fun z => a k z l) y (axis i) = 0) :
    ∀ᶠ y in 𝓝 p, -columns (fun k => a k (freeze s p y)) = -columns (fun k => a k y) := by
  have e (k l) := freeze_const s ((projAn l _).comp (ha k)) (fun i hi => h i hi k l)
  filter_upwards [eventually_all.mpr (fun k => eventually_all.mpr (e k))] with y hy
  exact congrArg (fun v => -columns v) (funext fun k => funext fun l => hy k l)

lemma nbhd_shrink (x : T) (hx : x ∈ U) (he : x ∈ e.source)
    {P : Coord n → Prop} (hp : ∀ᶠ y in 𝓝 (e x), P y) :
    ∃ V : Opens T, ∃ _h : V ≤ U, x ∈ V ∧ ∀ z : V, P (e z.val) := by
  obtain ⟨S,hs,ho,hx'⟩ := mem_nhds_iff.mp
    (inter_mem (U.isOpen.mem_nhds hx) ((e.continuousAt he).eventually hp))
  exact ⟨⟨S,ho⟩,fun _ h => (hs h).1,hx',fun z => (hs z.property).2⟩

lemma chart_eventually (h : (U : Set T) ⊆ e.source) (z : U) {P : Coord n → Prop}
    (hp : ∀ x : U, P (e x.val)) : ∀ᶠ y in 𝓝 (e z.val), P y := by
  have h₁ := e.map_source (h z.property)
  have h₂ : (U : Set T) ∈ 𝓝 (e.symm (e z.val)) := by
    rw [e.left_inv (h z.property)]
    exact U.isOpen.mem_nhds z.property
  filter_upwards [e.open_target.mem_nhds h₁,(e.continuousAt_symm h₁).preimage_mem_nhds h₂]
    with y hy hy'
  simpa only [e.right_inv hy] using hp ⟨e.symm y,hy'⟩


open Coordinates Internal
variable (a : Suitable O e) (h : U ≤ domain e)

include a h in
lemma rep_vec : RepresentsVec e O U := by
  intro d f hf
  choose b hb using fun i : Fin d => (a U h (fun y => f y i)).mpr
    (fun z => (projAn i _).comp (hf z))
  exact ⟨b,fun z => funext fun i => hb i z⟩

def vecExpr (e : OpenPartialHomeomorph T (Coord n)) (O : Functions T) (v : Tup O U r)
    (y : Coord n) : Coord r := fun i => expr e O (v i) y

include a h in
lemma vec_an (v : Tup O U r) (z : U) : AnalyticAt ℂ (vecExpr e O v) (e z.val) :=
  AnalyticAt.pi (f := fun i => expr e O (v i)) (fun i => exprAnalytic a h (v i) z)

include h in
lemma vec_val (v : Tup O U r) (z : U) : value O v z = vecExpr e O v (e z.val) :=
  funext fun i => (exprApply h (v i) z).symm

lemma field_eval (v : Tup O U r) (f : Coord n → Coord r)
    (hv : ∀ z : U, value O v z = f (e z.val)) (i : Fin n) (z : U)
    (hf : AnalyticAt ℂ f (e z.val)) :
    value O (fun k => field a i ⟨U,h⟩ (v k)) z = fderiv ℂ f (e z.val) (axis i) := by
  funext k
  have e' := exprLocal h z (v k) (fun y => f y k) (fun y => congrFun (hv y) k)
  exact (fieldVal a h i _ z).trans (by rw [e'.fderiv_eq,entry_deriv hf])

include a h in
lemma basis_transform (b : ListSec E U r) (hb : basisOn E b) (C : Fin r → Tup O U r)
    (u : Fin r → Coord n → Coord r)
    (ha : ∀ z : U, ∀ k, AnalyticAt ℂ (u k) (e z.val))
    (hu : ∀ z : U, IsUnit (columns (fun k => u k (e z.val))))
    (hv : ∀ k (z : U), value O (C k) z = u k (e z.val)) :
    basisOn E (fun i => lin E b (C i)) := by
  apply basis_change b hb C
  intro V j
  refine mult_bijective _ (fun y => columns (fun k => u k y)) ?_ ?_
    (rep_vec a (j.trans h)) ?_
  · intro z
    simp only [restrict_value,hv]
  · intro z
    exact ⟨columns_an (ha ⟨z.val,j z.property⟩),hu ⟨z.val,j z.property⟩⟩
  · intro v
    exact ⟨_,fun z => ⟨vec_an a (j.trans h) v z,vec_val (j.trans h) v z⟩⟩


lemma basisOn.shrink {b : ListSec E U r} (hb : basisOn E b) (j : V ≤ U) :
    basisOn E (fun k => restrict E.F j (b k)) := by
  intro W t
  simp only [res_res]
  exact hb W (t.trans j)

lemma basisOn.bij {b : ListSec E U r} (hb : basisOn E b) :
    Function.Bijective (lin E b) := by
  simpa only [res_id] using hb U (le_refl U)

def dir (i : Fin n) : Operator O U := cut h (field a i)

lemma vec (i : Fin n) : VectorField (dir a h i) :=
  ((chart a).sub h).field i

variable {c : Connection E}
def Killed (c : Connection E) (s : Finset (Fin n)) (b : ListSec E U r) : Prop :=
  ∀ i ∈ s, ∀ k, c.nabla (dir a h i) (b k) = 0

lemma killed_shrink {s : Finset (Fin n)} {b : ListSec E U r} (hb : Killed a h c s b)
    (j : V ≤ U) : Killed a (j.trans h) c s (fun k => restrict E.F j (b k)) := by
  intro i hi k
  exact (c.natural j _ (vec a h i) (b k)).symm.trans (by rw [hb i hi,map_zero])

lemma connection_coeff_const (flat : Flat c) (s : Finset (Fin n)) (j : Fin n)
    (b : ListSec E U r) (hb : basisOn E b) (hk : Killed a h c s b)
    (A : Fin r → Tup O U r) (ha : ∀ k, c.nabla (dir a h j) (b k) = lin E b (A k))
    (i : Fin n) (hi : i ∈ s) (k l : Fin r) :
    field a i ⟨U,h⟩ (A k l) = 0 := by
  have eq : c.nabla (dir a h i) * c.nabla (dir a h j) =
      c.nabla (dir a h j) * c.nabla (dir a h i) :=
    congrArg Prod.snd (HolExtension.pairComm c flat ((chart a).sub h) i j).eq
  have et := DFunLike.congr_fun eq (b k)
  rw [Module.End.mul_apply,Module.End.mul_apply,hk i hi,ha,map_zero,
    lin_zero_deriv c _ (vec a h i) b _ (hk i hi)] at et
  exact congrFun (hb.bij.1 (et.trans (map_zero _).symm)) l

lemma fixed_coeff (v : Tup O U r) (i : Fin n) (he : ∀ l, field a i ⟨U,h⟩ (v l) = 0)
    (z : U) (l : Fin r) :
    ∀ᶠ y in 𝓝 (e z.val), fderiv ℂ (fun w => vecExpr e O v w l) y (axis i) = 0 := by
  apply chart_eventually h z
  intro x
  change fderiv ℂ (expr e O (v l)) _ _ = _
  rw [← fieldVal a h,he,map_zero]
  rfl


lemma step (tr : Transport) (flat : Flat c) (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s)
    (b : ListSec E U r) (hb : basisOn E b) (hk : Killed a h c s b) (x : U) :
    ∃ V : Opens T, x.val ∈ V ∧ ∃ g : V ≤ domain e, ∃ d : ListSec E V r,
      basisOn E d ∧ Killed a g c (insert j s) d := by
  choose A ha using fun k => hb.bij.2 (c.nabla (dir a h j) (b k))
  let B := fun k => vecExpr e O (A k)
  have an : ∀ k, AnalyticAt ℂ (B k) (e x.val) := fun k => vec_an a h _ x
  have eq := matrix_freeze s B an (fun i hi k =>
    fixed_coeff a h (A k) i (connection_coeff_const a h flat s j b hb hk A
      (fun k => (ha k).symm) i hi k) x)
  let L := fun y => -columns (fun k => B k y)
  obtain ⟨u,hu⟩ := gauge_solution tr s j hj L (val_matrix_an an) eq
  obtain ⟨V,m,hx,hv⟩ := nbhd_shrink x.val x.property (h x.property) hu
  let g := m.trans h
  let d := fun k => restrict E.F m (b k)
  let D := fun k l => restrict O.F m (A k l)
  choose C hC using fun k => rep_vec a g r (u k) (fun z => ((hv z).2 k).1)
  refine ⟨V,hx,g,fun k => lin E d (C k),basis_transform a g d (hb.shrink m) C u
    (fun z k => ((hv z).2 k).1) (fun z => (hv z).1) hC,?_⟩
  intro i hi k
  rcases Finset.mem_insert.mp hi with rfl | hi
  · have hd (l) : c.nabla (dir a g i) (d l) = lin E d (D l) := by
      exact (c.natural m _ (vec a h i) (b l)).symm.trans (by rw [← ha,lin_res])
    apply change_parallel c _ (vec a g i) d D _ hd
    intro z
    have val (l) : value O (D l) z = B l (e z.val) :=
      (restrict_value (A l) m z).trans (vec_val h _ ⟨z.val,m z.property⟩)
    change value O (fun l => field a i ⟨V,g⟩ (C k l)) z = _
    rw [field_eval a g _ _ (hC k) i z ((hv z).2 k).1,((hv z).2 k).2.1,hC]
    simp only [val,L,_root_.neg_apply]
  · rw [lin_zero_deriv c _ (vec a g i) d _ (killed_shrink a h hk m i hi)]
    have he : (fun l => field a i ⟨V,g⟩ (C k l)) = 0 := by
      apply val_zero
      intro z
      rw [field_eval a g _ _ (hC k) i z ((hv z).2 k).1,((hv z).2 k).2.2 i hi]
    exact (congrArg (lin E d) he).trans (map_zero _)

include a h in
lemma all_directions (tr : Transport) (flat : Flat c)
    (b : ListSec E U r) (hb : basisOn E b) (x : U) (s : Finset (Fin n)) :
    ∃ V : Opens T, x.val ∈ V ∧ ∃ g : V ≤ domain e, ∃ d : ListSec E V r,
      basisOn E d ∧ Killed a g c s d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,x.property,h,b,hb,by simp [Killed]⟩
  | @insert j s hj ih =>
    obtain ⟨V,hx,g,d,hd,he⟩ := ih
    exact step a g tr flat s j hj d hd he ⟨x.val,hx⟩

lemma all_parallel (b : ListSec E U r) (hb : Killed a h c Finset.univ b) (k : Fin r) :
    Parallel c U (b k) := by
  intro V j P hp
  have t := ((chart a).sub (j.trans h))
  let f := fun i => Hol.ev O P (restrict O.F (j.trans h) (coordinate a i))
  let Q := fun i => times O (f i) * dir a (j.trans h) i
  have e : P = ∑ i, Q i := HolExtension.vecExpand c t hp
  have sum := (HolExtension.vecSum c Finset.univ Q
    (fun i => vectorScale (t.field i) (f i))).2
  have eq : c.nabla P = ∑ i, c.nabla (Q i) := by
    rw [e]
    simpa only [HolExtension.deriv,Prod.snd_sum] using congrArg Prod.snd sum
  rw [eq,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  unfold Q
  rw [c.scalar _ _ (vec a (j.trans h) i),Module.End.mul_apply,
    killed_shrink a h hb j i (Finset.mem_univ _) k,map_zero]

end Gauge


open AnalyticD Spencer
open Spencer.Coordinates in
theorem frames : Frames := by
  intro X _ hs B O ho E hb c hf x
  obtain ⟨n,e,he,hx⟩ := localAtlas hs ho x
  let a := suitableOfAdapted ho e he
  obtain ⟨U,hu,r,b,hb⟩ := hb x
  have basis : Gauge.basisOn E b := by
    intro V j
    rw [show ⇑(Gauge.lin E (fun i => restrict E.F j (b i))) = _ from
      funext (Gauge.lin_apply _)]
    exact hb V j
  let V := U ⊓ domain e
  let j : V ≤ U := inf_le_left
  let g : V ≤ domain e := inf_le_right
  obtain ⟨W,hw,l,d,hd,hk⟩ := Gauge.all_directions a g transport hf _ (basis.shrink j)
    ⟨x,hu,hx⟩ Finset.univ
  refine ⟨W,hw,r,d,Gauge.all_parallel a l d hk,?_⟩
  intro Y m
  have v := hd Y m
  rw [show ⇑(Gauge.lin E (fun i => restrict E.F m (d i))) = _ from
    funext (Gauge.lin_apply _)] at v
  exact v

open AnalyticD Spencer SpencerHomComparison
namespace Scalar
open Internal Classical
variable {n q : ℕ} {T : TopCat.{0}} {O : Functions T} {U V W : Opens T}
  {e : OpenPartialHomeomorph T (Coord n)} {S : Hol.Data O}

abbrev Idx (n q : ℕ) := Fin q ↪o Fin n

def basis (i : Idx n q) : Fin q → Coord n := fun j => axis (i j)

def minor (i : Idx n q) : Form (Coord n) q := by
  let A := SpencerHolTerms.Coordinates.minor (K := ℂ) i
  have h : Continuous (fun x => A x) := by
    simp only [A,SpencerHolTerms.Coordinates.minor_det,Matrix.det_apply',Matrix.of_apply]
    fun_prop
  exact ⟨⟨A.toMultilinearMap,h⟩,A.map_eq_zero_of_eq'⟩

lemma minor_eval (i j : Idx n q) : minor i (basis j) = if j = i then 1 else 0 := by
  simpa only [Pi.basisFun_apply] using!
    SpencerHolTerms.Coordinates.minor_basis (K := ℂ) i j

lemma form_ext {a b : Form (Coord n) q} (h : ∀ i, a (basis i) = b (basis i)) : a = b := by
  ext v
  change a.toAlternatingMap v = b.toAlternatingMap v
  rw [SpencerHolTerms.Coordinates.reconstruct,SpencerHolTerms.Coordinates.reconstruct b.toAlternatingMap]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.basisFun_apply]
  exact congrArg (_ * ·) (h i)

def assemble (c : Idx n q → Coord n → ℂ) (y : Coord n) : Form (Coord n) q :=
  ∑ i, c i y • minor i

lemma assembled (c : Idx n q → Coord n → ℂ) (y : Coord n) (i : Idx n q) :
    assemble c y (basis i) = c i y := by
  simp [assemble,ContinuousAlternatingMap.sum_apply,minor_eval]

lemma assemble_an {c : Idx n q → Coord n → ℂ} {x : Coord n}
    (h : ∀ i, AnalyticAt ℂ (c i) x) : AnalyticAt ℂ (assemble c) x :=
  Finset.analyticAt_fun_sum (f := fun i y => c i y • minor i) _
    (fun i _ => (h i).smul analyticAt_const)

def omitIdx (i : Idx n (q+1)) (j : Fin (q+1)) : Idx n q := j.succAboveOrderEmb.trans i

lemma eval_an {f : Coord n → Form (Coord n) q} {x : Coord n}
    (h : AnalyticAt ℂ f x) (i : Idx n q) :
    AnalyticAt ℂ (fun y => f y (basis i)) x :=
  ((ContinuousAlternatingMap.apply ℂ (Coord n) ℂ (basis i)).analyticAt _).comp h


abbrev Cochains (S : Hol.Data O) (q : ℕ) (U : Opens T) :=
  maps (S.term q) (structureSheaf O) U

variable (a : Suitable O e) (h : U ≤ domain e)

def generator (S : Hol.Data O) (i : Idx n q) : Sec (S.term q).F U :=
  S.w (fun k => Gauge.dir a h (i k))

def coeff (f : Cochains S q U) (i : Idx n q) : Sec O.F U :=
  f.val ⟨U,show U ≤ U from le_rfl⟩ (generator a h S i)

def interpret (f : Cochains S q U) : Coord n → Form (Coord n) q :=
  assemble fun i => expr e O (coeff a h f i)

lemma interpret_an (f : Cochains S q U) (z : U) :
    AnalyticAt ℂ (interpret a h f) (e z.val) :=
  assemble_an (fun i => exprAnalytic a h (coeff a h f i) z)

lemma coeff_res (l : Hol.Laws S) (f : Cochains S q U) (j : V ≤ U) (i : Idx n q) :
    restrict O.F j (coeff a h f i) =
      coeff a (j.trans h) (restrictMap (S.term q) (structureSheaf O) j f) i := by
  have d := (f.property U le_rfl (generator a h S i)).1 V j
  have k : restrict (S.term q).F j (generator a h S i) = generator a (j.trans h) S i :=
    l.natural j _ (fun k => Gauge.vec a h (i k))
  rw [k] at d
  exact d

def diff (l : Hol.Laws S) (f : Cochains S q U) : Cochains S (q+1) U :=
  (pre (structureSheaf O) l q).hom.app (op U) f

lemma coeff_diff (l : Hol.Laws S) (f : Cochains S q U) (i : Idx n (q+1)) :
    coeff a h (diff l f) i =
      ∑ k, (-1 : ℤ)^k.val • field a (i k) ⟨U,h⟩ (coeff a h f (omitIdx i k)) := by
  let v := fun k => Gauge.dir a h (i k)
  have hv : ∀ k, VectorField (v k) := fun k => Gauge.vec a h (i k)
  have hc (k m) : Commute (v k) (v m) :=
    HolExtension.commuteFrame ((chart a).sub h) (i k) (i m)
  change f.val ⟨U,show U ≤ U from le_rfl⟩ (S.d q U (S.w v)) = _
  rw [l.formula _ hv,Hol.bracketVanish l _ hv hc,add_zero,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul,(f.property U le_rfl _).2 (v k) (vectorD (hv k)),
    structure_act (vectorD (hv k))]
  rfl


lemma de_rham (l : Hol.Laws S) (f : Cochains S q U) (z : U) :
    extDeriv (interpret a h f) (e z.val) = interpret a h (diff l f) (e z.val) := by
  apply form_ext
  intro i
  rw [extDeriv_apply (interpret_an a h f z).differentiableAt]
  conv => rhs; rw [interpret,assembled,exprApply h]
  rw [coeff_diff,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have eq : (fun y => interpret a h f y (k.removeNth (basis i))) =
      expr e O (coeff a h f (omitIdx i k)) := funext fun y =>
    assembled (fun j => expr e O (coeff a h f j)) y (omitIdx i k)
  rw [eq,map_zsmul,Pi.smul_apply,fieldVal]
  rfl

def Free (S : Hol.Data O) (n : ℕ) : Prop :=
  ∀ {U : Opens T} (b : Fin n → Operator O U), SpencerHolTerms.Frame O b →
    ∀ V (j : V ≤ U) q (s : Sec (S.term q).F V), ∃! c : Idx n q → Operator O V,
      (∀ i, DifferentialOperator (c i)) ∧
      s = ∑ i, (S.term q).act (c i) (S.w (fun k => cut j (b (i k))))

lemma free_generators (l : Hol.Laws S) (hl : Free S n) (q : ℕ) :
    FreeOn (S.term q) (fun i : Idx n q => generator a h S i) := by
  intro V j s
  have e (i : Idx n q) : restrict (S.term q).F j (generator a h S i) =
      generator a (j.trans h) S i := l.natural j _ (fun k => Gauge.vec a h (i k))
  simp only [e]
  exact hl (field a) (Hol.chartFrame (chart a)) V (j.trans h) q s

lemma coeff_inj (l : Hol.Laws S) (hl : Free S n) {f g : Cochains S q U}
    (he : ∀ i, coeff a h f i = coeff a h g i) : f = g := by
  apply Subtype.ext
  funext W
  apply LinearMap.ext
  intro t
  obtain ⟨c,⟨hc,rfl⟩,_⟩ := free_generators a h l hl q W.val W.property t
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(f.property _ W.property _).2 _ (hc i),(g.property _ W.property _).2 _ (hc i),
    ← (f.property U le_rfl _).1 W.val W.property,← (g.property U le_rfl _).1 W.val W.property]
  exact congrArg (fun v => (structureSheaf O).act (c i)
    (restrict O.F W.property v)) (he i)


lemma coeff_surj (l : Hol.Laws S) (hl : Free S n) (c : Idx n q → Sec O.F U) :
    ∃ f : Cochains S q U, ∀ i, coeff a h f i = c i := by
  obtain ⟨u,hu,he⟩ := (free_generators a h l hl q).extend
    (B := structureSheaf O) (Internal.operators O) c
  refine ⟨⟨u,hu⟩,fun i => ?_⟩
  have sel (M : DModule O) (b : Idx n q → Sec M.F U) :
      (∑ j, M.act (times O (if j = i then O.one U else 0))
        (restrict M.F (le_refl U) (b j))) = b i := by
    simp only [res_id,M.functions]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,M.unit]; rfl
    · intro j _ hj
      rw [ite_eq_right hj,map_zero]; rfl
    · simp
  have t := he U le_rfl (fun j => times O (if j = i then O.one U else 0)) (fun j => timesD _)
  rw [sel,sel] at t
  exact t

lemma realize (l : Hol.Laws S) (hl : Free S n)
    (f : Coord n → Form (Coord n) q) (hf : ∀ z : U, AnalyticAt ℂ f (e z.val)) :
    ∃ u : Cochains S q U, ∀ z : U, interpret a h u (e z.val) = f (e z.val) := by
  choose c hc using fun i => (a U h (fun y => f y (basis i))).mpr (fun z => eval_an (hf z) i)
  obtain ⟨u,hu⟩ := coeff_surj a h l hl c
  refine ⟨u,fun z => form_ext fun i => ?_⟩
  rw [interpret,assembled,hu,exprApply h,hc]

lemma interpret_inj (l : Hol.Laws S) (hl : Free S n) {f g : Cochains S q U}
    (he : ∀ z : U, interpret a h f (e z.val) = interpret a h g (e z.val)) : f = g := by
  apply coeff_inj a h l hl
  intro i
  apply O.faithful
  funext z
  have t := DFunLike.congr_fun (he z) (basis i)
  simp only [interpret,assembled,exprApply h] at t
  exact t

lemma interpret_res (l : Hol.Laws S) (f : Cochains S q U) (j : V ≤ U) (z : V) :
    interpret a (j.trans h) (restrictMap _ _ j f) (e z.val) = interpret a h f (e z.val) := by
  apply form_ext
  intro i
  simp only [interpret,assembled,← coeff_res a h l,exprApply (j.trans h),O.natural]
  exact (exprApply h (coeff a h f i) ⟨z.val,j z.property⟩).symm

lemma interpret_zero (z : U) :
    interpret a h (0 : Cochains S q U) (e z.val) = 0 := by
  apply form_ext
  intro i
  rw [interpret,assembled,exprApply h]
  change O.ev U 0 z = 0
  rw [map_zero]
  rfl


include a h in
lemma primitive (l : Hol.Laws S) (hl : Free S n) (f : Cochains S (q+1) U)
    (hf : diff l f = 0) (x : U) :
    ∃ V : Opens T, ∃ j : V ≤ U, x.val ∈ V ∧ ∃ u : Cochains S q V,
      diff l u = restrictMap _ _ j f := by
  have closed : ∀ᶠ y in 𝓝 (e x.val), extDeriv (interpret a h f) y = 0 := by
    apply Gauge.chart_eventually h x
    intro z
    rw [de_rham a h l f z,hf,interpret_zero]
  obtain ⟨v,hv,eq⟩ := poincarePositive _ (interpret_an a h f x) closed
  obtain ⟨V,j,hx,he⟩ := Gauge.nbhd_shrink x.val x.property (h x.property)
    (hv.eventually_analyticAt.and eq)
  obtain ⟨u,hu⟩ := realize a (j.trans h) l hl v (fun z => (he z).1)
  refine ⟨V,j,hx,u,interpret_inj a (j.trans h) l hl (fun z => ?_)⟩
  have e' : interpret a (j.trans h) u =ᶠ[𝓝 (e z.val)] v :=
    Gauge.chart_eventually (j.trans h) z hu
  rw [interpret_res a h l,← de_rham a (j.trans h) l]
  exact (congrArg ContinuousAlternatingMap.alternatizeUncurryFin
    (e'.fderiv_eq (𝕜 := ℂ))).trans (he z).2

def Atlas (O : Functions T) (n : ℕ) :=
  ∀ x : T, ∃ e : OpenPartialHomeomorph T (Coord n), Suitable O e ∧ x ∈ e.source

lemma positive (atlas : Atlas O n) (l : Hol.Laws S) (hl : Free S n)
    (i : ℤ) (hi : 0 < i) : (complex (structureSheaf O) l).ExactAt i := by
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, i = ↑(q+1 : ℕ) := ⟨i.toNat-1,by omega⟩
  apply (local_spencer_iff l q).mpr
  intro U f hf x hx
  obtain ⟨e,a,he⟩ := atlas x
  let V := U ⊓ domain e
  let j : V ≤ U := inf_le_left
  let t : V ≤ domain e := inf_le_right
  have hc : diff l (restrictMap (S.term (q+1)) (structureSheaf O) j f) = 0 := by
    have h' := natural (pre (structureSheaf O) l (q+1)) j f
    rw [hf,map_zero] at h'
    exact h'.symm
  obtain ⟨W,k,hw,u,hu⟩ := primitive a t l hl _ hc ⟨x,hx,he⟩
  exact ⟨W,k.trans j,hw,u,hu⟩

lemma resolution (atlas : Atlas O n) : ∃ S : Hol.Data O, Hol.Resolves S n ∧ Free S n := by
  have cov : SpencerHolTerms.Covered O n := by
    intro x
    obtain ⟨e,a,he⟩ := atlas x
    exact ⟨domain e,he,field a,Hol.chartFrame (chart a)⟩
  obtain ⟨M,w,d,aug,nat,alt,add,bal,formula,lin,res,ev,al,ar,sur,sq,z,expand⟩ :=
    SpencerHolTerms.exists_terms O n (Hol.closed O) cov
  let S : Hol.Data O := ⟨M,w,d,aug⟩
  have l : Hol.Laws S := ⟨nat,alt,add,bal,formula,lin,res,ev,al,ar,sur,sq,z⟩
  refine ⟨S,Hol.resolve l ?_,expand⟩
  intro x
  obtain ⟨e,a,he⟩ := atlas x
  refine ⟨domain e,he,field a,fun V j => ?_⟩
  have t := (chart a).sub j
  have hb : Hol.BasisOn S (fun i => cut j (field a i)) :=
    ⟨t.field,HolExtension.commuteFrame t,Spencer.Coordinates.frame t,
      expand _ (Hol.chartFrame (chart a)) V j⟩
  exact ⟨hb,Hol.graded l hb t.dual (Hol.chartEuler t)⟩

open AlgebraicGeometry Analytification GeoVolumeTwo.Differential
lemma adapted {X : Space} [Fact (good X)] {B : AnalyticFunctor} {O : Functions (An X)}
    (hn : SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B O) : Atlas O n := by
  intro z
  obtain ⟨e,a,hz⟩ := ComplexPoints.Analytic.adapted_cover B ho.1 ho.2.2.1 X n hn z
  exact ⟨e,suitableOfAdapted ho e a,hz⟩

lemma scalar_exact (X : Space) [Fact (good X)] (n : ℕ) (_ : SmoothVariety X)
    (hn : SmoothOfRelativeDimension n X.hom) (B : AnalyticFunctor) (O : Functions (An X))
    (ho : Holomorphic X B O) :
    ∃ S : Hol.Data O, ∃ h : Hol.Resolves S n,
      ∀ i : ℤ, 0 < i → (complex (structureSheaf O) h.1).ExactAt i := by
  obtain ⟨S,h,hl⟩ := resolution (adapted hn ho)
  exact ⟨S,h,positive (adapted hn ho) h.1 hl⟩

end Scalar

open AnalyticD Spencer SpencerHomComparison
namespace Sections
open Internal
variable {n r : ℕ} {T : TopCat.{0}} {O : Functions T} {U V W : Opens T}
  {M : DModule O} {F G : Sh T}

structure BasisOn (F : Sh T) (U : Opens T) (r : ℕ) where
  lin : Coord r →ₗ[ℂ] Sec F U
  inj : ∀ V (h : V ≤ U), (∃ x : T, x ∈ V) →
    Function.Injective (fun v => restrict F h (lin v))
  loc : ∀ V (h : V ≤ U) (s : Sec F V), ∀ x ∈ V,
    ∃ W, ∃ k : W ≤ V, x ∈ W ∧ ∃ v, restrict F (k.trans h) (lin v) = restrict F k s

lemma constant_iso {Y : TopCat.{0}} (G : Sh Y)
    (f : (Functor.const (Opens Y)ᵒᵖ).obj (ModuleCat.of ℂ (Coord r)) ⟶ G.obj)
    (inj : ∀ V : Opens Y, (∃ x : Y, x ∈ V) → Function.Injective (f.app (op V)))
    (sur : ∀ (V : Opens Y) (s : Sec G V), ∀ x ∈ V,
      ∃ W, ∃ k : W ≤ V, x ∈ W ∧ ∃ v, f.app (op W) v = restrict G k s) :
    Nonempty (G ≅ (constantSheaf (Opens.grothendieckTopology Y) Vec).obj
      (ModuleCat.of ℂ (Coord r))) := by
  let J := Opens.grothendieckTopology Y
  have e : J.W f := by
    rw [J.W_iff_isLocallyBijective]
    constructor
    · constructor
      rintro ⟨V⟩ x y he z hz
      have eq := inj V ⟨z,hz⟩ he
      subst y
      exact ⟨V,𝟙 _,rfl,hz⟩
    · constructor
      intro V s x hx
      obtain ⟨W,k,hw,v,he⟩ := sur V s x hx
      exact ⟨W,homOfLE k,⟨v,he⟩,hw⟩
  have := (J.W_iff f).mp e
  exact ⟨(asIso ((sheafificationAdjunction J Vec).counit.app G)).symm ≪≫
    (asIso ((presheafToSheaf J Vec).map f)).symm⟩

def inclusion (U : Opens T) : TopCat.of U ⟶ T :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

lemma inclusion_open (U : Opens T) : IsOpenEmbedding (inclusion U) :=
  U.isOpen.isOpenEmbedding_subtypeVal

abbrev image (V : Opens (TopCat.of U)) := (inclusion_open U).isOpenMap.functor.obj V
lemma image_le (V : Opens (TopCat.of U)) : image V ≤ U := by
  rintro x ⟨z,_,rfl⟩
  exact z.property

lemma basis_iso (b : BasisOn F U r) :
    Nonempty ((TopCat.Sheaf.pullback Vec (inclusion U)).obj F ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) Vec).obj
        (ModuleCat.of ℂ (Coord r))) := by
  let Y := TopCat.of U
  let G : Sh Y := ((inclusion_open U).sheafPullback Vec).obj F
  let f : (Functor.const (Opens Y)ᵒᵖ).obj (ModuleCat.of ℂ (Coord r)) ⟶ G.obj := {
    app V := ModuleCat.ofHom ((restrict F (image_le V.unop)).hom.comp b.lin)
    naturality := by
      intro V W k
      apply ConcreteCategory.hom_ext
      intro x
      exact (res_res F (image_le V.unop) (leOfHom
        ((inclusion_open U).isOpenMap.functor.map k.unop)) (b.lin x)).symm }
  suffices Nonempty (G ≅ (constantSheaf (Opens.grothendieckTopology Y) Vec).obj
      (ModuleCat.of ℂ (Coord r))) by
    exact ⟨((inclusion_open U).sheafPullbackIso Vec).app F ≪≫ this.some⟩
  apply constant_iso G f
  · rintro V ⟨x,hx⟩
    exact b.inj _ (image_le V) ⟨_,x,hx,rfl⟩
  · intro V s x hx
    obtain ⟨W,k,hw,v,e⟩ := b.loc _ (image_le V) s (inclusion U x) ⟨x,hx,rfl⟩
    let Z := V ⊓ (Opens.map (inclusion U)).obj W
    have i : image Z ≤ W := by
      rintro y ⟨z,hz,rfl⟩
      exact hz.2
    refine ⟨Z,inf_le_left,⟨hx,hw⟩,v,?_⟩
    have t := congrArg (restrict F i) e
    rw [res_res,res_res] at t
    exact t

lemma constant_patch {r : ℕ} (f : Fin r → U → ℂ) (hf : ∀ i, IsLocallyConstant (f i))
    (x : U) : ∃ V : Opens T, ∃ k : V ≤ U, x.val ∈ V ∧
      ∀ (i : Fin r) (y : V), f i ⟨y.val,k y.property⟩ = f i x := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ i, f i y = f i x :=
    Filter.eventually_all.mpr fun i => (hf i).eventually_eq x
  obtain ⟨S,hS,oS,hx⟩ := mem_nhds_iff.mp ev
  let V : Opens T := ⟨Subtype.val '' S,U.isOpen.isOpenMap_subtype_val S oS⟩
  have k : V ≤ U := by rintro _ ⟨z,_,rfl⟩; exact z.property
  refine ⟨V,k,⟨x,hx,rfl⟩,?_⟩
  rintro i ⟨_,z,hz,rfl⟩
  exact hS hz i


/-- Locally constant coordinates give a local basis of sections over the constant sheaf. -/
lemma of_coords (b : Fin r → Sec F U)
    (p : ∀ V : Opens T, V ≤ U → Fin r → Sec F V →ₗ[ℂ] (V → ℂ))
    (lc : ∀ V h i s, IsLocallyConstant (p V h i s))
    (nat : ∀ V (h : V ≤ U) W (k : W ≤ V) i s (z : W),
      p W (k.trans h) i (restrict F k s) z = p V h i s ⟨z.val,k z.property⟩)
    (sep : ∀ V h s t, (∀ i, p V h i s = p V h i t) → s = t)
    (delta : ∀ i j (z : U), p U le_rfl i (b j) z = if i = j then 1 else 0) :
    ∃ B : BasisOn F U r, ∀ v, B.lin v = ∑ i, v i • b i := by
  let lin : Coord r →ₗ[ℂ] Sec F U :=
    { toFun := fun v => ∑ i, v i • b i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have coord (V : Opens T) (h : V ≤ U) (i : Fin r) (v : Coord r) (z : V) :
      p V h i (restrict F h (lin v)) z = v i := by
    rw [nat U le_rfl V h]
    change p U _ i (∑ j, v j • b j) _ = v i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, delta]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  refine ⟨⟨lin,?_,?_⟩,fun _ => rfl⟩
  · rintro V h ⟨x,hx⟩ v w he
    funext i
    exact (coord V h i v ⟨x,hx⟩).symm.trans
      ((congrFun (congrArg (p V h i) he) ⟨x,hx⟩).trans (coord V h i w ⟨x,hx⟩))
  · intro V h s x hx
    let v : Coord r := fun i => p V h i s ⟨x,hx⟩
    obtain ⟨W,k,hw,hv⟩ := constant_patch (fun i => p V h i s) (fun i => lc V h i s) ⟨x,hx⟩
    refine ⟨W,k,hw,v,sep W (k.trans h) _ _ ?_⟩
    intro i
    funext z
    rw [coord, nat V h W k]
    exact (hv i z).symm

/-- Local representatives glue since the functional determines its representative uniquely. -/
lemma glue_func (e : ∀ V, Sec G V →ₗ[ℂ] Func F V) (inj : ∀ V, Function.Injective (e V))
    (nat : ∀ V (s : Sec G V) W (k : W ≤ V) Z (j : Z ≤ W),
      e W (restrict G k s) ⟨Z,j⟩ = e V s ⟨Z,j.trans k⟩)
    (f : Func F U) (loc : ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
      ∃ s, ∀ W (k : W ≤ V), e V s ⟨W,k⟩ = f ⟨W,k.trans h⟩)
    (hf : Functional F U f) (he : ∀ V s, Functional F V (e V s)) : f ∈ Set.range (e U) := by
  choose V h hx s hs using fun x : U => loc x.val x.property
  have cov : U ≤ iSup V := fun x hx' => Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  have hc : TopCat.Presheaf.IsCompatible G.obj V s := by
    intro i j
    apply inj (V i ⊓ V j)
    change e _ (restrict G inf_le_left (s i)) = e _ (restrict G inf_le_right (s j))
    funext W
    exact (nat _ _ _ inf_le_left _ W.property).trans <|
      (hs i _ (W.property.trans inf_le_left)).trans <|
      ((nat _ _ _ inf_le_right _ W.property).trans (hs j _ (W.property.trans inf_le_right))).symm
  obtain ⟨t,ht⟩ := (G.existsUnique_gluing' V U (fun i => homOfLE (h i)) cov s hc).exists
  refine ⟨t,?_⟩
  funext W
  apply LinearMap.ext
  intro a
  funext x
  let i : U := ⟨x.val,W.property x.property⟩
  let Z := W.val ⊓ V i
  have k : Z ≤ W.val := inf_le_left
  have j : Z ≤ V i := inf_le_right
  let z : Z := ⟨x.val,x.property,hx i⟩
  have hz := nat U t _ (h i) Z j
  rw [show restrict G (h i) t = s i from ht i,hs] at hz
  exact ((he U t _ W.property a).2 Z k z).symm.trans <|
    (congrArg (fun l : Sec F Z →ₗ[ℂ] (Z → ℂ) => l (restrict F k a) z) hz.symm).trans
      ((hf _ W.property a).2 Z k z)


lemma func_on_basis (b : Fin r → Sec F U) (B : BasisOn F U r)
    (hb : ∀ v, B.lin v = ∑ i, v i • b i)
    (k : V ≤ U) (f g : Func F V) (hf : Functional F V f) (hg : Functional F V g)
    (h : ∀ i, f ⟨V,le_refl V⟩ (restrict F k (b i)) = g ⟨V,le_refl V⟩ (restrict F k (b i))) :
    f = g := by
  funext W
  apply LinearMap.ext
  intro s
  funext x
  obtain ⟨Y,j,hx,v,hev⟩ := B.loc W.val (W.property.trans k) s x.val x.property
  let t : Y := ⟨x.val,hx⟩
  have e : f ⟨V,le_refl V⟩ (restrict F k (B.lin v)) =
      g ⟨V,le_refl V⟩ (restrict F k (B.lin v)) := by
    rw [hb]
    simp only [map_sum,map_smul,h]
  calc
    f W s x = f ⟨Y,j.trans W.property⟩ (restrict F j s) t :=
      ((hf W.val W.property s).2 Y j t).symm
    _ = f ⟨V,le_refl V⟩ (restrict F k (B.lin v)) ⟨t.val,W.property (j hx)⟩ := by
      rw [← hev,← res_res F k (j.trans W.property)]
      exact (hf V le_rfl _).2 Y _ t
    _ = g ⟨V,le_refl V⟩ (restrict F k (B.lin v)) ⟨t.val,W.property (j hx)⟩ := congrFun e _
    _ = g ⟨Y,j.trans W.property⟩ (restrict F j s) t := by
      rw [← hev,← res_res F k (j.trans W.property)]
      exact ((hg V le_rfl _).2 Y _ t).symm
    _ = g W s x := (hg W.val W.property s).2 Y j t

def cutFunc (h : V ≤ U) (f : Func F U) : Func F V :=
  fun W => f ⟨W.val,W.property.trans h⟩

lemma cut_functional (h : V ≤ U) {f : Func F U} (hf : Functional F U f) :
    Functional F V (cutFunc h f) :=
  fun W k s => hf W (k.trans h) s

section Pairing
variable (P : ∀ U, Sec G U →ₗ[ℂ] Sec F U →ₗ[ℂ] (U → ℂ))
  (pres : ∀ (U V : Opens T) (k : V ≤ U) l s (z : V),
    P V (restrict G k l) (restrict F k s) z = P U l s ⟨z.val,k z.property⟩)
  (plc : ∀ U l s, IsLocallyConstant (P U l s))

def dualMap (U : Opens T) : Sec G U →ₗ[ℂ] Func F U where
  toFun l := fun W => P W.val (restrict G W.property l)
  map_add' l m := by
    funext W
    exact (congrArg (P W.val) (map_add (restrict G W.property).hom l m)).trans (map_add _ _ _)
  map_smul' a l := by
    funext W
    exact (congrArg (P W.val) (map_smul (restrict G W.property).hom a l)).trans (map_smul _ _ _)

include pres plc in
lemma dual_functional (U : Opens T) (l : Sec G U) :
    Functional F U (dualMap P U l) := by
  intro V h s
  refine ⟨plc V _ s, fun W k z => ?_⟩
  change P W (restrict G (k.trans h) l) (restrict F k s) z = P V (restrict G h l) s _
  rw [← res_res G h k,pres]

include pres plc in
/-- Evaluate the functional on the frame and shrink so its finitely many values are constant. -/
lemma realize_functional (f : Func F U) (hf : Functional F U f)
    (b : Fin r → Sec F V) (B : BasisOn F V r) (hb : ∀ v, B.lin v = ∑ i, v i • b i)
    (d : Fin r → Sec G V)
    (delta : ∀ i j (z : V), P V (d i) (b j) z = if i = j then 1 else 0)
    (x : T) (hx : x ∈ U) (hv : x ∈ V) :
    ∃ W, ∃ h : W ≤ U, x ∈ W ∧ ∃ l, ∀ Z (k : Z ≤ W),
      dualMap P W l ⟨Z,k⟩ = f ⟨Z,k.trans h⟩ := by
  let A := U ⊓ V
  have i : A ≤ U := inf_le_left
  have j : A ≤ V := inf_le_right
  let a : A := ⟨x,hx,hv⟩
  let c (t : Fin r) := f ⟨A,i⟩ (restrict F j (b t))
  obtain ⟨W,k,hw,hc⟩ := constant_patch c (fun t => (hf A i _).1) a
  let l := ∑ t, c t a • d t
  let m := restrict G (k.trans j) l
  have u (t : Fin r) (z : V) : P V l (b t) z = c t a := by
    simp only [l,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,delta,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  suffices dualMap P W m = cutFunc (k.trans i) f from
    ⟨W,k.trans i,hw,m,fun Z h => congrFun this ⟨Z,h⟩⟩
  apply func_on_basis b B hb (k.trans j) _ _ (dual_functional P pres plc W m)
    (cut_functional _ hf)
  intro t
  funext z
  change P W (restrict G (le_refl W) m) (restrict F (k.trans j) (b t)) z =
    f ⟨W,k.trans i⟩ (restrict F (k.trans j) (b t)) z
  rw [res_id,show m = restrict G (k.trans j) l from rfl, pres,u,← res_res F j k,
    (hf A i _).2]
  exact (hc t z).symm

structure Paired (U : Opens T) (r : ℕ) where
  b : Fin r → Sec F U
  d : Fin r → Sec G U
  delta : ∀ i j (z : U), P U (d i) (b j) z = if i = j then 1 else 0
  sepF : ∀ V (h : V ≤ U) (s t : Sec F V),
    (∀ i, P V (restrict G h (d i)) s = P V (restrict G h (d i)) t) → s = t
  sepG : ∀ V (h : V ≤ U) (s t : Sec G V),
    (∀ i, P V s (restrict F h (b i)) = P V t (restrict F h (b i))) → s = t

include pres plc in
lemma basis_f (D : Paired P U r) :
    ∃ B : BasisOn F U r, ∀ v, B.lin v = ∑ i, v i • D.b i := by
  refine of_coords D.b (fun V h i => P V (restrict G h (D.d i)))
    (fun V h i s => plc _ _ _) ?_ D.sepF ?_
  · intro V h W k i s z
    rw [← res_res G h k,pres]
  · intro i j z
    rw [res_id,D.delta]

include pres plc in
lemma basis_g (D : Paired P U r) :
    ∃ B : BasisOn G U r, ∀ v, B.lin v = ∑ i, v i • D.d i := by
  refine of_coords D.d (fun V h i => (P V).flip (restrict F h (D.b i)))
    (fun V h i s => plc _ _ _) ?_ D.sepG ?_
  · intro V h W k i s z
    simp only [LinearMap.flip_apply,← res_res F h k,pres]
  · intro i j z
    simp only [LinearMap.flip_apply,res_id,D.delta,eq_comm]

variable (fr : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r, Nonempty (Paired P U r))

include fr in
lemma inj_dual (U : Opens T) : Function.Injective (dualMap P U) := by
  intro l m he
  apply local_ext G
  intro x hx
  obtain ⟨V,hv,r,⟨D⟩⟩ := fr x
  refine ⟨U ⊓ V,inf_le_left,⟨hx,hv⟩,D.sepG _ inf_le_right _ _ ?_⟩
  intro i
  exact DFunLike.congr_fun (congrFun he ⟨U ⊓ V,show U ⊓ V ≤ U from inf_le_left⟩) (restrict F inf_le_right (D.b i))

include pres plc fr in
lemma range_dual (U : Opens T) (f : Func F U) :
    f ∈ Set.range (dualMap P U) ↔ Functional F U f := by
  constructor
  · rintro ⟨l,rfl⟩
    exact dual_functional P pres plc U l
  intro hf
  refine glue_func (dualMap P) (inj_dual P fr) ?_ f ?_ hf (dual_functional P pres plc)
  · intro V s W k Z j
    exact congrArg (P Z) (res_res G k j s)
  · intro x hx
    obtain ⟨V,hv,r,⟨D⟩⟩ := fr x
    obtain ⟨B,hB⟩ := basis_f P pres plc D
    exact realize_functional P pres plc f hf D.b B hB D.d D.delta x hx hv
end Pairing

/-- Horizontal sections and solutions as internal D-linear maps. -/
abbrev H (M : DModule O) := (unitHom M).F
abbrev L (M : DModule O) := (homSheaf M (structureSheaf O)).F

def pair (M : DModule O) (U : Opens T) :
    Sec (L M) U →ₗ[ℂ] Sec (H M) U →ₗ[ℂ] (U → ℂ) where
  toFun l := (O.ev U).comp ((l.val ⟨U,show U ≤ U from le_rfl⟩).comp (evUnit M U))
  map_add' l k := by ext s : 1; exact map_add (O.ev U) _ _
  map_smul' a l := by ext s : 1; exact map_smul (O.ev U) _ _

lemma pair_res (k : V ≤ U) (l : Sec (L M) U) (s : Sec (H M) U) (x : V) :
    pair M V (restrict (L M) k l) (restrict (H M) k s) x =
    pair M U l s ⟨x.val,k x.property⟩ := by
  have t := (l.property U le_rfl (evUnit M U s)).1 V k
  rw [evUnit_res] at t
  exact (congrFun (congrArg (O.ev V) t.symm) x).trans (O.natural k _ x)

/-- The composite is a horizontal scalar. Its derivative vanishes along every chart axis. -/
lemma pair_lc (atlas : Scalar.Atlas O n) (l : Sec (L M) U) (s : Sec (H M) U) :
    IsLocallyConstant (pair M U l s) := by
  let t := localComp s l
  let f : Sec O.F U := evUnit (structureSheaf O) U t
  change IsLocallyConstant (O.ev U f)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  obtain ⟨e,a,hz⟩ := atlas z.val
  let V := U ⊓ domain e
  have k : V ≤ U := inf_le_left
  have h : V ≤ domain e := inf_le_right
  let w : V := ⟨z.val,z.property,hz⟩
  let g := restrict O.F k f
  have he : ∀ᶠ y in 𝓝 (e w.val), expr e O g (Gauge.freeze Finset.univ (e w.val) y) =
      expr e O g y := by
    apply Gauge.freeze_const _ (exprAnalytic a h g w)
    intro i _
    apply Gauge.chart_eventually h w
    intro x
    have v := Gauge.vec a h i
    obtain ⟨c,⟨hc,_⟩,_⟩ := anForward (structureSheaf O)
    have q := evUnit_parallel hc t V k _ v
    rw [hc _ v,structure_act (vectorD v)] at q
    change field a i ⟨V,h⟩ g = 0 at q
    rw [← fieldVal a h,q,map_zero]
    rfl
  have ht := (continuous_subtype_val.continuousAt (x := z)).tendsto
  filter_upwards [ht.eventually ((e.continuousAt hz).eventually he),
    ht.eventually (V.isOpen.mem_nhds w.property)] with y hy hy'
  have eq : Gauge.freeze Finset.univ (e w.val) (e y.val) = e w.val :=
    funext fun i => by simp [Gauge.freeze]
  change expr e O g (Gauge.freeze _ _ (e y.val)) = expr e O g (e y.val) at hy
  rw [eq,exprApply h g w,exprApply h g ⟨y.val,hy'⟩] at hy
  exact (O.natural k f ⟨y.val,hy'⟩).symm.trans (hy.symm.trans (O.natural k f w))

lemma ev_injective (M : DModule O) (U : Opens T) : Function.Injective (evUnit M U) := by
  intro s t he
  apply (unitHom M).inj U
  funext W
  apply LinearMap.ext
  intro f
  rw [evUnit_formula,evUnit_formula,he]

section
variable (b : Fin r → maps (structureSheaf O) M U)
    (bij : ∀ W, Function.Bijective (frameMap b W))

lemma pair_delta (i j : Fin r) (x : U) :
    pair M U (projection b bij i) (b j) x = if i = j then 1 else 0 := by
  let Y : Set.Iic U := ⟨U,le_refl U⟩
  let a : Fin r → Sec O.F U := Pi.single j (O.one U)
  have e : frameMap b Y a = evUnit M U (b j) := by
    rw [frameMap_apply, Finset.sum_eq_single j]
    · rw [show a j = O.one U from Pi.single_eq_same j _]
      rfl
    · intro k _ hk
      rw [show a k = 0 from Pi.single_eq_of_ne hk _,map_zero]
    · simp
  have t : coeffMap b bij Y (evUnit M U (b j)) = a := by
    rw [← e]
    exact (LinearEquiv.ofBijective (frameMap b Y) (bij Y)).symm_apply_apply _
  change O.ev U (coeffMap b bij Y (evUnit M U (b j)) i) x = _
  rw [t]
  by_cases h : i = j
  · subst i
    rw [show a j = O.one U from Pi.single_eq_same j _,O.unit,ite_eq_left rfl]
    rfl
  · rw [show a i = 0 from Pi.single_eq_of_ne h _,map_zero,ite_eq_right h]
    rfl

lemma pair_sep_h (h : V ≤ U) (s t : Sec (H M) V)
    (he : ∀ i, pair M V (restrict (L M) h (projection b bij i)) s =
      pair M V (restrict (L M) h (projection b bij i)) t) : s = t := by
  apply ev_injective M V
  apply (coeffMap b bij ⟨V,h⟩).injective
  funext i
  exact O.faithful V (he i)

include bij in
lemma pair_sep_l (h : V ≤ U) (s t : Sec (L M) V)
    (he : ∀ i, pair M V s (restrict (H M) h (b i)) =
      pair M V t (restrict (H M) h (b i))) : s = t := by
  have eq (i : Fin r) :
      localComp (restrictMap _ _ h (b i)) s = localComp (restrictMap _ _ h (b i)) t :=
    ev_injective (structureSheaf O) V (O.faithful V (he i))
  apply (homSheaf M (structureSheaf O)).inj V
  funext W
  apply LinearMap.ext
  intro u
  let Z : Set.Iic U := ⟨W.val,W.property.trans h⟩
  rw [← reconstruct b bij Z u,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun q : maps (structureSheaf O) (structureSheaf O) V =>
    q.val W (coeffMap b bij Z u i)) (eq i)

end

lemma paired (fr : ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ r, DFrame M U r) (x : T) :
    ∃ U : Opens T, x ∈ U ∧ ∃ r, Nonempty (Paired (pair M) U r) := by
  obtain ⟨U,hx,r,b,hb⟩ := fr x
  have bij (W : Set.Iic U) : Function.Bijective (frameMap b W) := by
    rw [show ⇑(frameMap b W) = _ from funext (frameMap_apply b W)]
    exact hb W
  exact ⟨U,hx,r,⟨⟨b,projection b bij,pair_delta b bij,fun _ => pair_sep_h b bij,
    fun _ => pair_sep_l b bij⟩⟩⟩

lemma sections (a : Scalar.Atlas O n) (charts : HasCharts O)
    {c : Connection M.toOModule} (hc : Induces M c) (fr : Framed c) :
    SectionsComparison (structureSheaf O) M c (unitHom M) (homSheaf M (structureSheaf O)) := by
  have p := paired (frame_at charts hc fr)
  have natural := fun (U V : Opens T) (h : V ≤ U) => @pair_res _ _ U V M h
  have lc := fun (U : Opens T) => @pair_lc n _ _ U M a
  refine ⟨?_,?_,Iso.refl _,fun P hp s => structure_act hp s,?_,evaluation M,inferInstance,
    fun U s => rfl,fun _ s => evUnit_range charts hc s⟩
  · intro x
    obtain ⟨U,hx,r,⟨D⟩⟩ := p x
    exact ⟨U,hx,r,basis_iso (basis_f _ natural lc D).choose⟩
  · intro x
    obtain ⟨U,hx,r,⟨D⟩⟩ := p x
    exact ⟨U,hx,r,basis_iso (basis_g _ natural lc D).choose⟩
  · exact ⟨dualMap (pair M),inj_dual _ p,range_dual _ natural lc p,fun U s W t => rfl⟩
end Sections

theorem analyticComparison : AnalyticComparison := by
  refine analytic_reduction frames ?_ Scalar.scalar_exact
  intro X _ n hs hn B O ho M c hc fr
  exact Sections.sections (Scalar.adapted hn ho) (hasCharts hs ho) hc fr

theorem algebraicComparison : AlgebraicComparison := by
  refine algebraic_of_analytic analyticComparison analytifyBundle ?_
  intro X _ n A hf O M hm
  obtain ⟨hn,hs,B,ho,r,a,ha,_⟩ := hm
  exact (extendScalars X n hs hn B O ho r A hf).2 M.toOModule a ha

end GeoVolumeTwo.HorizontalComparison
