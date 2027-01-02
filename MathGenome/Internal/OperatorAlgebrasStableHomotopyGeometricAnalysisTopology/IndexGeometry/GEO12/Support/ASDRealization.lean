import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDFirstOrder

noncomputable section
open scoped Manifold ContDiff Matrix
namespace IndexGeometry.GEO12.ASD
open Geometry Gauge
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

section Transport
variable {X Y C H : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup H] [Module ℂ H]
    (e : Doubling X C) (j : Doubling Y H) (B : X →ₗ[ℝ] Y)

private lemma scalar (z : ℂ) (a b : X) :
    z • e.equiv (a,b) =
      e.equiv (z.re • (a,b) + z.im • (-b,a)) := by
  rw [map_add,e.scale,e.scale,e.rotate,smul_smul,← add_smul,Complex.re_add_im]

private def liftMap : C →ₗ[ℂ] H where
  toFun u := j.equiv (B (e.equiv.symm u).1, B (e.equiv.symm u).2)
  map_add' u v := by simp; rw [← map_add j.equiv]; rfl
  map_smul' z u := by
    obtain ⟨⟨a,b⟩,rfl⟩ := e.equiv.surjective u
    rw [scalar e, RingHom.id_apply]
    simp only [AddEquiv.symm_apply_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,map_add,map_smul,map_neg]
    rw [scalar j]
    rfl

private lemma lift_apply (a b : X) :
    liftMap e j B (e.equiv (a,b)) = j.equiv (B a,B b) := by
  simp [liftMap]
end Transport

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {P : Principal M G}
  {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)} {D : U →ₗ[ℝ] V} {T : V →ₗ[ℝ] W}
  {S : V →ₗ[ℝ] U} {Q : W →ₗ[ℝ] V}
  (m : BundleModels P g o dim U V W)

private lemma diff_zero {x : M} {f : M → ℝ} (hf : ContMDiff M.model 𝓘(ℝ) ∞ f)
    (hx : f x = 0) (u : M → Mat r)
    (hu : ∀ i j, MDifferentiableAt M.model 𝓘(ℝ,ℂ) (fun y => u y i j) x)
    (hz : u x = 0 ∨ ∀ v, Geometry.d f x v = 0) (v : Tangent M x) :
    diff (fun y => f y • u y) x v = 0 := by
  ext i j
  change mvfderiv M.model (f • fun y => u y i j) x v = (0 : ℂ)
  rw [mvfderiv_smul ((hf x).mdifferentiableAt (by simp)) (hu i j),
    hx,zero_smul,zero_add,ContinuousLinearMap.smulRight_apply]
  change Geometry.d f x v • u x i j = (0 : ℂ)
  rcases hz with h|h
  · simp [h]
  · rw [h,zero_smul]

private lemma test_add {x : M} {f l : M → ℝ} {ξ : Cotangent M x}
    (hf : ContMDiff M.model 𝓘(ℝ) ∞ f) (hx : f x = 0)
    (hd : ∀ v, Geometry.d f x v = 0) (hl : Test ξ l) : Test ξ (f+l) := by
  have h := contMDiffOn_univ.mp hl.1
  refine ⟨(hf.add h).contMDiffOn, by simp [hx,hl.2.1], fun v => ?_⟩
  change mvfderiv M.model (f+l) x v = _
  rw [mvfderiv_add ((hf x).mdifferentiableAt (by simp)) ((h x).mdifferentiableAt (by simp))]
  exact (congrArg₂ (· + ·) (hd v) (hl.2.2 v)).trans (zero_add _)

private lemma symbol_eval {k l : ℕ} {x : M} {ξ : Cotangent M x}
    {R : Submodule ℝ (Loc M r k)} {Y : Submodule ℝ (Loc M r l)}
    {E : Submodule ℝ (FormAt x (Mat r) k)} {F : Submodule ℝ (FormAt x (Mat r) l)}
    {B : R →ₗ[ℝ] Y} {L : E →ₗ[ℝ] F} (h : SymbolOf P B ξ L)
    (st : Stable R) (a : R) (ha : a.val x x ∈ E) {f} (hf : Test ξ f) :
    (B (mulSection st f hf.1 a)).val x x = (L ⟨_,ha⟩).val := by
  obtain ⟨w,hw,he⟩ := h x (P.covers x) a ⟨_,ha⟩ rfl f hf
  rw [show mulSection st f hf.1 a = w from Subtype.ext hw.symm,he]

-- The shuffle changes the two pairs of complexified outputs into the real
-- and imaginary parts of a single section of the target bundle.
private lemma symbol_model (hs : Symbols P g o dim D T S) (x : M)
    (ξ : Cotangent M x) (hn : ξ ≠ 0) :
    ∃ H : m.E.fiber x → m.F.fiber x, Function.Bijective H ∧ H 0 = 0 ∧
    ∀ f, Test ξ f → ∀ s : m.E.sections, ∃ t : m.E.sections,
      (∀ y, t.val y = (f y : ℂ) • s.val y) ∧
      Complex.I • (liftMap m.e m.j (S.prod T) t).val x = H (s.val x) := by
  obtain ⟨_,E,F,L,e,p,c,hE,hF,hL,_,hp,hc,_,_,_,_,_,_,hb⟩ := hs x ξ hn
  have he : E = m.Ux x := Submodule.ext fun b => (hE b).trans (m.fiberU x b).symm
  have hv : F = m.Vx x := Submodule.ext fun b => (hF b).trans (m.fiberV x b).symm
  have hw : L = m.Wx x := Submodule.ext fun b => (hL b).trans (m.fiberW x b).symm
  subst E F L
  let H := (m.jx x).equiv ∘ (Equiv.prodProdProdComm (m.Ux x) (m.Ux x) (m.Wx x) (m.Wx x)) ∘
    (fun b => (iSymbol c b, iSymbol p b)) ∘ (m.ex x).equiv.symm
  refine ⟨H,(m.jx x).equiv.bijective.comp ((Equiv.prodProdProdComm _ _ _ _).bijective.comp
    (hb.comp (m.ex x).equiv.symm.bijective)),?_,?_⟩
  · simp [H,iSymbol,Equiv.prodProdProdComm]
  intro f hf s
  obtain ⟨⟨a,b⟩,rfl⟩ := m.e.equiv.surjective s
  refine ⟨_,m.mulE f hf.1 a b,?_⟩
  rw [lift_apply]
  change (Complex.I • m.j.equiv (_, _)).val x = _
  rw [← m.j.rotate]
  change (m.j.equiv ((-S _,-T _),(S _,T _))).val x = _
  rw [m.evalF,m.evalE]
  simp only [H,Function.comp_apply,AddEquiv.symm_apply_apply]
  apply congrArg (m.jx x).equiv
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact congrArg Neg.neg (symbol_eval hc m.stableV b (m.evalV x b) hf)
  · exact congrArg Neg.neg (symbol_eval hp m.stableV b (m.evalV x b) hf)
  · exact symbol_eval hc m.stableV a (m.evalV x a) hf
  · exact symbol_eval hp m.stableV a (m.evalV x a) hf

private lemma forward (cl : Closed M) (hs : Symbols P g o dim D T S) :
    ∃ J : DifferentialOperator m.E m.F 1, J.act = liftMap m.e m.j (S.prod T) ∧ J.Elliptic := by
  let B := liftMap m.e m.j (S.prod T)
  suffices h : ∀ (x : M) (f : M → ℝ), ContMDiff M.model 𝓘(ℝ) ∞ f → f x = 0 →
      ∀ s t : m.E.sections, (∀ y, t.val y = (f y : ℂ) • s.val y) →
      (s.val x = 0 ∨ ∀ v, Geometry.d f x v = 0) → (B t).val x = 0 by
    obtain ⟨J,hJ,hh⟩ := firstOrder cl B h
    refine ⟨J,hJ,elliptic_of_symbol J ?_⟩
    intro x ξ hn
    obtain ⟨H,hb,_,ht⟩ := symbol_model m hs x ξ hn
    obtain ⟨f,hf⟩ := (hs x ξ hn).1
    suffices hEq : ⇑(J.symbol x ξ) = H by rw [hEq]; exact hb
    funext u
    obtain ⟨s,rfl⟩ := eval_surjective cl m.E x u
    obtain ⟨t,ht,he⟩ := ht f hf s
    exact (hh x f (contMDiffOn_univ.mp hf.1) hf.2.1 s t ht ξ hf.2.2).trans he
  intro x f hf hx s t ht hz
  suffices h : Complex.I • (B t).val x = 0 from (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  by_cases hd : ∀ v, Geometry.d f x v = 0
  -- A test with vanishing differential is a difference of tests for one
  -- nonzero covector. Their images at x therefore cancel.
  · let i : Fin M.dim := ⟨0,by omega⟩
    let ξ := (basis x).coord i
    have hn : ξ ≠ 0 := by
      intro he
      have := DFunLike.congr_fun he (basis x i)
      simp [ξ] at this
    obtain ⟨l,hl⟩ := (hs x ξ hn).1
    obtain ⟨H,_,_,hH⟩ := symbol_model m hs x ξ hn
    obtain ⟨u,hu,eu⟩ := hH l hl s
    obtain ⟨v,hv,ev⟩ := hH (f+l) (test_add hf hx hd hl) s
    have eq : t = v - u := by
      apply Subtype.ext
      funext y
      change t.val y = v.val y - u.val y
      rw [ht,hv,hu,Pi.add_apply,Complex.ofReal_add,add_smul,add_sub_cancel_right]
    rw [eq,map_sub]
    change Complex.I • ((B v).val x - (B u).val x) = 0
    rw [smul_sub,sub_eq_zero]
    exact ev.trans eu.symm
  · let ξ : Cotangent M x := (mvfderiv M.model f x).toLinearMap
    have hn : ξ ≠ 0 := fun h => hd fun v => DFunLike.congr_fun h v
    obtain ⟨H,_,h0,hH⟩ := symbol_model m hs x ξ hn
    obtain ⟨u,hu,eu⟩ := hH f ⟨hf.contMDiffOn,hx,fun _ => rfl⟩ s
    have eq : t = u := Subtype.ext (funext fun y => (ht y).trans (hu y).symm)
    rw [eq]
    exact eu.trans (by rw [hz.resolve_right hd,h0])

private lemma diff_form {k : ℕ} {x : M} {f : M → ℝ} (hf : ContMDiff M.model 𝓘(ℝ) ∞ f)
    (hx : f x = 0) {u : Loc M r k} (hu : AdjointForm P u)
    (hz : u x x = 0 ∨ ∀ v, Geometry.d f x v = 0)
    (X : Fin k → TangentField M) (hX : ∀ i, VectorFieldOn M (chartDomain x) (X i))
    (v : Tangent M x) :
    diff (fun y => (f y • u x y) (fun i => X i y)) x v = 0 := by
  refine diff_zero hf hx (fun y => u x y (fun i => X i y)) ?_ ?_ v
  · let O := P.patch x ∩ chartDomain x
    have ho : IsOpen O := (P.opened x).inter (isOpen_extChartAt_source x)
    have hm : x ∈ O := ⟨P.covers x,mem_extChartAt_source x⟩
    intro i j
    have h := (hu.1 x).1 O ho Set.inter_subset_left X
      (fun i => (hX i).mono Set.inter_subset_right) i j
    exact (h.contMDiffAt (ho.mem_nhds hm)).mdifferentiableAt (by simp)
  · exact hz.imp_left fun h => by simp [h]

private lemma grad_zero {x : M} {f : M → ℝ} (hf : ContMDiff M.model 𝓘(ℝ) ∞ f)
    (hx : f x = 0) {u : Loc M r 0} (hu : AdjointForm P u)
    (hz : u x x = 0 ∨ ∀ v, Geometry.d f x v = 0)
    (A : Form M r 1) (v : Fin 1 → Tangent M x) :
    dA A (fun y => f y • u x y) x v = 0 := by
  unfold dA exteriorD
  have h : ∀ i : Fin (0+1), diff (fun y => (f y • u x y)
      (fun j => Geometry.extend x (v (i.succAbove j)) y)) x (v i) = 0 :=
    fun i => diff_form hf hx hu hz (fun j => Geometry.extend x (v (i.succAbove j)))
      (fun j => Fin.elim0 j) _
  simp only [h,smul_zero,Finset.sum_const_zero,zero_add]
  simp [gradedBracket,wedge,hx]

private lemma two_zero {x : M} {f : M → ℝ} (hf : ContMDiff M.model 𝓘(ℝ) ∞ f)
    (hx : f x = 0) {u : Loc M r 2} (hu : AdjointForm P u)
    (hz : u x x = 0 ∨ ∀ v, Geometry.d f x v = 0)
    (A : Form M r 1) (w : Tangent M x) :
    adjointTwo g A (fun y => f y • u x y) x w = 0 := by
  have h (b v : Tangent M x) : diff (fun y => (f y • u x y)
      ![Geometry.extend x b y,Geometry.extend x w y]) x v = 0 := by
    have he : (fun y => ![Geometry.extend x b y,Geometry.extend x w y]) =
        fun y i => (![Geometry.extend x b,Geometry.extend x w] : Fin 2 → TangentField M) i y := by
      funext y i
      fin_cases i <;> rfl
    simp only [show ∀ y, ![Geometry.extend x b y,Geometry.extend x w y] = _ from congrFun he]
    exact diff_form hf hx hu hz _ (by
      intro i
      fin_cases i <;> apply Transport.Native.extend_smooth) v
  simp only [adjointTwo,h]
  simp [hx]

private lemma reverseMap (cl : Closed M) (A : M → Form M r 1)
    (su : Sections P U) (sw : PlusSections P g o dim W)
    (hd : ∀ u a x, x ∈ P.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v)
    (hq : ∀ z a x, x ∈ P.patch a → ∀ w,
        part ((Q z).val a) x w = adjointTwo g (A a) (z.val a) x w) :
    ∃ K : DifferentialOperator m.F m.E 1, K.act = liftMap m.j m.e (D.coprod Q) := by
  let L := liftMap m.j m.e (D.coprod Q)
  suffices h : ∀ (x : M) (f : M → ℝ), ContMDiff M.model 𝓘(ℝ) ∞ f → f x = 0 →
      ∀ s t : m.F.sections, (∀ y, t.val y = (f y : ℂ) • s.val y) →
      (s.val x = 0 ∨ ∀ v, Geometry.d f x v = 0) → (L t).val x = 0 by
    obtain ⟨K,hK,_⟩ := firstOrder cl L h
    exact ⟨K,hK⟩
  intro x f hf hx s t ht hz
  obtain ⟨⟨⟨a,b⟩,c,d⟩,rfl⟩ := m.j.equiv.surjective s
  have eq := Subtype.ext (a1 := t) (funext fun y =>
    (ht y).trans (m.mulF f hf.contMDiffOn a b c d y).symm)
  rw [m.evalF,AddEquiv.map_eq_zero_iff] at hz
  have vanish (u : U) (z : W) (h : (u.val x x = 0 ∧ z.val x x = 0) ∨ ∀ v, Geometry.d f x v = 0) :
      ((D.coprod Q) (mulSection m.stableU f hf.contMDiffOn u,
        mulSection m.stableW f hf.contMDiffOn z)).val x x = 0 := by
    apply AlternatingMap.ext
    intro v
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    change (D _).val x x v + (Q _).val x x v = 0
    rw [hd _ x x (P.covers x),hv]
    refine (congrArg₂ (· + ·) (grad_zero hf hx (((su _).mp u.property).1)
      (h.imp_left And.left) (A x) (fun _ => v 0)) ?_).trans (zero_add (0 : Mat r))
    exact (hq (mulSection m.stableW f hf.contMDiffOn z) x x (P.covers x) (v 0)).trans
      (two_zero hf hx (((sw _).mp z.property).1) (h.imp_left And.right) _ _)
  dsimp only [L]
  rw [eq,lift_apply,m.evalE,AddEquiv.map_eq_zero_iff]
  apply Prod.ext
  · exact Subtype.ext (vanish a b (hz.imp_left fun h =>
      ⟨congrArg (fun z => z.1.1.val) h,congrArg (fun z => z.1.2.val) h⟩))
  · exact Subtype.ext (vanish c d (hz.imp_left fun h =>
      ⟨congrArg (fun z => z.2.1.val) h,congrArg (fun z => z.2.2.val) h⟩))

private lemma diag_symm {k : ℕ} {R : Submodule ℝ (Loc M r k)}
    (hR : Sections P R) (x : M) (u v : R) :
    diagPair g G x u v = diagPair g G x v u := by
  have ht : (gram g x (basis x))ᵀ = gram g x (basis x) :=
    Matrix.ext fun i j => g.symm x _ _
  have hs (i j) : (gram g x (basis x))⁻¹ i j = (gram g x (basis x))⁻¹ j i := by
    have e := Matrix.transpose_nonsing_inv (gram g x (basis x))
    rw [ht] at e
    exact congrArg (fun A => A j i) e
  unfold diagPair formPair
  dsimp only
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ => hs _ _)
    (G.symm _ ((((hR _).mp u.property).1.1 x).2 x (P.covers x) _)
      _ ((((hR _).mp v.property).1.1 x).2 x (P.covers x) _))

private lemma diag_add (x : M) (u v w : V) :
    diagPair g G x u (v+w) = diagPair g G x u v + diagPair g G x u w := by
  simp only [diagPair,formPair,Submodule.coe_add,Pi.add_apply,add_apply,
    map_add,mul_add,Finset.sum_add_distrib]

private lemma support_left {E : SmoothBundle M ℂ} (h : E.Metric) (s t : E.sections) :
    tsupport (fun x => h.h x (s.val x) (t.val x)) ⊆ sectionSupport s := by
  apply closure_mono
  intro x hx hs
  apply hx
  change h.h x (s.val x) (t.val x) = 0
  have e := h.linear x 0 (s.val x) (t.val x)
  simpa [hs] using e

private lemma support_right {E : SmoothBundle M ℂ} (h : E.Metric) (s t : E.sections) :
    tsupport (fun x => h.h x (s.val x) (t.val x)) ⊆ sectionSupport t := by
  apply closure_mono
  intro x hx ht
  apply hx
  change h.h x (s.val x) (t.val x) = 0
  rw [h.hermitian]
  have e := h.linear x 0 (t.val x) (s.val x)
  simp only [zero_smul,zero_mul] at e
  rw [ht,e,star_zero]

private lemma integrate_four {ρ : PositiveDensity M} {a : M}
    (I : (M → ℝ) → ℝ)
    (chart : ∀ f : M → ℂ, Continuous f → tsupport f ⊆ chartDomain a →
      chartIntegral ρ a f = (I (fun x => (f x).re) : ℂ) + Complex.I * (I (fun x => (f x).im) : ℂ))
    (add : ∀ f h : M → ℝ, Continuous f → Continuous h →
      I (fun x => f x + h x) = I f + I h)
    (mul : ∀ (c : ℝ) (f : M → ℝ), Continuous f → I (fun x => c * f x) = c * I f)
    (p q s t : M → ℝ) (hp : Continuous p) (hq : Continuous q)
    (hs : Continuous s) (ht : Continuous t)
    (f : M → ℂ) (supp : tsupport f ⊆ chartDomain a)
    (he : ∀ x, f x = ↑(p x + q x) + Complex.I * ↑(s x - t x)) :
    chartIntegral ρ a f = ↑(I p + I q) + Complex.I * ↑(I s - I t) := by
  have sub : I (fun x => s x - t x) = I s - I t := by
    have h := add s (fun x => -1 * t x) hs (continuous_const.mul ht)
    rw [mul _ t ht] at h
    simpa [sub_eq_add_neg] using h
  have cf : Continuous f := by
    rw [funext he]
    exact (Complex.continuous_ofReal.comp (hp.add hq)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hs.sub ht)))
  rw [chart f cf supp]
  have er : (fun x => (f x).re) = fun x => p x + q x := by funext x; simp [he]
  have ei : (fun x => (f x).im) = fun x => s x - t x := by funext x; simp [he]
  rw [er,ei,add p q hp hq,sub]

private lemma adjointData (cl : Closed M) (su : Sections P U) (sv : Sections P V)
    (adj : ∀ R : ChartPartition M,
      (∀ (u : U) (b : V), pair g G R (D u).val b.val = pair g G R u.val (S b).val) ∧
      ∀ (b : V) (z : W), pair g G R (T b).val z.val = pair g G R b.val (Q z).val)
    (J : DifferentialOperator m.E m.F 1) (K : DifferentialOperator m.F m.E 1)
    (hJ : J.act = liftMap m.e m.j (S.prod T)) (hK : K.act = liftMap m.j m.e (D.coprod Q)) :
    ∃ (ρ : PositiveDensity M) (_ν : Sobolev.DensityMeasure ρ),
      FormalAdjoint ρ m.hE m.hF J K := by
  obtain ⟨ρ,ν,R,_,_,hc,add,mul⟩ := volumeData M cl g
  let I := integral g R
  let p := fun (b : V) (u : U × W) (x : M) =>
    diagPair g G x (S b) u.1 + diagPair g G x (T b) u.2
  let q := fun (b : V) (u : U × W) (x : M) => diagPair g G x b (D u.1 + Q u.2)
  have cp (b u) : Continuous (p b u) :=
    (m.continuousU _ _).add (m.continuousW _ _)
  have cq (b u) : Continuous (q b u) := m.continuousV _ _
  have eq (b u) : I (p b u) = I (q b u) := by
    rcases u with ⟨u,z⟩
    have eu : I (fun x => diagPair g G x (S b) u) = I (fun x => diagPair g G x b (D u)) := by
      rw [show (fun x => diagPair g G x (S b) u) = (fun x => diagPair g G x u (S b)) from
        funext fun x => diag_symm su x _ _,
        show (fun x => diagPair g G x b (D u)) = (fun x => diagPair g G x (D u) b) from
        funext fun x => diag_symm sv x _ _]
      exact ((adj R).1 u b).symm
    have et : I (fun x => diagPair g G x (T b) z) = I (fun x => diagPair g G x b (Q z)) :=
      (adj R).2 b z
    dsimp only [p,q]
    simp only [diag_add]
    unfold I at *
    rw [add _ _ (m.continuousU _ _) (m.continuousW _ _),
      add _ _ (m.continuousV _ _) (m.continuousV _ _),eu,et]
  refine ⟨ρ,ν,?_⟩
  intro a s t _ hs _ ht
  obtain ⟨⟨b,c⟩,rfl⟩ := m.e.equiv.surjective s
  obtain ⟨⟨u,v⟩,rfl⟩ := m.j.equiv.surjective t
  rw [hJ,hK,lift_apply,lift_apply]
  have chart := fun f hf h => (hc a f hf h).2
  have left := integrate_four I chart add mul (p b u) (p c v) (p c u) (p b v)
    (cp _ _) (cp _ _) (cp _ _) (cp _ _) _
    ((support_right m.hF (m.j.equiv ((S.prod T) b,(S.prod T) c)) (m.j.equiv (u,v))).trans ht)
    (fun x => m.metricF x _ _)
  have right := integrate_four I chart add mul (q b u) (q c v) (q c u) (q b v)
    (cq _ _) (cq _ _) (cq _ _) (cq _ _) _
    ((support_left m.hE (m.e.equiv (b,c)) (m.e.equiv ((D.coprod Q) u,(D.coprod Q) v))).trans hs)
    (fun x => m.metricE x _ _)
  rw [left,right,eq,eq,eq,eq]

theorem realizeCombined : realizeCombinedSpec := by
  intro M cl r G P g o dim A _ U V W D T S Q su sv sw hd _ adj _ sy hq
  obtain ⟨m⟩ := bundleModels cl P g o dim U V W su sv sw
  obtain ⟨J,hJ,ell⟩ := forward m cl sy
  obtain ⟨K,hK⟩ := reverseMap m cl A su sw hd hq
  obtain ⟨ρ,ν,ha⟩ := adjointData m cl su sv adj J K hJ hK
  refine ⟨m.E,m.F,m.hE,m.hF,ρ,ν,J,K,m.e,m.j,ell,ha,?_,?_⟩
  · intro a b
    rw [hJ,lift_apply]
  · intro a b
    rw [hK,lift_apply]

end IndexGeometry.GEO12.ASD
