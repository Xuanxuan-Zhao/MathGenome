import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernDiagonalLie
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.ChernDiagonalLie
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open Frames ChernForm ConnectionCharts InvariantData GeoEleven
open scoped Topology ContDiff Manifold
open private baseTest from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
open private test_const thetaMul theta_cast mulSm test_eq dEq compressAux from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private chain castChain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open LieBrackets
open private smooth_conjugation castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private valDerivative adComparison from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {r : ℕ}

private def z (g : U 1) : ℂ := g.val (fun _ => 1) 0

private lemma act (g : U 1) (w : Std ℂ 1) (i : Fin 1) : g.val w i = w 0 * z g := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h : w = w 0 • (fun _ => (1 : ℂ) : Std ℂ 1) := by
    funext j
    rw [Subsingleton.elim j 0]
    simp
  exact (congrArg (fun v => g.val v 0) h).trans (congrFun (map_smul g.val _ _) 0)

private lemma unit (g : U 1) : star (z g) * z g = 1 := by
  simpa [pairing,z] using g.property (fun _ => 1) (fun _ => 1)

private lemma norm (g : U 1) : (z g).re ^ 2 + (z g).im ^ 2 = 1 := by
  simpa [Complex.mul_re,sq] using congrArg Complex.re (unit g)

private lemma extZ {g h : U 1} (e : z g = z h) : g = h := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  funext i
  rw [act,act,e]

private def diag (f : Fin r → ℂ) (hf : ∀ i, star (f i) * f i = 1) : U r :=
  ⟨{ toFun := fun w i => w i * f i
     invFun := fun w i => w i * star (f i)
     left_inv := by intro w; funext i; dsimp only; rw [mul_assoc, mul_comm (f i) (star _), hf, mul_one]
     right_inv := by intro w; funext i; dsimp only; rw [mul_assoc,hf,mul_one]
     map_add' := by intro v w; funext i; simp [add_mul]
     map_smul' := by intro c w; funext i; simp [mul_assoc] }, by
    intro v w
    apply Finset.sum_congr rfl
    intro i _
    change star (v i * f i) * (w i * f i) = _
    rw [star_mul]
    calc
      _ = star (v i) * w i * (star (f i) * f i) := by ring
      _ = _ := by rw [hf, mul_one]⟩

private def inc (a : Fin r) : U 1 →* U r where
  toFun g := diag (fun i => if i = a then z g else 1) (by
    intro i; split; exact unit g; simp)
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    funext i
    change w i * (if i = a then z 1 else 1) = w i
    simp [show z 1 = 1 from rfl]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    funext i
    change w i * (if i = a then z (g*h) else 1) =
      w i * (if i = a then z h else 1) * (if i = a then z g else 1)
    have e : z (g*h) = z h * z g := act g _ _
    simp only [e,mul_assoc]; split <;> simp

private lemma inc_apply (a : Fin r) (g : U 1) (w : Std ℂ r) (i) :
    (inc a g).val w i = w i * (if i = a then z g else 1) := rfl

local notation "Euc" => ModelData.Euclidean

private lemma smoothZ (M : Model 1) [ChartedSpace (Euc M.dim) (U 1)]
    [IsManifold 𝓘(ℝ,Euc M.dim) ∞ (U 1)]
    (hm : GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euc M.dim)) M.L) :
    ContMDiff 𝓘(ℝ,Euc M.dim) 𝓘(ℝ,ℂ) ∞ z := by
  have h := (M.test M.L id).mp (manifoldContDiff_id _ _ M.L.smoothStructure.property.1)
    (fun _ => 1)
  exact contMDiff_pi_module_iff.mp ((baseTest hm _).mp h) (0 : Fin 1)

private lemma incSmooth (C : Model r) (M : Model 1) (a : Fin r) :
    IsSmooth M.L C.L (inc a) := by
  obtain ⟨c,h,hm⟩ := GenomeAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ (Euc M.dim)) M.L
  refine (C.test _ _).mpr fun w => (baseTest hm _).mpr (contMDiff_pi_module_iff.mpr ?_)
  intro i
  change ContMDiff _ _ _ (fun g => w i * (if i = a then z g else 1))
  by_cases e : i = a
  · simp only [ite_eq_left e]
    exact (show ContDiff ℝ ∞ (fun x : ℂ => w i * x) by fun_prop).contMDiff.comp (smoothZ M hm)
  · simp only [ite_eq_right e]
    exact contMDiff_const

private lemma arc : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ (∀ x, star (f x) * f x = 1) ∧
    ∀ᶠ x in 𝓝 (0 : ℝ), f x = (Real.sqrt (1 - x^2) : ℂ) + Complex.I * x := by
  obtain ⟨t,ht,hp,he⟩ := compressAux (E := ℝ) (0 : ℝ) {x | 0 < 1 - x^2}
    (IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop)) (by norm_num))
  have ht' := contMDiff_iff_contDiff.mp ht
  have h : ContDiff ℝ ∞ (fun x => Real.sqrt (1 - t x^2)) :=
    (contDiff_const.sub (ht'.pow 2)).sqrt (fun x => ne_of_gt (hp x))
  refine ⟨fun x => (Real.sqrt (1 - t x^2) : ℂ) + Complex.I * t x, (Complex.ofRealCLM.contDiff.comp h).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ht')), ?_, ?_⟩
  · intro x
    have hx := Real.sq_sqrt (le_of_lt (show 0 < 1 - t x ^ 2 from hp x))
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> nlinarith
  · filter_upwards [he] with x hx
    rw [hx]; rfl

private lemma arcSmooth (M : Model 1) [ChartedSpace (Euc M.dim) (U 1)]
    [IsManifold 𝓘(ℝ,Euc M.dim) ∞ (U 1)]
    (hm : GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euc M.dim)) M.L)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hu : ∀ x, star (f x) * f x = 1) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euc M.dim) ∞
      (fun x => diag (r := 1) (fun _ => f x) (fun _ => hu x)) := by
  let e := ContinuousLinearEquiv.refl ℝ (Euc 1)
  obtain ⟨T,hT⟩ := GenomeAtlas.toGenome (M := Euc 1) e
  let p (x : Euc 1) := diag (r := 1) (fun _ => f (x 0)) (fun _ => hu (x 0))
  have hp : IsSmooth T M.L p := by
    refine (M.test _ _).mpr fun w => (baseTest hT _).mpr (contMDiff_pi_module_iff.mpr ?_)
    intro i
    change ContMDiff _ _ _ (fun x : Euc 1 => w i * f (x 0))
    apply ContDiff.contMDiff
    fun_prop
  exact ((GenomeAtlas.smoothMaps hT hm p).1.mpr hp).comp
    (show ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euc 1) ∞ (fun x _ => x) from
      contMDiff_pi_module_iff.mpr fun _ => contMDiff_id)

private lemma inverseD {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (x : X) (f : X → ℝ) (g : ℝ → X)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ g)
    (h : g ∘ f =ᶠ[𝓝 x] id) (k : f ∘ g =ᶠ[𝓝 (f x)] id) :
    Function.Bijective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x) := by
  have a := hf.mdifferentiableAt (x := x) (by simp)
  have b := hg.mdifferentiableAt (x := f x) (by simp)
  have e : g (f x) = x := h.eq_of_nhds
  refine ⟨Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (f x)) ?_,
    Function.RightInverse.surjective (g := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (f x)) ?_⟩
  · intro v
    rw [← mfderiv_comp_apply _ b a, h.mfderiv_eq, mfderiv_id]; rfl
  · intro v
    rw [← mfderiv_comp_apply_of_eq _ a b e, k.mfderiv_eq, mfderiv_id]; rfl

private lemma coordBij (M : Model 1) (b : TangentData.SmoothGerm M.L 1)
    (hb : b.val = Filter.Germ.ofFun ChernLine.coord) :
    Function.Bijective (fun v : PrincipalLieAlgebra M.L => v.val b) := by
  let e := ContinuousLinearEquiv.refl ℝ (Euc M.dim)
  obtain ⟨c,h,hm⟩ := GenomeAtlas.fromGenome e M.L
  obtain ⟨K,hK,_⟩ := GenomeTangent.fiberComparison e M.L hm
  obtain ⟨f,hf,hu,he⟩ := arc
  let p (x : ℝ) := diag (r := 1) (fun _ => f x) (fun _ => hu x)
  have hp : ∀ x, z (p x) = f x := fun x => one_mul _
  have hz := smoothZ M hm
  have hc : ContMDiff 𝓘(ℝ,Euc M.dim) 𝓘(ℝ,ℝ) ∞ ChernLine.coord :=
    Complex.imCLM.contMDiff.comp hz
  have h0 : ChernLine.coord 1 = 0 := rfl
  have hi : p ∘ ChernLine.coord =ᶠ[𝓝 (1 : U 1)] id := by
    have hr : ∀ᶠ g in 𝓝 (1 : U 1), 0 < (z g).re :=
      (((Complex.continuous_re.comp hz.continuous).continuousAt (x := (1 : U 1))).eventually (Ioi_mem_nhds (by change (0:ℝ) < 1; norm_num)))
    rw [← h0] at he
    filter_upwards [hc.continuous.continuousAt.eventually he,hr] with g hg hpos
    apply extZ
    rw [Function.comp_apply, hp, hg]
    change (Real.sqrt (1 - (z g).im ^ 2) : ℂ) + Complex.I * (z g).im = z g
    rw [show 1 - (z g).im ^ 2 = (z g).re ^ 2 by linarith [norm g],
      Real.sqrt_sq hpos.le, mul_comm Complex.I, Complex.re_add_im]
  have hj : ChernLine.coord ∘ p =ᶠ[𝓝 (ChernLine.coord 1)] id := by
    rw [h0]
    filter_upwards [he] with x hx
    change (z (p x)).im = x
    rw [hp,hx]; simp
  have hd := inverseD 1 _ p hc (arcSmooth M hm f hf hu) hi hj
  have eq : (fun v : PrincipalLieAlgebra M.L => v.val b) ∘ (K 1) =
      ⇑(mfderiv 𝓘(ℝ,Euc M.dim) 𝓘(ℝ,ℝ) ChernLine.coord 1) :=
    funext fun v => hK 1 v b _ hb.symm
  rw [← eq] at hd
  exact ⟨fun v w hv => by
    obtain ⟨v,rfl⟩ := (K 1).surjective v
    obtain ⟨w,rfl⟩ := (K 1).surjective w
    exact congrArg (K 1) (hd.1 hv), fun x => by
    obtain ⟨v,hv⟩ := hd.2 x
    exact ⟨K 1 v,hv⟩⟩

private def push {s : ℕ} (M : Model s) (C : Model r)
    (f : U s →* U r) (hf : IsSmooth M.L C.L f) :
    PrincipalLieAlgebra M.L →ₗ[ℝ] PrincipalLieAlgebra C.L :=
  (castTangent (T := C.L) f.map_one).comp (differential M.L C.L f hf 1)

private lemma pushEval (M : Model 1) (C : Model r) (a : Fin r)
    (v : PrincipalLieAlgebra M.L) (p : TangentData.SmoothGerm C.L 1)
    (q : TangentData.SmoothGerm M.L 1) (f : U r → ℝ)
    (hp : p.val = Filter.Germ.ofFun f) (hq : q.val = Filter.Germ.ofFun (f ∘ inc a)) :
    (push M C (inc a) (incSmooth C M a) v).val p = v.val q := by
  have aux {y : U r} (e : y = 1) (w : TangentData.TangentSpace C.L y)
      (h : ∀ t : TangentData.SmoothGerm C.L y, t.val = Filter.Germ.ofFun f → w.val t = v.val q) :
      (castTangent (T := C.L) e w).val p = v.val q := by
    subst y; exact h p hp
  refine aux (inc a).map_one (differential _ _ _ (incSmooth C M a) 1 v) ?_
  intro t ht
  exact differential_spec _ _ _ (incSmooth C M a) 1 v t q f ht.symm hq.symm

private lemma pushConst (M : Model 1) (C : Model r) (a : Fin r)
    (v : PrincipalLieAlgebra M.L) (p : TangentData.SmoothGerm C.L 1)
    (f : U r → ℝ) (hp : p.val = Filter.Germ.ofFun f)
    (c : ℝ) (hc : ∀ x, f (inc a x) = c) :
    (push M C (inc a) (incSmooth C M a) v).val p = 0 := by
  have e := v.property 1 1
  simp at e
  refine (pushEval M C a v p (c • 1) f hp ?_).trans (by rw [map_smul,e,smul_zero])
  rw [show f ∘ inc a = fun _ => c from funext hc]
  change Filter.Germ.ofFun (fun _ : U 1 => c • (1 : ℝ)) = _
  simp

private lemma matrixPush (M : Model 1) (C : Model r)
    (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r) (hρ : Standard C ρ)
    (a : Fin r) (v : PrincipalLieAlgebra M.L) (b : TangentData.SmoothGerm M.L 1)
    (hb : b.val = Filter.Germ.ofFun ChernLine.coord) (hv : v.val b = -(2 * Real.pi)) :
    Chern.factor • ρ (push M C (inc a) (incSmooth C M a) v) =
      Matrix.diagonal (Pi.single a 1) := by
  let w := push M C (inc a) (incSmooth C M a) v
  ext i j : 2
  obtain ⟨p,q,hp,hq,he⟩ := hρ i j
  rw [Matrix.smul_apply,he]
  by_cases e : i = a ∧ j = a
  · obtain ⟨hi,hj⟩ := e; subst a; subst j
    have hz (g : U 1) : entry i i (inc i g) = z g := by simp [entry,inc_apply]
    have him : w.val q = -(2 * Real.pi) := by
      refine (pushEval M C i v q b (fun g => (entry i i g).im) hq ?_).trans hv
      rw [hb]
      exact congrArg Filter.Germ.ofFun (funext fun x => (congrArg Complex.im (hz x)).symm)
    have hsum : w.val (p*p + q*q) = 0 := by
      refine pushConst M C i v _ (fun g => (entry i i g).re * (entry i i g).re +
        (entry i i g).im * (entry i i g).im) ?_ 1 ?_
      · change p.val*p.val + q.val*q.val = _
        rw [hp,hq]; rfl
      · intro x; rw [hz]; simpa [sq] using norm x
    have hreal : w.val p = 0 := by
      rw [map_add,w.property,w.property] at hsum
      change p.val.value * _ + p.val.value * _ + (q.val.value * _ + q.val.value * _) = 0 at hsum
      rw [hp,hq] at hsum
      have h1 : entry i i 1 = 1 := Pi.single_eq_same _ _
      change (entry i i 1).re * _ + (entry i i 1).re * _ +
        ((entry i i 1).im * _ + (entry i i 1).im * _) = 0 at hsum
      rw [h1,Complex.one_re,Complex.one_im] at hsum
      linarith
    change Chern.factor • ((w.val p : ℂ) + Complex.I * (w.val q : ℂ)) = _
    rw [hreal,him,Matrix.diagonal_apply_eq,Pi.single_eq_same]
    simp only [Chern.factor,smul_eq_mul,Complex.ofReal_zero,zero_add,Complex.ofReal_neg,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    have hn : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    linear_combination -Complex.I_sq
  · have hc (g : U 1) : entry i j (inc a g) = entry i j 1 := by
      change (inc a g).val _ i = (Pi.single j 1 : Std ℂ r) i
      rw [inc_apply]
      by_cases h : i = a
      · rw [Pi.single_eq_of_ne (show i ≠ j by rintro rfl; exact e ⟨h,h⟩),zero_mul]
      · simp [h]
    rw [pushConst M C a v p _ hp (entry i j 1).re (fun x => congrArg Complex.re (hc x)),
        pushConst M C a v q _ hq (entry i j 1).im (fun x => congrArg Complex.im (hc x))]
    by_cases h : i = j
    · subst j; simp [Pi.single_eq_of_ne (show i ≠ a from fun h => e ⟨h,h⟩)]
    · simp [Matrix.diagonal_apply_ne _ h]

private lemma fixedPush (M : Model 1) (C : Model r) (a : Fin r) (g : U r)
    (h : ∀ t, Commute g (inc a t)) (v : PrincipalLieAlgebra M.L) :
    principalAdjoint C.H g (push M C (inc a) (incSmooth C M a) v) =
      push M C (inc a) (incSmooth C M a) v := by
  have hf := incSmooth C M a
  refine (castChain hf (smooth_conjugation C.H g) (inc a).map_one
    (by simp : g * 1 * g⁻¹ = 1) v).trans ?_
  exact dEq (smooth_comp hf (smooth_conjugation C.H g)) hf
    (by funext t; simp [(h t).eq]) _ _ v

private lemma central {g : U r} {u : Fin r → U 1} (hg : Acts g u)
    (a : Fin r) (t : U 1) : Commute g (inc a t) := by
  change g * inc a t = inc a t * g
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  funext i
  change g.val ((inc a t).val w) i = (inc a t).val (g.val w) i
  unfold Acts at hg
  simp only [hg,inc_apply,act]
  ring

private lemma centralInc (a b : Fin r) (s t : U 1) : Commute (inc a s) (inc b t) := by
  change inc a s * inc b t = inc b t * inc a s
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  funext i
  change (inc a s).val ((inc b t).val w) i = (inc b t).val ((inc a s).val w) i
  simp only [inc_apply]
  ring

private lemma diffFixed {E F X G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [TopologicalSpace G]
    [ChartedSpace F X] [ChartedSpace E G] [Group G] [CompleteSpace E]
    (A : G →* (E →L[ℝ] E)ˣ) (hA : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] E) ∞ A)
    (f : X → G) (x : X) (hx : f x = 1) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (v : TangentSpace 𝓘(ℝ,F) x) (w : E) (h : ∀ y, (A (f y) : E →L[ℝ] E) w = w) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] E) A 1
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f x v)) w = 0 := by
  let B := fun g => (A g : E →L[ℝ] E)
  let D := ContinuousLinearMap.apply ℝ E w
  have hb : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] E) B 1 :=
    ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).comp hA).mdifferentiableAt (by simp)
  have e := ((D.hasFDerivAt.hasMFDerivAt.comp (1 : G) hb.hasMFDerivAt))
  have ec := mfderiv_comp_apply_of_eq x e.mdifferentiableAt
    (hf.mdifferentiableAt (by simp)) hx v
  have eq : (D ∘ B) ∘ f = fun _ => w := funext h
  rw [eq,mfderiv_const,e.mfderiv] at ec
  rw [← valDerivative A hA]
  exact ec.symm

private lemma bracketPush (M : Model 1) (C : Model r) (a : Fin r)
    (v : PrincipalLieAlgebra M.L) (w : PrincipalLieAlgebra C.L)
    (h : ∀ t, principalAdjoint C.H (inc a t) w = w) :
    principalLieBracket C.H (push M C (inc a) (incSmooth C M a) v) w = 0 := by
  let e := ContinuousLinearEquiv.refl ℝ (Euc C.dim)
  let d := ContinuousLinearEquiv.refl ℝ (Euc M.dim)
  obtain ⟨_,_,c,im,lg,he,_⟩ := GenomeGroup.fromGenome e C.L C.H
  obtain ⟨c',im',hd⟩ := GenomeAtlas.fromGenome d M.L
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison e C.L he
  obtain ⟨J,hj,_⟩ := GenomeTangent.fiberComparison d M.L hd
  obtain ⟨A,hA,hval,hder⟩ := (BMaurer.groupTheorem C.H e K he hk).2.2.2.2
  obtain ⟨u,rfl⟩ := (J 1).surjective v
  obtain ⟨y,rfl⟩ := (K 1).surjective w
  have hf := incSmooth C M a
  have hs := (GenomeAtlas.smoothMaps hd he (inc a)).1.mpr hf
  have hp : push M C (inc a) hf (J 1 u) =
      K 1 (mfderiv 𝓘(ℝ,Euc M.dim) 𝓘(ℝ,Euc C.dim) (inc a) 1 u) := by
    unfold push
    rw [LinearMap.comp_apply, GenomeTangent.naturality d e M.L C.L hd he J K hj hk _
      hs 1 _ (differential_spec _ _ _ hf _) u]
    have aux {s t : U r} (q : s = t) (z : Euc C.dim) :
        castTangent (T := C.L) q (K s z) = K t z := by cases q; rfl
    exact aux _ _
  have hh (t : U 1) : (A (inc a t) : Euc C.dim →L[ℝ] Euc C.dim) y = y :=
    (K 1).injective ((hval _ _).trans (h t))
  rw [hp,← hder,diffFixed A hA (inc a) 1 (inc a).map_one hs u y hh,map_zero]

private lemma thetaPush (M : Model 1) (C : Model r) (a : Fin r)
    (y : U 1) (v : TangentData.TangentSpace M.L y) :
    theta C.H (inc a y) (differential M.L C.L (inc a) (incSmooth C M a) y v) =
    push M C (inc a) (incSmooth C M a) (theta M.H y v) := by
  have hf := incSmooth C M a
  rw [theta_cast,theta_cast]
  refine (castChain hf (left_translation_smooth C.H (inc a y)⁻¹) rfl
    (inv_mul_cancel (inc a y)) v).trans ?_
  refine Eq.trans ?_ (castChain (left_translation_smooth M.H y⁻¹) hf
    (inv_mul_cancel y) (inc a).map_one v).symm
  exact dEq (smooth_comp hf (left_translation_smooth C.H (inc a y)⁻¹))
    (smooth_comp (left_translation_smooth M.H y⁻¹) hf)
    (by funext t; simp) _ _ v

private lemma block (M : Model 1) (C : Model r)
    (v : PrincipalLieAlgebra M.L) (l : PrincipalLieAlgebra M.L →ₗ[ℝ] ℝ)
    (hl : ∀ w, w = l w • v)
    {n : ℕ} {X : Type} [TopologicalSpace X] (R : Manifold n .euclidean X)
    (u : Fin r → X → U 1) (hu : ∀ a, IsSmooth R M.L (u a)) (s : Finset (Fin r)) :
    ∃ (g : X → U r) (hg : IsSmooth R C.L g),
      (∀ x w i, (g x).val w i = w i * (if i ∈ s then z (u i x) else 1)) ∧
      ∀ x ξ, test (theta C.H) hg x ξ =
        ∑ a ∈ s, l (test (theta M.H) (hu a) x ξ) • push M C (inc a) (incSmooth C M a) v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,constant_smooth R _,?_,?_⟩
    · intro x w i
      change w i = _
      simp
    · intro x ξ
      rw [test_const,Finset.sum_empty]
  | @insert a s ha ih =>
    obtain ⟨g,hg,he,ht⟩ := ih
    have hf := incSmooth C M a
    refine ⟨fun x => inc a (u a x) * g x,mulSm C.H (smooth_comp (hu a) hf) hg,?_,?_⟩
    · intro x w i
      change (inc a (u a x)).val ((g x).val w) i = _
      rw [inc_apply,he]
      by_cases e : i = a
      · subst i; simp [ha]
      · simp [e]
    · intro x ξ
      have hc (t : U 1) : Commute (g x)⁻¹ (inc a t) := by
        apply Commute.inv_left
        change g x * inc a t = inc a t * g x
        apply Subtype.ext
        apply LinearEquiv.ext
        intro w
        funext i
        change (g x).val ((inc a t).val w) i = (inc a t).val ((g x).val w) i
        simp only [inc_apply,he]
        ring
      have htest : test (theta C.H) (smooth_comp (hu a) hf) x ξ =
          push M C (inc a) hf (test (theta M.H) (hu a) x ξ) := by
        unfold test
        rw [← chain (hu a) hf,thetaPush]
      rw [thetaMul C.H (smooth_comp (hu a) hf) hg,htest,ht,Finset.sum_insert ha]
      conv_lhs => rw [hl (test (theta M.H) (hu a) x ξ)]
      rw [map_smul,map_smul,fixedPush M C a _ hc]

private lemma kill (M : Model 1) (Q : homogeneous M.H 1) (v w : PrincipalLieAlgebra M.L) :
    Q.val (principalLieBracket M.H v w) = 0 := by
  have h := InvariantRules.infinitesimalRule Q v (fun _ => w)
  rw [Fin.sum_univ_one] at h
  rw [← (InvariantRules.polarizationRule Q).1]
  refine Eq.trans (congrArg (polarization Q) ?_) h
  funext i
  rw [Subsingleton.elim i 0,Function.update_self]

theorem result : resultType := by
  intro r _ C M ρ hρ Q hQ
  obtain ⟨b,hb,hq⟩ := hQ
  obtain ⟨v,hv⟩ := (coordBij M b hb).2 (-(2 * Real.pi))
  change v.val b = _ at hv
  let l : PrincipalLieAlgebra M.L →ₗ[ℝ] ℝ := {
    toFun w := -(w.val b) / (2 * Real.pi)
    map_add' := by
      intro x y
      change -((x.val + y.val) b) / _ = _
      rw [LinearMap.add_apply,neg_add,add_div]
    map_smul' := by
      intro c x
      change -((c • x.val) b) / _ = _
      rw [LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,smul_eq_mul]
      ring }
  have hl (w) : l w = Q.val w := (hq w).symm
  have span (w : PrincipalLieAlgebra M.L) : w = l w • v := by
    apply (coordBij M b hb).1
    change w.val b = (l w • v.val) b
    rw [LinearMap.smul_apply,hv,smul_eq_mul]
    change w.val b = -(w.val b) / (2 * Real.pi) * _
    field_simp [Real.pi_ne_zero]
  refine ⟨fun a => push M C (inc a) (incSmooth C M a) v,l,
    fun a => matrixPush M C ρ hρ a v b hb hv, ?_,kill M Q,hl,?_,?_,?_⟩
  · intro a j
    exact bracketPush M C a v _ fun t => fixedPush M C j _ (centralInc a j t) v
  · intro g u hg a
    exact fixedPush M C a _ (fun t => (central hg a t).inv_left) v
  · intro g u hg a w
    rw [hl,hl,← adComparison]
    exact Q.property.2 _ _
  intro n X _ R g u hg hu h x ξ
  obtain ⟨f,hf,he,ht⟩ := block M C v l span R u hu Finset.univ
  refine (test_eq (theta C.H) hg hf ?_ x ξ).trans (ht x ξ)
  intro y
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  funext i
  rw [h y,act,he]
  simp

end JointTopology.Bundles.ChernDiagonalLie
