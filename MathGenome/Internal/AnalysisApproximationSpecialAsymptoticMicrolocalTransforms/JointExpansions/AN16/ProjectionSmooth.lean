import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionSmooth
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ProjectionFamily
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointExpansions.AN19 MeasureTheory TopologicalSpace Set Metric Filter
open JointAnalysis.AN11 (compactExtension compactExtension_spec)
open P102.U4 (smoothWordJet coordinateVector smoothSeminorm_le_iff)
open JointExpansions.AN16.ProjectionFamily
open scoped ContDiff Topology
namespace JointExpansions.AN16.ProjectionSmooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

private def d (v : B) (f : B → ℂ) (x : B) := fderiv ℝ f x v

private lemma ds {f : B → ℂ} (hf : ContDiff ℝ ∞ f) (v : B) :
    ContDiff ℝ ∞ (d v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma db {f : B → ℂ} (hf : ContDiff ℝ ∞ f) {v : B} (hv : ‖v‖ ≤ 1)
    (i : ℕ) (x : B) :
    ‖iteratedFDeriv ℝ i (d v f) x‖ ≤ ‖iteratedFDeriv ℝ (i+1) f x‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  apply (norm_iteratedFDeriv_clm_apply_const (c := v) hd.contDiffAt (by simp : (i : ℕ∞ω) ≤ ∞)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hv

private lemma commute {f : B → ℂ} (hf : ContDiff ℝ ∞ f) (u v : B) :
    d u (d v f) = d v (d u f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  funext x
  have he (a b : B) : d a (d b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
    unfold d
    simpa only [iteratedFDeriv_one_apply] using
      (iteratedFDeriv_clm_apply_const_apply hd (by simp : (1 : ℕ) ≤ (∞ : ℕ∞ω))
        (x := x) (u := b) (m := fun _ => a))
  rw [he, he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) u v

private def ang (f : B × E n → ℂ) : List B → B × E n → ℂ
  | [] => f
  | v :: w => d (v,0) (ang f w)

private lemma angS {f : B × E n → ℂ} (hf : ContDiff ℝ ∞ f) (w : List B) :
    ContDiff ℝ ∞ (ang f w) := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact ds ih _

private lemma angB {f : B × E n → ℂ} (hf : ContDiff ℝ ∞ f) (w : List B)
    {R : ℝ} (hr : 0 ≤ R) (hw : ∀ v ∈ w, ‖v‖ ≤ R) (i : ℕ) (p : B × E n) :
    ‖iteratedFDeriv ℝ i (ang f w) p‖ ≤ R^w.length * ‖iteratedFDeriv ℝ (i+w.length) f p‖ := by
  induction w generalizing i with
  | nil => simp [ang]
  | cons v w ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ (ang f w)) := (angS hf w).fderiv_right (by simp)
    apply (norm_iteratedFDeriv_clm_apply_const (c := (v,0)) hd.contDiffAt
      (by simp : (i : ℕ∞ω) ≤ ∞)).trans
    rw [norm_iteratedFDeriv_fderiv,List.length_cons,pow_succ',mul_assoc]
    apply mul_le_mul (by simp [Prod.norm_def,hw v (by simp)]) _ (norm_nonneg _) hr
    apply (ih (fun u hu => hw u (by simp [hu])) (i+1)).trans
    exact le_of_eq (congrArg (fun j => R^w.length * ‖iteratedFDeriv ℝ j f p‖)
      (show i+1+w.length = i+(w.length+1) by omega))

private def sp {k : ℕ} (a : Fin k → Fin n) (f : B × E n → ℂ) (p : B × E n) :=
  iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2 (fun j => coordinateVector n (a j))

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
private lemma sp0 (a : Fin 0 → Fin n) (f : B × E n → ℂ) : sp a f = f := by
  ext1 p
  simp [sp]

private lemma spSucc {k : ℕ} (a : Fin (k+1) → Fin n)
    {f : B × E n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ContDiff ℝ ∞ (sp (Fin.tail a) f)) :
    sp a f = d (0,coordinateVector n (a 0)) (sp (Fin.tail a) f) := by
  funext p
  have ht : ContDiff ℝ ∞ (fun x => f (p.1,x)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  unfold sp
  rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
    (ht.differentiable_iteratedFDeriv (m := k) (mod_cast ENat.natCast_lt_top k) p.2)]
  exact DFunLike.congr_fun (((hs.differentiable (by simp) (p.1,p.2)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv) _

private lemma spS {k : ℕ} (a : Fin k → Fin n)
    {f : B × E n → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sp a f) := by
  induction k with
  | zero => rwa [sp0]
  | succ k ih =>
    rw [spSucc a hf (ih _)]
    exact ds (ih _) _

private lemma spD {k : ℕ} (a : Fin k → Fin n)
    {f : B × E n → ℂ} (hf : ContDiff ℝ ∞ f) (v : B × E n) :
    sp a (d v f) = d v (sp a f) := by
  induction k with
  | zero => rw [sp0,sp0]
  | succ k ih =>
    rw [spSucc a (ds hf v) (spS _ (ds hf v)),spSucc a hf (spS _ hf),ih]
    exact commute (spS _ hf) _ _

private lemma spB {k : ℕ} (a : Fin k → Fin n)
    {f : B × E n → ℂ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (p : B × E n) :
    ‖iteratedFDeriv ℝ i (sp a f) p‖ ≤ ‖iteratedFDeriv ℝ (i+k) f p‖ := by
  induction k generalizing i with
  | zero => rw [sp0,Nat.add_zero]
  | succ k ih =>
    rw [spSucc a hf (spS _ hf)]
    apply (db (spS _ hf) (by simp [Prod.norm_def,coordinateVector]) i p).trans
    apply (ih (Fin.tail a) (i+1)).trans
    exact le_of_eq (congrArg (fun j => ‖iteratedFDeriv ℝ j f p‖)
      (show i+1+k = i+(k+1) by omega))

private lemma taylor {f : B → ℂ} (hf : ContDiff ℝ ∞ f)
    {S : Set B} (hs : Convex ℝ S) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ S, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    {x y : B} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x‖ ≤ C * ‖y-x‖ ∧
    ‖f y - f x - d (y-x) f x‖ ≤ C * ‖y-x‖^2 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h1 (z) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one]
    exact hb z hz _ (by decide)
  have h2 (z) (hz : z ∈ S) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb z hz _ (by decide)
  refine ⟨hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) h1 hx hy, ?_⟩
  rw [sq,← mul_assoc]
  apply (hs.inter (convex_closedBall x ‖y-x‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by simp) z) _ ⟨hx,mem_closedBall_self (by positivity)⟩
    ⟨hy,by simp [dist_eq_norm]⟩
  intro z hz
  apply (hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) h2 hx hz.1).trans
  exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz.2) hc

private lemma compBound {p : B → E 1} (hp : ContDiff ℝ ∞ p)
    {S : Set B} (hs : IsCompact S) (m : ℕ) :
    ∃ (K : Compacts (E 1)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : Smooth 1) (x : B), x ∈ S → ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (φ.val ∘ p) x‖ ≤ C * semin K m φ := by
  let K : Compacts (E 1) := ⟨_,hs.image hp.continuous⟩
  choose b hb using fun i : ℕ => hs.exists_bound_of_continuousOn
    (hp.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  obtain ⟨M,hM⟩ := ((finite_Iic m).image b).bddAbove
  let D := max M 1
  have hD : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  refine ⟨K,m.factorial * D^m,by positivity,?_⟩
  intro φ x hx k hk
  have h1 (i) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i φ.val (p x)‖ ≤ semin K m φ := by
    simpa [semin] using P102.U4.smooth_iteratedFDeriv_bound K (Ω := ⊤)
      (subset_univ _) m i (hi.trans hk) φ (p x) ⟨x,hx,rfl⟩
  have h2 (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k) :
      ‖iteratedFDeriv ℝ i p x‖ ≤ D ^ i := by
    apply (hb i x hx).trans
    exact ((hM (mem_image_of_mem b (show i ∈ Iic m from hi'.trans hk))).trans
      (le_max_left _ _)).trans (le_self_pow₀ hD (by omega))
  apply (norm_iteratedFDeriv_comp_le (smooth_global φ) hp (by simp) x h1 h2).trans
  rw [mul_right_comm]
  have : 0 ≤ semin K m φ := apply_nonneg _ _
  gcongr


private def param (c : Direction n) (p : perp c × E n) := project (angularParam c p.1) p.2

private lemma paramS (c : Direction n) : ContDiff ℝ ∞ (param c) := by
  have hu : ContDiff ℝ ∞ (fun p : perp c × E n => (angularParam c p.1).val) :=
    contDiff_stereoInvFunAux.comp ((perp c).subtypeL.contDiff.comp contDiff_fst)
  unfold param project
  simp only [line_eq,dot]
  exact (contDiff_snd.inner ℝ hu).smul contDiff_const

private def J (c : Direction n) (w : List (perp c)) (y : perp c) (φ : Smooth 1) :
    Smooth n :=
  ⟨fun x => ang (φ.val ∘ param c) w (y,x),
    ((angS ((smooth_global φ).comp (paramS c)) w).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn,fun _ hx => (hx trivial).elim⟩

private lemma estimate (c : Direction n) (q : Smooth n → ℝ) (H : Compacts (E n))
    (l : ℕ) (D : ℝ) (hD : 0 ≤ D) (hq : ∀ f, q f ≤ D * semin H l f)
    (A : Set (perp c)) (hA : IsCompact A) (r : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ (K : Compacts (E 1)) (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (w : List (perp c)), w.length = r → (∀ v ∈ w, ‖v‖ ≤ R) →
      ∀ y ∈ A, ∀ φ : Smooth 1,
        q (J c w y φ) ≤ C * semin K m φ ∧
        ∀ z ∈ A,
          q (J c w z φ - J c w y φ) ≤ C * semin K m φ * ‖z - y‖ ∧
          q (J c w z φ - J c w y φ - J c ((z-y) :: w) y φ) ≤
            C * semin K m φ * ‖z - y‖ ^ 2 := by
  obtain ⟨b,hb⟩ := hA.isBounded.subset_closedBall (0 : perp c)
  let U := closedBall (0 : perp c) b
  let m := 2+l+r
  obtain ⟨K,C,hC,h⟩ := compBound (paramS c) ((isCompact_closedBall 0 b).prod H.isCompact) m
  refine ⟨K,m,D * (R^r * C),by positivity,?_⟩
  intro w hw hv y hy φ
  let F := ang (φ.val ∘ param c) w
  have hf : ContDiff ℝ ∞ F := angS ((smooth_global φ).comp (paramS c)) w
  let M := R^r * C * semin K m φ
  have hM : 0 ≤ M := mul_nonneg (by positivity) (apply_nonneg _ _)
  have bound {k : ℕ} (hk : k ≤ l) (a : Fin k → Fin n) (x : H)
      (p : perp c × E n) (hp : p ∈ U ×ˢ ({x.val} : Set (E n))) (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (sp a F) p‖ ≤ M := by
    apply (spB a hf i p).trans
    apply (angB ((smooth_global φ).comp (paramS c)) w hr hv (i+k) p).trans
    have hx : p.2 ∈ H := (show p.2 = x.val from hp.2).symm ▸ x.property
    unfold M
    rw [← hw,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h φ p ⟨hp.1,hx⟩ _ (by unfold m; omega)) (by positivity)
  let jet {k : ℕ} (a : Fin k → Fin n) := smoothWordJet ℂ H (Ω := ⊤) (subset_univ _) a
  have test (f : Smooth n) (L : ℝ) (hL : 0 ≤ L)
      (ht : ∀ k ≤ l, ∀ (a : Fin k → Fin n) (x : H), ‖jet a f x‖ ≤ L) :
      q f ≤ D * L := by
    apply (hq f).trans
    apply mul_le_mul_of_nonneg_left _ hD
    exact (smoothSeminorm_le_iff H _ l f L hL).mpr
      (fun k hk a x hx => ht k hk a ⟨x,hx⟩)
  have he : D * (R^r * C) * semin K m φ = D * M := mul_assoc _ _ _
  rw [he]
  constructor
  · apply test _ _ hM
    intro k hk a x
    have hh := bound hk a x (y,x.val) ⟨hb hy,rfl⟩ 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hh
    exact hh
  intro z hz
  have both {k : ℕ} (hk : k ≤ l) (a : Fin k → Fin n) (x : H) :=
    taylor (spS a hf) ((convex_closedBall (0 : perp c) b).prod
      (convex_singleton x.val)) hM (bound hk a x)
      (x := (y,x.val)) (y := (z,x.val)) ⟨hb hy,rfl⟩ ⟨hb hz,rfl⟩
  have hd (x : H) : (z,x.val) - (y,x.val) = (z-y,(0 : E n)) := by simp
  have hn : ‖(z-y,(0 : E n))‖ = ‖z-y‖ := by simp [Prod.norm_def]
  rw [mul_assoc D M, mul_assoc D M]
  constructor
  · apply test _ _ (by positivity)
    intro k hk a x
    rw [map_sub,ContinuousMap.sub_apply]
    have ht := (both hk a x).1
    rw [hd,hn] at ht
    exact ht
  · apply test _ _ (by positivity)
    intro k hk a x
    rw [map_sub,map_sub,ContinuousMap.sub_apply,ContinuousMap.sub_apply]
    have ht := (both hk a x).2
    rw [hd,hn,← spD a hf] at ht
    exact ht

private lemma nextJ (c : Direction n) (w : List (perp c)) (y : perp c)
    (φ : Smooth 1) (x : E n) (v : perp c) :
    (J c (v :: w) y φ).val x = fderiv ℝ (fun z => (J c w z φ).val x) y v := by
  have hf := angS ((smooth_global φ).comp (paramS c)) w
  exact (DFunLike.congr_fun (((hf.differentiable (by simp) (y,x)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x)).fderiv) v).symm

theorem cutoff : Expected.cutoff := by
  intro n T h χ _ c
  refine ⟨J c,fun _ _ _ => rfl,nextJ c,?_⟩
  intro A hA r l
  obtain ⟨D,hD,hq⟩ := P102.U4.smoothCutoffStage_bound χ l
  exact estimate c _ ⟨tsupport χ,χ.hasCompactSupport⟩ l D hD hq A hA r 1 zero_le_one

private def jMap (c : Direction n) (w : List (perp c)) (y : perp c) :
    Smooth 1 →L[ℂ] Smooth n := by
  have hd (u : List (perp c)) (φ : Smooth 1) (x : E n) :
      Differentiable ℝ (fun z => (J c u z φ).val x) :=
    ((angS ((smooth_global φ).comp (paramS c)) u).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  let L : Smooth 1 →ₗ[ℂ] Smooth n :=
    { toFun := J c w y
      map_add' := by
        intro φ ψ
        induction w generalizing y with
        | nil => rfl
        | cons v u ih =>
          apply Subtype.ext
          funext x
          change (J c (v::u) y (φ+ψ)).val x = (J c (v::u) y φ).val x + (J c (v::u) y ψ).val x
          simp only [nextJ,ih]
          exact DFunLike.congr_fun (fderiv_add (hd u φ x y) (hd u ψ x y)) v
      map_smul' := by
        intro a φ
        induction w generalizing y with
        | nil => rfl
        | cons v u ih =>
          apply Subtype.ext
          funext x
          change (J c (v::u) y (a • φ)).val x = a • (J c (v::u) y φ).val x
          simp only [nextJ,ih]
          exact DFunLike.congr_fun (fderiv_const_smul (hd u φ x y) a) v }
  refine ⟨L,?_⟩
  apply WithSeminorms.continuous_of_isBounded P102.U4.smoothFunctions_withSeminorms
    P102.U4.smoothFunctions_withSeminorms
  intro i
  obtain ⟨R,hR⟩ := (w.finite_toSet.image (fun v => ‖v‖)).bddAbove
  obtain ⟨K,m,C,hC,h⟩ := estimate c (semin i.1.val i.2) i.1.val i.2 1 zero_le_one
    (by simp) {y} isCompact_singleton w.length (max R 0) (le_max_right _ _)
  refine ⟨{(⟨K,subset_univ _⟩,m)},⟨C,hC⟩,?_⟩
  intro φ
  rw [Finset.sup_singleton]
  exact (h w rfl (fun v hv => (hR (mem_image_of_mem _ hv)).trans (le_max_left _ _))
    y rfl φ).1

private def increment (c : Direction n) (w : List (perp c)) (y : perp c)
    (φ : Smooth 1) : perp c →ₗ[ℝ] Smooth n where
  toFun v := J c (v::w) y φ
  map_add' u v := by
    apply Subtype.ext
    funext x
    change (J c ((u+v)::w) y φ).val x = (J c (u::w) y φ).val x + (J c (v::w) y φ).val x
    simp only [nextJ,map_add]
  map_smul' a v := by
    apply Subtype.ext
    funext x
    change (J c ((a • v)::w) y φ).val x = a • (J c (v::w) y φ).val x
    simp only [nextJ,map_smul]

theorem smooth : Expected.smooth := by
  intro n T h D hd c
  let L := compactExtension T h
  refine ⟨fun w y => L.comp (jMap c w y),?_,?_,?_⟩
  · intro y k
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨_,_,hp,_⟩ := hd (angularParam c y)
    obtain ⟨ψ,hψ,he,_⟩ := hp φ
    exact (congrArg L (show jMap c [] y φ = ψ from
      Subtype.ext (funext fun x => (hψ x).symm))).trans he.symm
  · intro w y φ
    exact ⟨(L.restrictScalars ℝ).toLinearMap.comp (increment c w y φ),fun _ => rfl⟩
  intro A hA r
  obtain ⟨χ,hχ⟩ := P102.U4.exists_supportCutoff T h
  obtain ⟨l,B,hB,hb⟩ := P102.U4.extensionUsingCutoff_bound T χ
  have hq (f : Smooth n) : ‖L f‖ ≤ B * semin ⟨tsupport χ,χ.hasCompactSupport⟩ l f := by
    rw [show L f = _ from (compactExtension_spec T h).2.2 χ hχ f]
    exact hb f
  obtain ⟨K,m,C,hC,he⟩ := estimate c (fun f => ‖L f‖) _ _ _ hB hq A hA r 1 zero_le_one
  refine ⟨K,m,C,hC,?_⟩
  intro w hw hv y hy φ
  have hh := he w hw hv y hy φ
  simp only [map_sub] at hh
  exact hh

open private Regular joint derivative sectionSmooth sphereInt avgDeriv avgSmooth evaluate
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
open P102.U4.FiniteJets

private lemma regTest {g : Direction n → ℝ → ℂ} (hg : smoothHyperplaneData g) :
    Regular g := by
  obtain ⟨t,U,hcover,hU⟩ := hg
  intro v
  obtain ⟨c,hc,hv⟩ := hcover v
  obtain ⟨_,_,hne,hchart⟩ := hU c hc
  have hv' : v ≠ c := by rintro rfl; exact hne (subset_closure hv)
  let e := stereographic (norm_eq_of_mem_sphere c)
  have he : angularParam c (e v) = v := e.left_inv hv'
  exact ⟨c,hv',hchart (e v) (show angularParam c (e v) ∈ closure (U c) by
    rw [he]; exact subset_closure hv)⟩

private lemma regCut {G : Direction n → E n → ℂ} (hG : Regular G)
    (χ : TestSpace (n := n) ⊤) : Regular (fun v x => G v x * χ x) := by
  intro v
  obtain ⟨c,hc,hs⟩ := hG v
  exact ⟨c,hc,fun x => (hs x).mul (χ.contDiff.comp contDiff_snd).contDiffAt⟩

private lemma averageWord [IsFiniteMeasure (surfaceMeasure n)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Direction n → E n → F} (hg : Regular G) {k : ℕ} (a : Fin k → E n) :
    Continuous (fun p : Direction n × E n => iteratedFDeriv ℝ k (G p.1) p.2 a) ∧
    ∀ x, iteratedFDeriv ℝ k (fun y => ∫ v, G v y ∂surfaceMeasure n) x a =
      ∫ v, iteratedFDeriv ℝ k (G v) x a ∂surfaceMeasure n := by
  induction k generalizing F with
  | zero => exact ⟨joint hg,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hc,he⟩ := ih (derivative hg) (Fin.init a)
    simp only [iteratedFDeriv_succ_apply_right]
    refine ⟨hc.clm_apply continuous_const,fun x => ?_⟩
    have hd : fderiv ℝ (fun y => ∫ v, G v y ∂surfaceMeasure n) =
        fun y => ∫ v, fderiv ℝ (G v) y ∂surfaceMeasure n :=
      funext fun y => (avgDeriv hg y).fderiv
    rw [hd,he x,ContinuousLinearMap.integral_apply]
    exact sphereInt (hc.comp (continuous_id.prodMk continuous_const))

private lemma averageCut [IsFiniteMeasure (surfaceMeasure n)]
    (T : Dist n) (h : IsCompact (relativeSupport T)) (f : Direction n → Smooth n)
    (hf : Regular (fun v => (f v).val)) (ψ : Smooth n)
    (hψ : ∀ x, ψ.val x = ∫ v, (f v).val x ∂surfaceMeasure n) :
    Integrable (fun v => compactExtension T h (f v)) (surfaceMeasure n) ∧
    (∫ v, compactExtension T h (f v) ∂surfaceMeasure n) = compactExtension T h ψ := by
  obtain ⟨χ,hχ⟩ := P102.U4.exists_supportCutoff T h
  let K : Compacts (E n) := ⟨tsupport χ,χ.hasCompactSupport⟩
  obtain ⟨m,L,hL⟩ := distribution_factorization ℂ T K χ.tsupport_subset
  let j := fun u : Smooth n => jet ℂ K m (P102.U4.smoothCutoffStage χ u)
  have hp (u : Smooth n) : compactExtension T h u = L (j u) :=
    ((compactExtension_spec T h).2.2 χ hχ u).trans (hL (P102.U4.smoothCutoffStage χ u)).symm
  have hw (a : Word n m) := averageWord (regCut hf χ) (fun i => coordinateVector n (a.2 i))
  have hi : Integrable (fun v => j (f v)) (surfaceMeasure n) := by
    apply sphereInt
    apply continuous_pi
    intro a
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hw a).1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hj : j ψ = ∫ v, j (f v) ∂surfaceMeasure n := by
    funext a
    ext x
    let A : Jets ℂ K m →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj a)
    change _ = A (∫ v, j (f v) ∂surfaceMeasure n)
    rw [← A.integral_comp_comm hi]
    have he : (fun y => ψ.val y * χ y) =
        fun y => ∫ v, (f v).val y * χ y ∂surfaceMeasure n := by
      funext y
      rw [hψ,integral_mul_const]
    change iteratedFDeriv ℝ a.1.val (fun y => ψ.val y * χ y) x.val
      (fun i => coordinateVector n (a.2 i)) = _
    rw [he]
    exact (hw a).2 x.val
  simp only [hp]
  exact ⟨L.integrable_comp hi, (L.integral_comp_comm hi).trans (congrArg L hj.symm)⟩

theorem interchange : Expected.interchange := by
  intro n hn T h D hd g hg
  have : NeZero n := ⟨by omega⟩
  have := (PolarVolume.sphere n).1
  have hg' := regTest hg
  have he := evaluate hg'
  let proj : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let φ : Direction n → Smooth 1 := fun v =>
    ⟨g v ∘ proj, ((sectionSmooth hg' v).comp proj.contDiff).contDiffOn,
      fun _ hx => (hx trivial).elim⟩
  let f : Direction n → Smooth n := fun v =>
    ⟨fun x => g v (dot x v.val), (sectionSmooth he v).contDiffOn,
      fun _ hx => (hx trivial).elim⟩
  let ψ : Smooth n := ⟨backprojection g, (contDiff_infty.mpr (avgSmooth he)).contDiffOn,
    fun _ hx => (hx trivial).elim⟩
  choose k hk using hd
  refine ⟨φ,ψ,k,fun _ _ => rfl,rfl,?_⟩
  have eq : (fun v => compactExtension (D v) (k v) (φ v)) =
      fun v => compactExtension T h (f v) := by
    funext v
    obtain ⟨u,hu,hu',_⟩ := (hk v).2.1 (φ v)
    exact hu'.trans (congrArg (compactExtension T h)
      (show u = f v from Subtype.ext (funext fun x => hu x)))
  rw [eq]
  exact averageCut T h f he ψ (fun _ => rfl)

end JointExpansions.AN16.ProjectionSmooth
