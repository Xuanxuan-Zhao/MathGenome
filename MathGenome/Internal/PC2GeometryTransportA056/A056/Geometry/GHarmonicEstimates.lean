import Mathlib.Algebra.QuadraticDiscriminant
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonicEstimates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonicBasis
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRotationDerivatives
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open MeasureTheory MvPolynomial
open scoped ContDiff
namespace A056.Geometry.GHarmonicEstimates
open GHarmonicEstimatesSpec GRotationDerivatives
open private cts prodInt expand from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRotationDerivatives
variable {n l k : ℕ} {f g Y Z : UnitSphere n → ℝ}
local instance : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
local instance : (σ n).IsOpenPosMeasure := by unfold σ; infer_instance

theorem harmonicSmooth (h : Y ∈ sphericalHarmonics n l) : SphereSmooth Y := by
  obtain ⟨P, hp, rfl⟩ := h
  clear hp
  intro u
  refine ⟨fun x => aeval (fun i => x i) P, Set.univ, isOpen_univ, Set.mem_univ _, ?_, fun _ _ => rfl⟩
  apply ContDiff.contDiffOn
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact contDiff_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact hP.mul (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff

private lemma plus (hf : SphereSmooth f) (hg : SphereSmooth g) : SphereSmooth (f + g) := by
  intro u
  obtain ⟨F,U,o,a,d,e⟩ := hf u
  obtain ⟨G,V,p,b,c,r⟩ := hg u
  exact ⟨F+G, U ∩ V, o.inter p, ⟨a,b⟩, (d.mono Set.inter_subset_left).add
    (c.mono Set.inter_subset_right), fun v h => congrArg₂ (· + ·) (e v h.1) (r v h.2)⟩

private lemma scale (a : ℝ) (hf : SphereSmooth f) : SphereSmooth (a • f) := by
  intro u
  obtain ⟨F,U,o,b,d,e⟩ := hf u
  exact ⟨fun x => a * F x,U,o,b,contDiffOn_const.mul d, fun v h => congrArg (a * ·) (e v h)⟩

private lemma sums {ι : Type} (s : Finset ι) (a : ι → UnitSphere n → ℝ)
    (ha : ∀ i, SphereSmooth (a i)) : SphereSmooth (fun u => ∑ i ∈ s, a i u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => ⟨fun _ => 0, Set.univ, isOpen_univ, trivial, contDiffOn_const, fun _ _ => rfl⟩
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact plus (ha i) ih

lemma shiftedSmooth (hf : SphereSmooth f) : SphereSmooth (shifted f) := by
  have h : SphereSmooth (sphereLaplacian f) :=
    sums _ _ fun i => sums _ _ fun j => smooth i j (smooth i j hf)
  simpa [shifted, sub_eq_add_neg] using plus hf (scale (-1) h)

private def B (f g : UnitSphere n → ℝ) := ∫ u, f u * g u ∂σ n
private lemma comm (f g : UnitSphere n → ℝ) : B f g = B g f := by simp [B, mul_comm]
private lemma pos (f : UnitSphere n → ℝ) : 0 ≤ B f f :=
  integral_nonneg fun _ => mul_self_nonneg _
private lemma addB (hf : SphereSmooth f) (hg : SphereSmooth g) (h : SphereSmooth Y) :
    B (f + g) Y = B f Y + B g Y := by
  simp only [B, Pi.add_apply, add_mul]
  exact integral_add (prodInt hf h) (prodInt hg h)
private lemma smulB (a : ℝ) (f g : UnitSphere n → ℝ) : B (a • f) g = a * B f g := by
  simp only [B, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
private lemma subB (hf : SphereSmooth f) (hg : SphereSmooth g) (h : SphereSmooth Y) :
    B (f - g) Y = B f Y - B g Y := by
  simp only [B, Pi.sub_apply, sub_mul]
  exact integral_sub (prodInt hf h) (prodInt hg h)

lemma norm_sq (f : UnitSphere n → ℝ) : surfaceNorm f ^ 2 = B f f := Real.sq_sqrt (pos f)

private lemma cs (hf : SphereSmooth f) (hg : SphereSmooth g) :
    |B f g| ≤ surfaceNorm f * surfaceNorm g := by
  have h : ∀ x : ℝ, 0 ≤ B f f * (x*x) + 2 * B f g * x + B g g := by
    intro x
    have p := pos (x • f + g)
    rw [addB (scale x hf) hg (plus (scale x hf) hg), smulB, comm f, comm g,
      addB (scale x hf) hg hf, addB (scale x hf) hg hg, smulB, smulB, comm g f] at p
    linarith
  have q := discrim_le_zero h
  unfold discrim at q
  apply le_of_sq_le_sq _ (by unfold surfaceNorm; positivity)
  rw [sq_abs, mul_pow, norm_sq, norm_sq]
  linarith

lemma eigen_nonneg (hn : 2 ≤ n) (l : ℕ) : 0 ≤ eigenvalue n l := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) l)])

private lemma lapB (hf : SphereSmooth f) (hy : Y ∈ sphericalHarmonics n l) :
    B (sphereLaplacian f) Y = -eigenvalue n l * B f Y := by
  change (∫ u, sphereLaplacian f u * Y u ∂σ n) = _
  rw [symmetric hf (harmonicSmooth hy)]
  unfold B eigenvalue
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [eigen hy]; ring

theorem orthogonality : GHarmonicEstimatesSpec.orthogonality := by
  intro n hn l k h Y Z hy hz
  have a := lapB (harmonicSmooth hy) hz
  have e : sphereLaplacian Y = (-eigenvalue n l) • Y := funext (eigen hy)
  rw [e, smulB, ← sub_eq_zero, ← sub_mul] at a
  have m : StrictMono (eigenvalue n) := by
    intro i j ij
    have h1 : (i : ℝ) < j := by exact_mod_cast ij
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold eigenvalue
    nlinarith [mul_pos (sub_pos.mpr h1)
      (show (0 : ℝ) < j + i + n - 2 by linarith [(Nat.cast_nonneg (α := ℝ) i)])]
  exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (mt neg_inj.mp (m.injective.ne h)))

private abbrev H (n l : ℕ) := ↥(sphericalHarmonics n l)
private def functional (l : ℕ) (hf : SphereSmooth f) : Module.Dual ℝ (H n l) where
  toFun y := B y.val f
  map_add' y z := addB (harmonicSmooth y.property) (harmonicSmooth z.property) hf
  map_smul' a y := smulB a y.val f

private def gram (n l : ℕ) : H n l →ₗ[ℝ] Module.Dual ℝ (H n l) where
  toFun y := functional l (harmonicSmooth y.property)
  map_add' y z := by
    ext w
    change B w.val (y.val + z.val) = B w.val y.val + B w.val z.val
    rw [comm, addB (harmonicSmooth y.property) (harmonicSmooth z.property)
      (harmonicSmooth w.property), comm y.val, comm z.val]
  map_smul' a y := by
    ext w
    change B w.val (a • y.val) = a * B w.val y.val
    rw [comm, smulB, comm]

private lemma surj (hn : 2 ≤ n) (l : ℕ) : Function.Surjective (gram n l) := by
  letI : FiniteDimensional ℝ (H n l) := (GHarmonicBasis.dimension hn l).1
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  have h := harmonicSmooth y.property
  have e : B y.val y.val = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hy) y
  have a := (integral_eq_zero_iff_of_nonneg (fun u => mul_self_nonneg (y.val u))
    (prodInt h h)).mp e
  have b := (Continuous.ae_eq_iff_eq (σ n) ((cts h).mul (cts h)) continuous_zero).mp a
  apply Subtype.ext
  funext u
  exact mul_self_eq_zero.mp (congrFun b u)

theorem projection : GHarmonicEstimatesSpec.projection := by
  intro n hn l h hh
  obtain ⟨y,e⟩ := surj hn l (functional l hh)
  have hy := harmonicSmooth y.property
  refine ⟨y.val, (cts hh).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    y.property, (cts hy).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  intro z hz
  change B (h - y.val) z = 0
  rw [subB hh hy (harmonicSmooth hz), comm h, comm y.val, sub_eq_zero]
  exact DFunLike.congr_fun e.symm ⟨z,hz⟩

theorem decay : GHarmonicEstimatesSpec.decay := by
  intro n hn l h Y hh hp M
  have hy := harmonicSmooth hp.2.1
  have h0 : B (h - Y) Y = 0 := hp.2.2.2 Y hp.2.1
  rw [subB hh hy hy, sub_eq_zero] at h0
  have hi : SphereSmooth (shifted^[M] h) ∧
      B (shifted^[M] h) Y = (1 + eigenvalue n l)^M * B Y Y := by
    induction M with
    | zero => exact ⟨hh, by simpa using h0⟩
    | succ M ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨shiftedSmooth ih.1, ?_⟩
      have hd : SphereSmooth (sphereLaplacian (shifted^[M] h)) :=
        sums _ _ fun i => sums _ _ fun j => smooth i j (smooth i j ih.1)
      rw [shifted, subB ih.1 hd hy, lapB ih.1 hp.2.1, ih.2, pow_succ]; ring
  have p := eigen_nonneg hn l
  rw [le_inv_mul_iff₀ (by positivity)]
  by_cases hz : surfaceNorm Y = 0
  · rw [hz, mul_zero]; exact Real.sqrt_nonneg _
  apply le_of_mul_le_mul_right _ (show 0 < surfaceNorm Y from lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))
  rw [mul_assoc, ← sq, norm_sq, ← hi.2]
  exact (le_abs_self _).trans (cs hi.1 hy)

private def evalAt (l : ℕ) (u : UnitSphere n) : Module.Dual ℝ (H n l) where
  toFun y := y.val u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pointwise (hn : 2 ≤ n) (hy : Y ∈ sphericalHarmonics n l) (u : UnitSphere n) :
    ‖Y u‖ ≤ Real.sqrt ((Module.finrank ℝ (H n l) : ℝ) / (n * (κ n).toReal)) *
      surfaceNorm Y := by
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : FiniteDimensional ℝ (H n l) := (GHarmonicBasis.dimension hn l).1
  choose K hK using fun v : UnitSphere n => surj hn l (evalAt l v)
  have rep (v : UnitSphere n) (y : H n l) : B y.val (K v).val = y.val v :=
    DFunLike.congr_fun (hK v) y
  have bound (v : UnitSphere n) (y : H n l) :
      ‖y.val v‖ ≤ surfaceNorm y.val * surfaceNorm (K v).val := by
    rw [Real.norm_eq_abs, ← rep]
    exact cs (harmonicSmooth y.property) (harmonicSmooth (K v).property)
  have mono (v w : UnitSphere n) : (K v).val v ≤ (K w).val w := by
    obtain ⟨r,hr⟩ : ∃ r : O n, rotateSphere w r = v :=
      ⟨_, Subtype.ext (Submodule.reflection_sub (v := w.val) (w := v.val) (by simp))⟩
    let y : H n l := ⟨_, GHarmonicBasis.orthogonal hn (K v).property r⟩
    have e : y.val w = (K v).val v := congrArg (K v).val hr
    have h := harmonicSmooth (K v).property
    have m : Measurable (fun x => rotateSphere x r) :=
      ((r.continuous.comp continuous_subtype_val).subtype_mk _).measurable
    have a := integral_map (μ := σ n) m.aemeasurable
      (f := fun x => (K v).val x * (K v).val x) ((cts h).mul (cts h)).aestronglyMeasurable
    rw [surface_invariant] at a
    have b : surfaceNorm y.val = surfaceNorm (K v).val := congrArg Real.sqrt a.symm
    have c := bound w y
    rw [e, b, Real.norm_eq_abs] at c
    have d := (le_abs_self _).trans c
    nlinarith [norm_sq (K v).val, norm_sq (K w).val, rep v (K v), rep w (K w),
      sq_nonneg (surfaceNorm (K v).val - surfaceNorm (K w).val)]
  let b := Module.finBasis ℝ (H n l)
  choose D hD using fun i => surj hn l (b.dualBasis i)
  have diag (v : UnitSphere n) : (K u).val u = ∑ i, (D i).val v * (b i).val v := by
    have coord (i) : (b.repr (K v)) i = (D i).val v := by
      rw [← b.dualBasis_apply, ← hD]
      change B (K v).val (D i).val = _
      rw [comm, rep]
    have q := congrArg (evalAt l v) (b.sum_repr (K v))
    simp only [map_sum, map_smul, coord, smul_eq_mul] at q
    exact (le_antisymm (mono u v) (mono v u)).trans q.symm
  have trace : (∫ _ : UnitSphere n, (K u).val u ∂σ n) =
      (Module.finrank ℝ (H n l) : ℝ) := by
    rw [show (fun _ : UnitSphere n => (K u).val u) =
      (fun v => ∑ i, (D i).val v * (b i).val v) from funext diag,
      integral_finsetSum _ (fun i _ => prodInt (harmonicSmooth (D i).property)
        (harmonicSmooth (b i).property))]
    have each (i) : (∫ v, (D i).val v * (b i).val v ∂σ n) = 1 := by
      change B (D i).val (b i).val = 1
      rw [comm]
      change gram n l (D i) (b i) = 1
      rw [hD, b.dualBasis_apply_self, if_pos rfl]
    simp [each]
  have mass : (σ n).real Set.univ = (n : ℝ) * (κ n).toReal := by
    rw [Measure.real, surface_eq, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have mp : 0 < (σ n).real Set.univ :=
    ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos (σ n) ⟨u, trivial⟩))
      (measure_ne_top _ _)
  rw [integral_const, smul_eq_mul, mass] at trace
  rw [mass] at mp
  have eq : B (K u).val (K u).val = (Module.finrank ℝ (H n l) : ℝ) / (n * (κ n).toReal) := by
    rw [rep, eq_div_iff mp.ne', mul_comm]; exact trace
  rw [← eq, mul_comm]
  exact bound u ⟨Y,hy⟩

lemma energy (hy : Y ∈ sphericalHarmonics n l) (i j : Fin n) :
    surfaceNorm (rotationDerivative i j Y) ≤ Real.sqrt (eigenvalue n l) * surfaceNorm Y := by
  have h := harmonicSmooth hy
  let A (a b : Fin n) := B (rotationDerivative a b Y) (rotationDerivative a b Y)
  have total : (∑ a, ∑ b ∈ Finset.Ioi a, A a b) = eigenvalue n l * B Y Y := by
    have q := lapB h hy
    change (∫ u, sphereLaplacian Y u * Y u ∂σ n) = _ at q
    rw [expand h h] at q
    have e (a b : Fin n) := skew a b (smooth a b h) h
    simp only [e, Finset.sum_neg_distrib, neg_mul, neg_inj] at q
    exact q
  have one (a b : Fin n) (hab : a < b) : A a b ≤ eigenvalue n l * B Y Y := by
    rw [← total]
    exact (Finset.single_le_sum (f := A a) (fun _ _ => pos _)
      (Finset.mem_Ioi.mpr hab)).trans
        (Finset.single_le_sum (f := fun c => ∑ d ∈ Finset.Ioi c, A c d)
          (fun _ _ => Finset.sum_nonneg fun _ _ => pos _) (Finset.mem_univ a))
  have q : A i j ≤ eigenvalue n l * B Y Y := by
    rcases lt_trichotomy i j with hij|hij|hij
    · exact one i j hij
    · subst j
      rw [← total]
      have z : A i i = 0 := by simp [A, B, rotationDerivative]
      rw [z]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _
    · have e : A i j = A j i := by
        unfold A B
        apply integral_congr_ae
        filter_upwards with u
        simp only [rotationDerivative]
        ring
      rw [e]; exact one j i hij
  have r := Real.sqrt_le_sqrt q
  rw [Real.sqrt_mul' _ (pos Y)] at r
  exact r

theorem uniform : GHarmonicEstimatesSpec.uniform := by
  intro n hn l Y hy L u
  have p := eigen_nonneg hn l
  have aux : ∀ L : List (Fin n × Fin n),
      let Z := L.foldr (fun ij g => rotationDerivative ij.1 ij.2 g) Y
      Z ∈ sphericalHarmonics n l ∧
      surfaceNorm Z ≤ Real.sqrt (1 + eigenvalue n l)^L.length * surfaceNorm Y := by
    intro L
    induction L with
    | nil => exact ⟨hy, by simp⟩
    | cons a L ih =>
      dsimp only [List.foldr, List.length_cons] at *
      refine ⟨GHarmonicBasis.infinitesimal hn ih.1 a.1 a.2, ?_⟩
      rw [pow_succ', mul_assoc]
      exact (energy ih.1 a.1 a.2).trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
        ih.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_assoc]
  exact (pointwise hn (aux L).1 u).trans (mul_le_mul_of_nonneg_left (aux L).2 (Real.sqrt_nonneg _))

end A056.Geometry.GHarmonicEstimates
