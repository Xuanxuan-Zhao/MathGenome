import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieGeneric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieImmersion

noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieGeneric
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec
open RelativeCore hiding atCore collar
open MovieImmersion JointTopology.Homotopy
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
local instance : NeZero true.toNat := ⟨by decide⟩
local instance : Subsingleton (Fin true.toNat) := inferInstanceAs (Subsingleton (Fin 1))
abbrev J := JetSpec.Time true
def chartInput (k : ℕ) (z : J × roundSphere k) : ℝ × T k :=
  (z.1 0,pt ((sphereCoordinates k).symm z.2))
def restrict {M : Manifold} (F : Family M k m) : Film M k m :=
  fun i => F i ∘ chartInput k

lemma chartSmooth (k : ℕ) :
    ContMDiff (MultiJet.slabModel true (roundSphere k)) 𝓘(ℝ,ℝ × T k) ∞ (chartInput k) := by
  have h : ContMDiff 𝓘(ℝ,J) 𝓘(ℝ,ℝ) ∞ (fun t : J => t 0) :=
    contMDiff_iff_contDiff.mpr (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin true.toNat => ℝ) 0).contDiff
  intro z
  exact ((h.comp contMDiff_fst) z).prodMk_space
    (((inverse_coords_smooth k).comp contMDiff_snd z).prodMk_space contMDiffAt_const)

lemma chart_eq (s : Time) (y : S k) :
    chartInput k (clockVal s.val,sphereCoordinates k y) = (s.val,pt y) := by
  simp [chartInput,clockVal]

variable {F : Family P.M k m}
lemma admissible (h : regular (P := P) F) : JetSpec.Admissible (restrict F) := by
  intro i
  have smooth (t : J) (ht : t ∈ JetSpec.cube true) (z : roundSphere k) :=
    (h i ⟨t 0,ht.1 0,ht.2 0⟩ ((sphereCoordinates k).symm z)).1
  refine ⟨fun z hz => ((smooth z.1 hz.1 z.2).comp z (f := chartInput k)
    (chartSmooth k z)).contMDiffWithinAt,?_⟩
  intro t ht
  exact ⟨fun z => ((smooth t ht z).comp (t,z) (f := chartInput k)
    (chartSmooth k _)).comp z (contMDiffAt_const.prodMk contMDiffAt_id),
    fun z => (h i ⟨t 0,ht.1 0,ht.2 0⟩ _).2.1⟩

abbrev coords (b : Branch k m) := sphereCoordinates k b.2
lemma value (s : Time) (a : Branch k m) :
    restrict F a.1 (clockVal s.val,coords a) = atCore (P := P) F s a := by
  unfold restrict coords
  rw [Function.comp_apply,chart_eq]
  rfl

lemma slots {δ : ℝ} (hg : JetSpec.General (ends k m δ) 3 (restrict F))
    (s : Time) (hs : δ < s.val ∧ s.val < 1-δ)
    {q : ℕ} (hq : q ≤ 3) (b : Fin q → Branch k m) (hi : Function.Injective b)
    (he : ∀ j l, atCore (P := P) F s (b j) = atCore (P := P) F s (b l))
    (a : Fin q → JetSpec.E P.M) :
    ∃ (u : J) (w : JetSpec.E P.M) (v : Fin q → Fin k → ℝ), ∀ j,
      JetSpec.velocity (restrict F) (clockVal s.val) (b j).1 (coords (b j)) u (v j) =
        a j + w := by
  have test := hg _ (clock_mem s) q hq (fun j => (b j).1) (fun j => coords (b j))
  have inj : Function.Injective (fun j => (⟨(b j).1,coords (b j)⟩ : Σ i, domains k m i)) := by
    intro j l h
    apply hi
    exact Prod.ext (congrArg Sigma.fst h) ((sphereCoordinates k).injective
      (congrArg (fun z : Σ i, domains k m i => (z.2 : roundSphere k)) h))
  have t := test inj (fun j l => (value (P := P) s (b j)).trans
    ((he j l).trans (value (P := P) s (b l)).symm)) ∅
  have r := t (by
    intro a h
    refine ⟨0,0,0,fun j hj => ?_⟩
    change s.val ≤ δ ∨ 1-δ ≤ s.val at hj
    exact False.elim (hj.elim (not_le.mpr hs.1) (not_le.mpr hs.2)))
  obtain ⟨u,w,v,hv⟩ := r a 0
  exact ⟨u,w,v,fun j => (hv j trivial).1⟩

/-- At a triple the three independent target velocities would be covered by one
shared clock, three spatial velocities and one common translation. -/
lemma triple {δ : ℝ} (hg : JetSpec.General (ends k m δ) 3 (restrict F))
    (s : Time) (hs : δ < s.val ∧ s.val < 1-δ)
    (b : Fin 3 → Branch k m) (hi : Function.Injective b)
    (he : ∀ j l, atCore (P := P) F s (b j) = atCore (P := P) F s (b l)) : False := by
  let D := J × JetSpec.E P.M × (Fin 3 → Fin k → ℝ)
  let U : D →ₗ[ℝ] J := LinearMap.fst _ _ _
  let W : D →ₗ[ℝ] JetSpec.E P.M := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
  let V (j : Fin 3) : D →ₗ[ℝ] (Fin k → ℝ) :=
    (LinearMap.proj j).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  let R (j : Fin 3) : J →ₗ[ℝ] JetSpec.E P.M :=
    (mfderivWithin 𝓘(ℝ,J) P.M.model
      (fun t => restrict F (b j).1 (t,coords (b j))) (JetSpec.cube true) (clockVal s.val)).toLinearMap
  let L : D →ₗ[ℝ] (Fin 3 → JetSpec.E P.M) :=
    LinearMap.pi fun j => (R j).comp U +
      (JetSpec.spatial (restrict F) (clockVal s.val) (b j).1 (coords (b j))).comp (V j) - W
  have sur : Function.Surjective L := by
    intro a
    obtain ⟨u,w,v,h⟩ := slots hg s hs le_rfl b hi he a
    exact ⟨(u,w,v),funext fun j => sub_eq_of_eq_add (h j)⟩
  have lt := LinearMap.finrank_le_finrank_of_surjective sur
  simp [D,Module.finrank_prod,Module.finrank_pi_fintype,J,JetSpec.Time,JetSpec.E,P.dim] at lt
  omega

lemma free {δ : ℝ} {A B : ListData P x d m}
    (ha : ∀ s : Time, s.val ≤ δ → collar (P := P) F A s)
    (hb : ∀ s : Time, 1-δ ≤ s.val → collar (P := P) F B s)
    {s : Time} {a b : Branch k m} (h : double (P := P) F s a b) :
    δ < s.val ∧ s.val < 1-δ := by
  have dis (D : ListData P x d m) (hd : collar (P := P) F D s) : False := by
    have e : foot D a.1 a.2 = foot D b.1 b.2 :=
      (hd a.1 a.2).1.symm.trans (h.2.trans (hd b.1 b.2).1)
    have eq := D.disjoint (a₁ := (a.1,a.2,center _)) (a₂ := (b.1,b.2,center _)) e
    exact h.1 (congrArg (fun z => (z.1,z.2.1)) eq)
  exact ⟨lt_of_not_ge (fun h => dis A (ha s h)),lt_of_not_ge (fun h => dis B (hb s h))⟩

lemma chartDeriv (s : Time) (y : S k) (u : J) (v : Fin k → ℝ) :
    ∃ w : N k, inner ℝ y.val w = 0 ∧
    mfderiv (MultiJet.slabModel true (roundSphere k)) 𝓘(ℝ,ℝ × T k) (chartInput k)
      (clockVal s.val,sphereCoordinates k y) (u,v) = (u 0,w,0) := by
  let z := (clockVal s.val,sphereCoordinates k y)
  let I := MultiJet.slabModel true (roundSphere k)
  let L := mfderiv I 𝓘(ℝ,ℝ × T k) (chartInput k) z
  have d := (chartSmooth k z).mdifferentiableAt (by simp)
  have proj {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (A : ℝ × T k →L[ℝ] W) :
      mfderiv I 𝓘(ℝ,W) (A ∘ chartInput k) z (u,v) = A (L (u,v)) := by
    rw [mfderiv_comp z A.differentiableAt.mdifferentiableAt d,mfderiv_eq_fderiv,
      A.hasFDerivAt.fderiv]
    rfl
  let B : J →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have t := proj (ContinuousLinearMap.fst ℝ ℝ (T k))
  change mfderiv I 𝓘(ℝ,ℝ) (B ∘ Prod.fst) z (u,v) = (L (u,v)).1 at t
  rw [mfderiv_comp z B.differentiableAt.mdifferentiableAt
    mdifferentiableAt_fst,mfderiv_fst,mfderiv_eq_fderiv,B.hasFDerivAt.fderiv] at t
  have e := proj ((ContinuousLinearMap.snd ℝ (N k) (N k)).comp (ContinuousLinearMap.snd ℝ ℝ (T k)))
  change mfderiv I 𝓘(ℝ,N k) (fun _ => 0) z (u,v) = (L (u,v)).2.2 at e
  rw [mfderiv_const] at e
  refine ⟨(L (u,v)).2.1,?_,Prod.ext t.symm (Prod.ext rfl e.symm)⟩
  let A := (ContinuousLinearMap.fst ℝ (N k) (N k)).comp (ContinuousLinearMap.snd ℝ ℝ (T k))
  let g := A ∘ chartInput k
  have ge : g z = y.val := by unfold g z; rw [Function.comp_apply,chart_eq]; rfl
  have c : (fun a : N k => ‖a‖^2) ∘ g = fun _ => (1 : ℝ) := by
    funext p
    change ‖((sphereCoordinates k).symm p.2).val‖^2 = 1
    rw [mem_sphere_zero_iff_norm.mp (Subtype.property _),one_pow]
  have dz : MDifferentiableAt I 𝓘(ℝ,N k) g z :=
    A.differentiableAt.mdifferentiableAt.comp z d
  have h := mfderiv_comp z (f := g) (g := fun a : N k => ‖a‖^2)
    (hasStrictFDerivAt_norm_sq (g z)).hasFDerivAt.differentiableAt.mdifferentiableAt dz
  rw [c,mfderiv_const,mfderiv_eq_fderiv] at h
  have hh := DFunLike.congr_fun h (u,v)
  change (0 : ℝ) = fderiv ℝ (fun a : N k => ‖a‖^2) (g z) (mfderiv I 𝓘(ℝ,N k) g z (u,v)) at hh
  rw [fderiv_norm_sq_apply,ge] at hh
  change (0 : ℝ) = (2 : ℕ) • inner ℝ y.val (mfderiv I 𝓘(ℝ,N k) (A ∘ chartInput k) z (u,v)) at hh
  rw [proj A,two_smul] at hh
  change inner ℝ y.val (A (L (u,v))) = 0
  linarith

def embD (P : Representative (2*k+1) ξ) (z : P.M) :
    JetSpec.E P.M →ₗ[ℝ] V P.b.ambient := derivative P.M P.b.emb z

lemma velocity (h : regular (P := P) F) (s : Time) (hs : s.val ∈ Ioo (0:ℝ) 1)
    (a : Branch k m) (u : J) (v : Fin k → ℝ) :
    ∃ w : N k, inner ℝ a.2.val w = 0 ∧
    fderiv ℝ (P.b.emb ∘ F a.1) (s.val,pt a.2) (u 0,w,0) =
      embD P (atCore (P := P) F s a)
        (JetSpec.velocity (restrict F) (clockVal s.val) a.1 (coords a) u v) := by
  let z := (clockVal s.val,coords a)
  have ce : chartInput k z = (s.val,pt a.2) := chart_eq s a.2
  have df := (h a.1 s a.2).1.mdifferentiableAt (by simp)
  have dc := (chartSmooth k z).mdifferentiableAt (by simp)
  have dg : MDifferentiableAt 𝓘(ℝ,ℝ × T k) P.M.model (F a.1) (chartInput k z) := ce.symm ▸ df
  obtain ⟨w,hw,ew⟩ := chartDeriv s a.2 u v
  refine ⟨w,hw,?_⟩
  have ev := MultiJet.velocity_eq (restrict F) a.1 z.1 z.2 (cube_open hs) (dg.comp z dc) (u,v)
  have ee : JetSpec.velocity (restrict F) (clockVal s.val) a.1 (coords a) u v =
      @id (JetSpec.E P.M) (mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (F a.1)
        (s.val,pt a.2) (u 0,w,0)) := by
    refine ev.trans ?_
    unfold restrict
    rw [mfderiv_comp z dg dc]
    change @id (JetSpec.E P.M) (mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (F a.1) (chartInput k z) (mfderiv (MultiJet.slabModel true (roundSphere k)) 𝓘(ℝ,ℝ × T k) (chartInput k) (clockVal s.val,sphereCoordinates k a.2) (u,v))) = _
    erw [ew]
    change @id (JetSpec.E P.M) (mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (F a.1)
      (chartInput k z) (u 0,w,0)) = _
    rw [ce]
  rw [ee]
  have e := mfderiv_comp (s.val,pt a.2) (P.b.regular.1.mdifferentiable (by simp) _) df
  rw [mfderiv_eq_fderiv] at e
  exact DFunLike.congr_fun e (u 0,w,0)

def spans (P : Representative (2*k+1) ξ) (F : Family P.M k m) (s : Time) (a b : Branch k m) :=
  ∀ w : JetSpec.E P.M, ∃ (r : ℝ) (u v : N k),
    inner ℝ a.2.val u = 0 ∧ inner ℝ b.2.val v = 0 ∧
    fderiv ℝ (P.b.emb ∘ F a.1) (s.val,pt a.2) (r,u,0) -
      fderiv ℝ (P.b.emb ∘ F b.1) (s.val,pt b.2) (r,v,0) =
      embD P (atCore (P := P) F s a) w

lemma pair {δ : ℝ} (hδ : 0 < δ) (hr : regular (P := P) F)
    (hg : JetSpec.General (ends k m δ) 3 (restrict F))
    {s : Time} (hs : δ < s.val ∧ s.val < 1-δ)
    {a b : Branch k m} (h : double (P := P) F s a b) : spans P F s a b := by
  have ht : s.val ∈ Ioo (0:ℝ) 1 := ⟨hδ.trans hs.1,hs.2.trans (sub_lt_self _ hδ)⟩
  intro w
  have inj : Function.Injective ![a,b] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h.1,Ne.symm h.1]
  obtain ⟨u,z,v,hv⟩ := slots hg s hs (by decide : 2 ≤ 3) _ inj
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [h.2]) ![w,0]
  obtain ⟨p,hp,ep⟩ := velocity hr s ht a u (v 0)
  obtain ⟨q,hq,eq⟩ := velocity hr s ht b u (v 1)
  refine ⟨u 0,p,q,hp,hq,?_⟩
  rw [ep,eq,← h.2,← map_sub]
  congr 1
  exact (congrArg₂ (· - ·) (hv 0) (hv 1)).trans (by simp)

section
variable {D W G Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ G] in
/-- Recover injectivity in equal dimensions after imposing the constraints
and projecting the ambient difference onto the embedded tangent plane. -/
lemma augmented (C : D →ₗ[ℝ] W) (L : D →ₗ[ℝ] G) (A : Y →ₗ[ℝ] G)
    (dim : Module.finrank ℝ D = Module.finrank ℝ (W × Y))
    (hc : Function.Surjective C) (ha : Function.Injective A)
    (hl : ∀ y, ∃ d, C d = 0 ∧ L d = A y) :
    Function.Injective (C.prod L) := by
  obtain ⟨B,hb⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have inj : Function.Injective (C.prod (B.comp L)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr
    rintro ⟨w,y⟩
    obtain ⟨d,hd⟩ := hc w
    obtain ⟨e,he,he'⟩ := hl (y - B (L d))
    have h (z : Y) : B (A z) = z := DFunLike.congr_fun hb z
    exact ⟨d+e,Prod.ext (by simp [hd,he]) (by simp [he',h])⟩
  intro a b e
  have h₁ : C a = C b := congrArg Prod.fst e
  have h₂ : L a = L b := congrArg Prod.snd e
  exact inj (Prod.ext h₁ (congrArg B h₂))

omit [FiniteDimensional ℝ D] in
lemma normDiff (L : D →L[ℝ] N k) (z v : D) :
    fderiv ℝ (fun p => ‖L p‖^2) z v = 2 * inner ℝ (L z) (L v) := by
  have a := (hasStrictFDerivAt_norm_sq (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [show fderiv ℝ (fun p => ‖L p‖^2) z = _ from a.fderiv]
  simp [two_smul,two_mul]
end

abbrev Dom (k : ℕ) := ℝ × T k
abbrev first (k : ℕ) := ContinuousLinearMap.fst ℝ ℝ (T k)
abbrev left (k : ℕ) :=
  (ContinuousLinearMap.fst ℝ (N k) (N k)).comp (ContinuousLinearMap.snd ℝ ℝ (T k))
abbrev right (k : ℕ) :=
  (ContinuousLinearMap.snd ℝ (N k) (N k)).comp (ContinuousLinearMap.snd ℝ ℝ (T k))
def track {n : ℕ} (g : Dom k → V n) (z : Dom k) :=
  ((z.1,‖z.2.1‖^2),g z)
lemma trackSmooth {n : ℕ} {g : Dom k → V n} {z : Dom k} (h : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (track g) z :=
  ((first k).contDiff.contDiffAt.prodMk ((left k).contDiff.contDiffAt.norm_sq ℝ)).prodMk h

lemma trackDiff {n : ℕ} {g : Dom k → V n} {z : Dom k} (h : ContDiffAt ℝ ∞ g z) (v : Dom k) :
    fderiv ℝ (track g) z v = ((v.1,2 * inner ℝ z.2.1 v.2.1),fderiv ℝ g z v) := by
  have d := ((first k).hasFDerivAt.prodMk
    ((((left k).contDiff.contDiffAt.norm_sq ℝ).differentiableAt
      (x := z) (n := ∞) (by simp)).hasFDerivAt)).prodMk (h.differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (track g) z = _ from d.fderiv]
  exact Prod.ext (Prod.ext rfl (normDiff (left k) z v)) rfl

lemma smoothEmb {g : Dom k → P.M} {z : Dom k}
    (h : ContMDiffAt 𝓘(ℝ,Dom k) P.M.model ∞ g z) :
    ContDiffAt ℝ ∞ (P.b.emb ∘ g) z :=
  contMDiffAt_iff_contDiffAt.mp ((P.b.regular.1 _).comp z h)

lemma zeroEmb {g : Dom k → P.M} {z : Dom k}
    (h : ContMDiffAt 𝓘(ℝ,Dom k) P.M.model ∞ g z) (v : Dom k) :
    fderiv ℝ (P.b.emb ∘ g) z v = 0 ↔
      mfderiv 𝓘(ℝ,Dom k) P.M.model g z v = 0 := by
  have eq := mfderiv_comp z (P.b.regular.1.mdifferentiable (by simp) _)
    (h.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  have e : fderiv ℝ (P.b.emb ∘ g) z v =
      embD P (g z) (mfderiv 𝓘(ℝ,Dom k) P.M.model g z v) := DFunLike.congr_fun eq v
  rw [e]
  exact map_eq_zero_iff _ (show Function.Injective (embD P (g z)) from P.b.regular.2.2 _)

lemma trackCriterion {g : Dom k → P.M} {s : Time} {y : S k}
    (h : ContMDiffAt 𝓘(ℝ,Dom k) P.M.model ∞ g (s.val,pt y)) :
    Function.Injective (fderiv ℝ (track (P.b.emb ∘ g)) (s.val,pt y)) ↔
      ∀ u v : N k, inner ℝ y.val u = 0 →
        mfderiv 𝓘(ℝ,Dom k) P.M.model g (s.val,pt y) (0,u,v) = 0 → u = 0 ∧ v = 0 := by
  have d := trackDiff (smoothEmb (P := P) h)
  constructor
  · intro hi u v hu hv
    have e := (zeroEmb (P := P) h _).mpr hv
    have eq : ((0 : ℝ),u,v) = (0 : Dom k) := hi (by rw [map_zero,d,e]; simp [pt,hu])
    exact ⟨congrArg (fun z : Dom k => z.2.1) eq,congrArg (fun z : Dom k => z.2.2) eq⟩
  · intro hi
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨r,u,v⟩ e
    change fderiv ℝ (track (P.b.emb ∘ g)) (s.val,pt y) (r,u,v) = 0 at e
    rw [d] at e
    have er : r = 0 := congrArg (fun z => z.1.1) e
    subst r
    have hu : 2 * inner ℝ y.val u = 0 := congrArg (fun z => z.1.2) e
    obtain ⟨rfl,rfl⟩ := hi u v (by linarith) ((zeroEmb (P := P) h _).mp (congrArg Prod.snd e))
    rfl

def radii (z : Dom k) := (‖z.2.1‖^2,‖z.2.2‖^2)
abbrev branchL (A : Dom k →L[ℝ] N k) : Dom k →L[ℝ] Dom k :=
  (first k).prod (A.prod 0)
def diffMap (P : Representative (2*k+1) ξ) (F : Family P.M k m) (i j : Fin m) (z : Dom k) :=
  (P.b.emb ∘ F i) (branchL (left k) z) - (P.b.emb ∘ F j) (branchL (right k) z)

lemma isolated (hr : regular (P := P) F) {s : Time} {a b : Branch k m}
    (hp : spans P F s a b) :
    ∀ᶠ z : Dom k in 𝓝 (s.val,a.2.val,b.2.val), radii z = (1,1) →
      diffMap P F a.1 b.1 z = diffMap P F a.1 b.1 (s.val,a.2.val,b.2.val) →
      z = (s.val,a.2.val,b.2.val) := by
  let z : Dom k := (s.val,a.2.val,b.2.val)
  let G := diffMap P F a.1 b.1
  let C := fderiv ℝ radii z
  let L := fderiv ℝ G z
  have dl : ContDiffAt ℝ ∞ (fun p => ‖left k p‖^2) z := (left k).contDiff.contDiffAt.norm_sq ℝ
  have dr : ContDiffAt ℝ ∞ (fun p => ‖right k p‖^2) z := (right k).contDiff.contDiffAt.norm_sq ℝ
  have dc : ContDiffAt ℝ ∞ radii z := dl.prodMk dr
  have ce (p : Dom k) : C p =
      (2 * inner ℝ a.2.val p.2.1,2 * inner ℝ b.2.val p.2.2) := by
    have d := (dl.differentiableAt (by simp)).hasFDerivAt.prodMk
      (dr.differentiableAt (by simp)).hasFDerivAt
    rw [show C = _ from d.fderiv]
    exact Prod.ext (normDiff (left k) z p) (normDiff (right k) z p)
  have da : ContDiffAt ℝ ∞ (P.b.emb ∘ F a.1) (branchL (left k) z) :=
    smoothEmb (P := P) (hr a.1 s a.2).1
  have db : ContDiffAt ℝ ∞ (P.b.emb ∘ F b.1) (branchL (right k) z) :=
    smoothEmb (P := P) (hr b.1 s b.2).1
  have dg : ContDiffAt ℝ ∞ G z := (da.comp z (branchL (left k)).contDiff.contDiffAt).sub
    (db.comp z (branchL (right k)).contDiff.contDiffAt)
  have hi : Function.Injective (C.prod L) := by
    apply augmented C.toLinearMap L.toLinearMap (embD P (atCore (P := P) F s a))
    · simp [Dom,T,N,CoreSpec.E,JetSpec.E,Module.finrank_prod,P.dim]; omega
    · rintro ⟨r,t⟩
      refine ⟨(0,(r/2) • a.2.val,(t/2) • b.2.val),?_⟩
      change C _ = _
      rw [ce]
      simp [inner_smul_right,mem_sphere_zero_iff_norm.mp a.2.property,
        mem_sphere_zero_iff_norm.mp b.2.property]
      constructor <;> ring
    · exact P.b.regular.2.2 _
    · intro w
      obtain ⟨r,u,v,hu,hv,e⟩ := hp w
      refine ⟨(r,u,v),?_,?_⟩
      · change C _ = _
        rw [ce]
        simp [hu,hv]
      · have d := ((da.differentiableAt (by simp)).hasFDerivAt.comp z
          (branchL (left k)).hasFDerivAt).sub ((db.differentiableAt (by simp)).hasFDerivAt.comp z
          (branchL (right k)).hasFDerivAt)
        change L _ = _
        rw [show L = _ from d.fderiv]
        exact e
  have d := (dc.differentiableAt (by simp)).hasFDerivAt.prodMk (dg.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨U,hU,inj⟩ := injNear (dc.prodMk dg) (d.fderiv.symm ▸ hi)
  filter_upwards [hU] with p h h₁ h₂
  exact inj h (mem_of_mem_nhds hU) (Prod.ext (h₁.trans (by
    simp [radii,mem_sphere_zero_iff_norm.mp a.2.property,mem_sphere_zero_iff_norm.mp b.2.property])) h₂)

abbrev Config (k m : ℕ) := Time × Branch k m × Branch k m
def locus (P : Representative (2*k+1) ξ) (F : Family P.M k m) :=
  {p : Config k m | double (P := P) F p.1 p.2.1 p.2.2}

lemma finite_local {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (D : Set Z)
    (h : ∀ z, ∀ᶠ w in 𝓝 z, w ∈ D → w = z) : D.Finite := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun z => {w | w ∈ D → w = z})
    (fun z _ => h z)
  apply t.finite_toSet.subset
  intro w hw
  obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (ht (mem_univ w))
  exact (show w = z from he hw).symm ▸ hz

/-- The ordered configuration space includes the diagonal. Local injectivity
of the augmented track excludes accumulation there. Off the diagonal use
isolation of a zero of the difference map with both radii fixed. -/
lemma finite_pairs (hr : regular (P := P) F)
    (hp : ∀ s a b, double (P := P) F s a b → spans P F s a b) :
    (locus P F).Finite := by
  let l := fun p : Config k m => (p.1.val,pt p.2.1.2)
  let r := fun p : Config k m => (p.1.val,pt p.2.2.2)
  let t := fun p : Config k m => (p.1.val,p.2.1.2.val,p.2.2.2.val)
  have cl : Continuous l := by unfold l pt; fun_prop
  have cr : Continuous r := by unfold r pt; fun_prop
  have ct : Continuous t := by unfold t; fun_prop
  apply finite_local
  rintro ⟨s,⟨i,y⟩,j,z⟩
  let p : Config k m := (s,(i,y),j,z)
  have ei : ∀ᶠ q : Config k m in 𝓝 p, q.2.1.1 = i :=
    (continuous_snd.fst.fst.tendsto p) (isOpen_discrete _ |>.mem_nhds (mem_singleton i))
  have ej : ∀ᶠ q : Config k m in 𝓝 p, q.2.2.1 = j :=
    (continuous_snd.snd.fst.tendsto p) (isOpen_discrete _ |>.mem_nhds (mem_singleton j))
  by_cases e : F i (l p) = F j (r p)
  · by_cases eq : ((i,y) : Branch k m) = (j,z)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨U,hU,inj⟩ := injNear (trackSmooth (smoothEmb (P := P) (hr i s y).1))
        ((trackCriterion (P := P) (s := s) (y := y) (hr i s y).1).mpr (hr i s y).2.2)
      filter_upwards [ei,ej,(cl.tendsto p) hU,(cr.tendsto p) hU] with q hi hj hl hr' hq
      have hit : F i (l q) = F i (r q) := by
        have a := hq.2
        unfold atCore at a
        rw [hi,hj] at a
        exact a
      have same := inj hl hr' (Prod.ext (Prod.ext rfl (by
        simp [track,l,r,pt,mem_sphere_zero_iff_norm.mp q.2.1.2.property,
          mem_sphere_zero_iff_norm.mp q.2.2.2.property])) (congrArg P.b.emb hit))
      exact False.elim (hq.1 (Prod.ext (hi.trans hj.symm)
        (Subtype.ext (congrArg (fun u : Dom k => u.2.1) same))))
    · have iso := isolated hr (hp s (i,y) (j,z) ⟨eq,e⟩)
      filter_upwards [ei,ej,(ct.tendsto p).eventually iso] with q hi hj h hq
      have hit : F i (l q) = F j (r q) := by
        have a := hq.2
        unfold atCore at a
        rw [hi,hj] at a
        exact a
      have same : t q = t p := h (by
        simp [t,radii,mem_sphere_zero_iff_norm.mp q.2.1.2.property,
          mem_sphere_zero_iff_norm.mp q.2.2.2.property]) (by
          change P.b.emb (F i (l q)) - P.b.emb (F j (r q)) =
            P.b.emb (F i (l p)) - P.b.emb (F j (r p))
          rw [hit,e,sub_self,sub_self])
      exact Prod.ext (Subtype.ext (congrArg Prod.fst same))
        (Prod.ext (Prod.ext hi (Subtype.ext (congrArg (fun u => u.2.1) same)))
          (Prod.ext hj (Subtype.ext (congrArg (fun u => u.2.2) same))))
  · have c₁ : ContinuousAt (F i ∘ l) p := (hr i s y).1.continuousAt.comp (x := p) (f := l) cl.continuousAt
    have c₂ : ContinuousAt (F j ∘ r) p := (hr j s z).1.continuousAt.comp (x := p) (f := r) cr.continuousAt
    have ne := (c₁.ne_iff_eventually_ne c₂).mp e
    filter_upwards [ei,ej,ne] with q hi hj hn hq
    have a := hq.2
    unfold atCore at a
    rw [hi,hj] at a
    exact False.elim (hn a)

theorem generic_of_general {δ : ℝ} (hδ : 0 < δ) (hr : regular (P := P) F)
    {A B : ListData P x d m}
    (ha : ∀ s : Time, s.val ≤ δ → collar (P := P) F A s)
    (hb : ∀ s : Time, 1-δ ≤ s.val → collar (P := P) F B s)
    (hg : JetSpec.General (ends k m δ) 3 (restrict F)) : generic (P := P) F := by
  have hp := fun s a b (h : double (P := P) F s a b) => pair hδ hr hg (free ha hb h) h
  refine ⟨finite_pairs hr hp,fun s a b h => ⟨?_,hp s a b h⟩⟩
  intro c e
  by_contra! hn
  apply triple hg s (free ha hb h) ![a,b,c]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h.1,Ne.symm h.1,hn.1,hn.2,Ne.symm hn.1,Ne.symm hn.2]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [← h.2,← e]

open MultiJet
/- Retain the parameters of the multijet perturbation so that its target
motions can also be applied in the thickening directions. -/
open MeasureTheory JointTopology.DJetTest in
lemma choose_general {M : Manifold} {f : Film M k m} {δ : ℝ}
    (S : System f (MovieImmersion.ends k m δ) 3) (hd : 0 < δ)
    (U : Set S.Params) (hU : U ∈ 𝓝 (0 : S.Params)) :
    ∃ p ∈ U, JetSpec.General (MovieImmersion.ends k m δ) 3 (S.vary p) ∧
      ∀ t : Time, S.Good (t.val • p) := by
  let : ∀ i, CompactSpace (domains k m i) := fun _ => (sphereCoordinates k).compactSpace
  let s : Fin 0 → PositionSpec.Stratum M := Fin.elim0
  have hn : ∀ j : TestIndex m 0 3,
      volume ((coord S.Params ∘ Prod.fst) '' S.exceptional s j) = 0 := by
    rintro (⟨l,i,R,r⟩ | ⟨i,j⟩)
    · exact Incidence.multi_null S (ends_relative hd) (Incidence.branches S) s l i R r
    · exact Fin.elim0 j
  obtain ⟨p,hp⟩ := regular_ray (D := S.Params) _ (measure_iUnion_null hn)
  have ht : Tendsto (fun a : ℝ => a • p) (𝓝[>] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [Pi.smul_apply',id_eq,zero_smul] using! (continuous_id.smul (continuous_const (y := p)) :
      Continuous (fun a : ℝ => a • p)).tendsto 0
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp S.good_near
  obtain ⟨a,ha,hu,hm⟩ := (hp.and_eventually (ht (inter_mem hU (Metric.ball_mem_nhds _ hr)))).exists
  have hi : a • p ∈ interior {p | S.Good p} := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Metric.isOpen_ball.mem_nhds hm) sub)
  refine ⟨a • p,hu,(regular_of_no_failures (qmax := 3) s _ S.vary _ ?_).1,?_⟩
  · intro j y h
    exact ha (mem_iUnion.mpr ⟨j,(a • p,y),⟨h,hi⟩,rfl⟩)
  · intro t
    apply sub
    change a • p ∈ Metric.ball (0 : S.Params) r at hm
    rw [Metric.mem_ball,dist_zero_right] at hm ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hm

variable {δ : ℝ}
abbrev Data {M : Manifold} (F : Family M k m) (δ : ℝ) :=
  System (restrict F) (MovieImmersion.ends k m δ) 3
def source (z : Dom k) := (clockVal z.1,radialPoint k z.2.1)
/-- Evaluate the perturbing field on the radial projection, then act on the
original germ at the actual point, including its normal coordinates. -/
def vary {M : Manifold} {F : Family M k m} (D : Data F δ) (p : D.Params) : Family M k m :=
  fun i z => (D i).action.move ((D i).input (p i,source z), F i z)

lemma unvaried (D : Data F δ) : vary D 0 = F := by
  funext i z
  simp [vary,Perturb.input,(D i).action.zero]

lemma vary_fixed (D : Data F δ) (p : D.Params) (i : Fin m) (z : Dom k)
    (hz : z.1 ≤ δ ∨ 1-δ ≤ z.1) : vary D p i z = F i z := by
  have h : source z ∈ MovieImmersion.ends k m δ i := hz
  simp [vary,Perturb.input,((D i).vanishes _).mpr h,(D i).action.zero]

lemma vary_restrict (D : Data F δ) (p : D.Params) : restrict (vary D p) = D.vary p := by
  funext i z
  have e : source (chartInput k z) = z := by
    apply Prod.ext
    · funext j
      exact congrArg z.1 (Subsingleton.elim 0 j)
    · change radialPoint k ((sphereCoordinates k).symm z.2).val = z.2
      rw [radialPoint_eq,Homeomorph.apply_symm_apply]
  unfold restrict
  rw [Function.comp_apply,vary,e]
  rfl

lemma go_smooth (hr : regular (P := P) F) (D : Data F δ) {p : D.Params} (hp : D.Good p)
    (i : Fin m) (s : Time) (y : S k) :
    ContMDiffAt 𝓘(ℝ,D.Params × Dom k) P.M.model ∞
      (fun w => vary D w.1 i w.2) (p,s.val,pt y) ∧
    vary D p i (s.val,pt y) ∈ P.M.model.interior P.M := by
  let z : Dom k := (s.val,pt y)
  let b := source z
  have hb : b ∈ slab true (domains k m i) := ⟨clock_mem s,trivial⟩
  have e : chartInput k b = z := by
    change chartInput k (clockVal s.val,radialPoint k y.val) = _
    rw [radialPoint_eq,chart_eq]
  have h := hp i b hb
  change (D i).action.Regular ((D i).input (p i,b),F i (chartInput k b)) at h
  rw [e] at h
  have ds : ContMDiffAt 𝓘(ℝ,Dom k) (slabModel true (roundSphere k)) ∞ source z := by
    have dt : ContDiffAt ℝ ∞ (fun w : Dom k => clockVal w.1) z :=
      contDiffAt_pi.mpr fun _ => contDiffAt_fst
    exact dt.contMDiffAt.prodMk ((radialPoint_smooth (radial_ne y)).comp z
      (f := fun w : Dom k => w.2.1) contDiffAt_snd.fst.contMDiffAt)
  let w := (p,z)
  have di : ContMDiffAt 𝓘(ℝ,D.Params × Dom k) 𝓘(ℝ,(D i).D) ∞
      (fun u : D.Params × Dom k => u.1 i) w :=
    (((ContinuousLinearMap.proj i : D.Params →L[ℝ] (D i).D).contDiff.contDiffAt).comp w
      contDiffAt_fst).contMDiffAt
  have df := (hr i s y).1.comp w (f := Prod.snd) contDiffAt_snd.contMDiffAt
  have db := ds.comp w (f := Prod.snd) contDiffAt_snd.contMDiffAt
  have da := ((D i).input_smooth _).comp w (di.prodMk db)
  exact ⟨h.1.comp w (da.prodMk df),h.2.1⟩

lemma rank_cont {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (g : W → Dom k → V n) (p : W) (z : Dom k)
    (h : ContDiffAt ℝ ∞ (Function.uncurry g) (p,z)) :
    ContinuousAt (fun q : W × Dom k => fderiv ℝ (track (g q.1)) q.2) (p,z) := by
  have ht : ContDiffAt ℝ ∞ (Function.uncurry (fun a => track (g a))) (p,z) :=
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.norm_sq ℝ)).prodMk h
  exact (ContDiffAt.fderiv (f := fun q : W × Dom k => track (g q.1)) (g := Prod.snd)
    (m := 0) (n := ∞) (ht.comp ((p,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd (by simp)).continuousAt

lemma uniform {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] [CompactSpace Y]
    {a : W} {R : W → Y → Prop} (h : ∀ y, ∀ᶠ z : W × Y in 𝓝 (a,y), R z.1 z.2) :
    ∀ᶠ p in 𝓝 a, ∀ y, R p y := by
  have hr : {z : W × Y | R z.1 z.2} ∈ 𝓝 a ×ˢ 𝓝ˢ (univ : Set Y) := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro y _
    rw [← nhds_prod_eq]
    exact h y
  obtain ⟨U,hu,V,hv,sub⟩ := mem_prod_iff.mp hr
  exact mem_of_superset hu fun p hp y =>
    sub (show (p,y) ∈ U ×ˢ V from ⟨hp,subset_of_mem_nhdsSet hv trivial⟩)

lemma regular_near (hr : regular (P := P) F) (D : Data F δ) :
    ∀ᶠ p in 𝓝 (0 : D.Params), regular (P := P) (vary D p) := by
  let : ∀ i, CompactSpace (domains k m i) := fun _ => (sphereCoordinates k).compactSpace
  have hg := D.good_near
  unfold regular
  apply eventually_all.mpr
  intro i
  let g := fun p => P.b.emb ∘ vary D p i
  have hi : ∀ᶠ p in 𝓝 (0 : D.Params), ∀ a : Time × S k,
      Function.Injective (fderiv ℝ (track (g p)) (a.1.val,pt a.2)) := by
    apply uniform
    rintro ⟨s,y⟩
    have dc := (go_smooth hr D hg.self_of_nhds i s y).1
    have c := rank_cont g 0 (s.val,pt y)
      (contMDiffAt_iff_contDiffAt.mp ((P.b.regular.1 _).comp _ dc))
    have hl : Continuous (fun p : D.Params × Time × S k => (p.1,p.2.1.val,pt p.2.2)) := by
      unfold pt; fun_prop
    have h0 : Function.Injective (fderiv ℝ (track (g 0)) (s.val,pt y)) := by
      unfold g
      rw [unvaried (P := P)]
      exact (trackCriterion (P := P) (s := s) (y := y) (hr i s y).1).mpr (hr i s y).2.2
    exact (hl.tendsto (0,s,y)) (c (ContinuousLinearMap.isOpen_injective.mem_nhds h0))
  filter_upwards [hg,hi] with p hp hin s y
  obtain ⟨ds,he⟩ := go_smooth hr D hp i s y
  have d : ContMDiffAt 𝓘(ℝ,Dom k) P.M.model ∞ (vary D p i) (s.val,pt y) :=
    ds.comp _ (f := fun z => (p,z)) (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  exact ⟨d,he,(trackCriterion (P := P) (s := s) (y := y) d).mp (hin (s,y))⟩

lemma keep_collar (hr : regular (P := P) F) (D : Data F δ) (p : D.Params)
    (hl : regular (P := P) (vary D p)) (s : Time) (hs : s.val ≤ δ ∨ 1-δ ≤ s.val)
    (A : ListData P x d m) (ha : collar (P := P) F A s) :
    collar (P := P) (vary D p) A s := by
  intro i y
  refine ⟨(vary_fixed (P := P) D p i _ hs).trans (ha i y).1,?_⟩
  intro u v hu
  have slice (g : Dom k → P.M) (h : ContMDiffAt 𝓘(ℝ,Dom k) P.M.model ∞ g (s.val,pt y)) :
      fderiv ℝ (fun w => P.b.emb (g (s.val,w))) (pt y) (u,v) =
        fderiv ℝ (P.b.emb ∘ g) (s.val,pt y) (0,u,v) := by
    have d := ((smoothEmb (P := P) h).differentiableAt (by simp)).hasFDerivAt.comp (pt y)
      ((hasFDerivAt_const s.val (pt y) (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (pt y)))
    exact DFunLike.congr_fun d.fderiv (u,v)
  have e : (fun w => P.b.emb (vary D p i (s.val,w))) =
      (fun w => P.b.emb (F i (s.val,w))) :=
    funext fun w => congrArg P.b.emb (vary_fixed (P := P) D p i (s.val,w) hs)
  rw [← slice _ (hl i s y).1,e,slice _ (hr i s y).1]
  exact (ha i y).2 u v hu

lemma move (hd : 0 < δ) (D : Data F δ) (p : D.Params)
    (hp : ∀ t : Time, D.Good (t.val • p)) : Move P F (vary D p) := by
  intro i
  let K (z : Time × Time × S k) :=
    D.vary (z.1.val • p) i (clockVal z.2.1.val,sphereCoordinates k z.2.2)
  have hc : Continuous K := (D.smooth_vary i).continuousOn.comp_continuous
    ((continuous_fst.subtype_val.smul continuous_const).prodMk
      ((continuous_pi fun _ => continuous_snd.fst.subtype_val).prodMk
        ((sphereCoordinates k).continuous.comp continuous_snd.snd)))
    (fun z => ⟨hp z.1,clock_mem z.2.1,trivial⟩)
  have e (t s : Time) (y : S k) :
      K (t,s,y) = atCore (P := P) (vary D (t.val • p)) s (i,y) := by
    rw [← value (P := P),vary_restrict (P := P)]
  refine ⟨⟨K,hc⟩,?_,?_,?_⟩
  · intro s y
    exact (e 0 s y).trans (by rw [show (0 : Time).val = 0 from rfl,zero_smul,unvaried (P := P)])
  · intro s y
    exact (e 1 s y).trans (by rw [show (1 : Time).val = 1 from rfl,one_smul])
  · intro t s y h
    refine (e t s y).trans (vary_fixed (P := P) D _ i (s.val,pt y) ?_)
    rcases h with rfl|rfl
    · exact .inl hd.le
    · exact .inr (sub_le_self _ hd.le)

theorem perturb : MovieGenericSpec.perturb := by
  intro X ξ k m _ P x d A B F δ hd hr ha hb
  let : ∀ i, CompactSpace (domains k m i) := fun _ => (sphereCoordinates k).compactSpace
  obtain ⟨D⟩ := system_exists (admissible hr) (MovieImmersion.ends_relative hd) 3
  obtain ⟨p,hl,hg,hp⟩ := choose_general D hd _ (regular_near hr D)
  change regular (P := P) (vary D p) at hl
  have hA := fun s h => keep_collar hr D p hl s (.inl h) A (ha s h)
  have hB := fun s h => keep_collar hr D p hl s (.inr h) B (hb s h)
  refine ⟨vary D p,δ,hd,le_rfl,hl,hA,hB,generic_of_general hd hl hA hB ?_,move hd D p hp⟩
  rw [vary_restrict (P := P)]
  exact hg

end IndexGeometry.TOP08.MovieGeneric
