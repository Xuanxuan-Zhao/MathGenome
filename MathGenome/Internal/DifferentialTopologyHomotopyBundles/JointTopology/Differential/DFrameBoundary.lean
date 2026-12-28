import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameCornerGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameSignedPatch
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiskCollar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameBoundary

noncomputable section
namespace JointTopology.DFrameBoundary
open FrameBoundary DiskCollar Module Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem sign_planeFirst (d : ℕ) :
    Equiv.Perm.sign (planeFirst d) = (-1)^d := by
  unfold planeFirst
  simp only [map_mul, Equiv.Perm.sign_swap (show (Sum.inl 0 : Idx d) ≠ .inr 0 by simp),
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_inv, sign_finRotate, map_one]
  simp

theorem det_tangents (e : Basis (Idx d) ℝ (W d)) (x y : W d)
    (A B : Columns d) (k : ℝ) :
    e.det (cols x (x + k • y) A B) = k * e.det (cols x y A B) := by
  let v := cols x y A B
  have aux (z : W d) : cols x z A B = Function.update v (.inr 0) z := by
    funext i
    rcases i with i|i
    · simp [v,cols]
    · cases i using Fin.cases with
      | zero => simp [cols]
      | succ j => simp [v,cols]
  rw [aux, e.det.map_update_add, e.det.map_update_smul, ← aux y,
    e.det.map_eq_zero_of_eq _ (i := .inl 0) (j := .inr 0) (by simp [v,cols]) (by simp),
    zero_add,smul_eq_mul]

theorem deriv_height (r : ℝ) : deriv height r = 2*r-1 := by
  exact ((hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const 1)).deriv.trans (by ring)

theorem sign_pow_neg (d : ℕ) (x : ℝ) :
    Real.sign ((-1)^d * x) = (-1)^d * Real.sign x := by
  induction d with
  | zero => simp
  | succ d ih => simp [pow_succ,Real.sign_neg,ih]

theorem corner_sign (e : Basis (Idx d) ℝ (W d)) (ψ : Plane → W d)
    (A B : Columns d) (r : ℝ) (hr : r = 0 ∨ r = 1) :
    let D := fderiv ℝ ψ (alpha r)
    Real.sign (e.det (cols (D (1,0)) (D (1,deriv height r)) A B)) =
      (-1:ℝ)^d * Real.sign (deriv height r) * normalSign e ψ (alpha r) A B := by
  intro D
  have hy : D (1,deriv height r) = D (1,0) + deriv height r • D (0,1) := by
    rw [← map_smul,← map_add]
    congr 1
    ext <;> simp
  have he : normalSign e ψ (alpha r) A B =
      (-1:ℝ)^d * Real.sign (e.det (cols (D (1,0)) (D (0,1)) A B)) := by
    change Real.sign (e.det (cols (D (1,0)) (D (0,1)) A B ∘ planeFirst d)) = _
    rw [e.det.map_perm,sign_planeFirst,Units.smul_def, zsmul_eq_mul]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg,Units.val_one,Int.cast_pow,
      Int.cast_neg,Int.cast_one,sign_pow_neg]
  rw [hy,det_tangents,he,mul_mul_mul_comm,← mul_pow]
  have hk : deriv height r = -1 ∨ deriv height r = 1 := by
    rcases hr with rfl|rfl <;> norm_num [deriv_height]
  rcases hk with h|h <;> simp [h,Real.sign_neg]

open SmoothManifolds TangentData OrientationData OrientationCoverData DifferentialData
  DoubleData PairData ModelData

variable {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)}

theorem standard_unique {z : W d} {E F : TangentData.TangentSpace T z ≃ₗ[ℝ] W d}
    (he : standardCoords T z E) (hf : standardCoords T z F) : E = F := by
  obtain ⟨c,_,_,hc,u,hu,eu⟩ := he
  obtain ⟨b,_,_,hb,v,hv,ev⟩ := hf
  have e : u = v := by
    funext i
    apply Subtype.ext
    simp only [hu,hv,hc,hb]
  subst v
  exact LinearEquiv.ext fun x => funext fun i => (eu x i).trans (ev x i).symm

theorem tangent_transition (x : Space S)
    (p q : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S x.1))
    (hp : IsPositive x.2 (exteriorPower.ιMulti ℝ (d+1) p))
    (hq : IsPositive x.2 (exteriorPower.ιMulti ℝ (d+1) q)) :
    0 < (LinearMap.toMatrix q p (LinearMap.id : TangentData.TangentSpace S x.1 →ₗ[ℝ]
      TangentData.TangentSpace S x.1)).det := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  obtain ⟨r,hr,he⟩ := ((ray_eq_iff a b).mp (ha.trans hb.symm)).exists_pos_left a b
  let φ := exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := TangentData.TangentSpace S x.1)
    (N := ℝ) (n := d+1) (Basis.det (M := TangentData.TangentSpace S x.1) p)
  have e := congrArg φ he
  unfold φ at e
  simp only [map_smul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Basis.det_self,smul_eq_mul,mul_one] at e
  have eq : LinearMap.toMatrix q p LinearMap.id = p.toMatrix q := by
    ext i j
    rw [LinearMap.toMatrix_apply,Basis.toMatrix_apply,LinearMap.id_apply]
  rw [eq]
  exact hr.trans_eq e

theorem realize_cols {f : M → W d} (hf : IsSmooth S T f)
    {x : Space S} {z : W d} {D : TangentData.TangentSpace S x.1 →ₗ[ℝ] TangentData.TangentSpace T z}
    (hd : AtValue S T f x.1 z D) {E : TangentData.TangentSpace T z ≃ₗ[ℝ] W d}
    (he : standardCoords T z E) {g : SmoothMaps L S} {w : unitInterval → Space S}
    {A : ℝ → Columns d} {t : unitInterval} (hw : orientedSheet T f g w A t)
    (hx : w t = x) :
    ∃ p : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S x.1),
      IsPositive x.2 (exteriorPower.ιMulti ℝ (d+1) p) ∧
      (fun i => E (D (p i))) = Fin.cons (deriv (f ∘ arc g) t.val) (A t.val) := by
  subst x
  obtain ⟨hz,hd⟩ := hd
  subst z
  obtain ⟨F,G,p,hF,hG,hp,ep⟩ := hw
  change IsDifferential S T f (w t).1 D at hd
  rw [(differential_exists S T f hf (w t).1).unique hd hF,standard_unique he hG]
  exact ⟨p,hp,ep⟩

theorem matrix_join {V X Z : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    (D : V →ₗ[ℝ] Z) (F : X →ₗ[ℝ] Z)
    (e : Basis (Fin ((d+1)+(d+1))) ℝ Z)
    (p : Basis (Fin (d+1)) ℝ V) (q : Basis (Fin (d+1)) ℝ X)
    (E : Z ≃ₗ[ℝ] W d) {x y : W d} {A B : Columns d}
    (hp : (fun i => E (D (p i))) = Fin.cons x A)
    (hq : (fun i => E (F (q i))) = Fin.cons y B) :
    let b := e.reindex finSumFinEquiv.symm
    orderedSign (LinearMap.toMatrix p b D) (LinearMap.toMatrix q b F) =
      Real.sign (((e.map E).reindex finSumFinEquiv.symm).det (cols x y A B)) := by
  intro b
  unfold orderedSign
  rw [Basis.det_apply]
  congr 2
  ext i j
  cases j <;> simp [joinFrames,cols,← hp,← hq,LinearMap.toMatrix_apply,
    Basis.toMatrix_apply,b]

variable {f : M → W d} {g h : SmoothMaps L S} {ψ : Plane → W d}
  {u v : unitInterval → Space S} {U : Set Plane}
  {o : DetData.SmoothOrientation T} {s : ℝ} {A B : Plane → Columns d}

theorem sheet_sign (hf : IsSmooth S T f) {t : unitInterval}
    (hs : SignAt o f (u t) (v t) s)
    (ha : orientedSheet T f g u (A ∘ alpha) t)
    (hb : orientedSheet T f h v (B ∘ beta) t) :
    let z := f (u t).1
    ∃ (E : TangentData.TangentSpace T z ≃ₗ[ℝ] W d)
      (e : Basis (Fin ((d+1)+(d+1))) ℝ (TangentData.TangentSpace T z)),
      standardCoords T z E ∧ IsPositive (o.val z) (exteriorPower.ιMulti ℝ _ e) ∧
      s = Real.sign (((e.map E).reindex finSumFinEquiv.symm).det
        (cols (deriv (f ∘ arc g) t.val) (deriv (f ∘ arc h) t.val)
          (A (alpha t.val)) (B (beta t.val)))) := by
  dsimp only
  obtain ⟨_,D,F,p,q,e,hD,hF,_,hp,hq,he,es⟩ := hs
  have hE' : ∃ E, standardCoords T (f (u t).1) E := by
    obtain ⟨_,E,_,_,hE,_⟩ := ha
    exact ⟨E,hE⟩
  obtain ⟨E,hE⟩ := hE'
  refine Exists.intro E ?_
  refine Exists.intro e ?_
  refine And.intro hE ?_
  refine And.intro he ?_
  refine Eq.trans (Eq.symm es) ?_
  ·
    obtain ⟨p',hp',ep⟩ := realize_cols (x := u t) (w := u) (t := t) hf hD hE ha rfl
    obtain ⟨q',hq',eq⟩ := realize_cols (x := v t) (w := v) (t := t) hf hF hE hb rfl
    have cs := DDoubles.orderedSign_change
      (LinearMap.toMatrix p (e.reindex finSumFinEquiv.symm) D)
      (LinearMap.toMatrix q (e.reindex finSumFinEquiv.symm) F)
      _ _ (tangent_transition (u t) p p' hp hp') (tangent_transition (v t) q q' hq hq')
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,LinearMap.comp_id,
      LinearMap.comp_id] at cs
    have mj := matrix_join (d := d)
      (V := TangentData.TangentSpace S (u t).1) (X := TangentData.TangentSpace S (v t).1)
      (Z := TangentData.TangentSpace T (f (u t).1))
      D F e p' q' E (x := deriv (f ∘ arc g) t.val) (y := deriv (f ∘ arc h) t.val)
      (A := A (alpha t.val)) (B := B (beta t.val)) ep eq
    exact cs.symm.trans mj

def NormalAt (o : DetData.SmoothOrientation T) (ψ : Plane → W d)
    (A B : Plane → Columns d) (r σ : ℝ) : Prop :=
  let z := ψ (alpha r)
  ∃ (E : TangentData.TangentSpace T z ≃ₗ[ℝ] W d)
    (e : Basis (Fin ((d+1)+(d+1))) ℝ (TangentData.TangentSpace T z)),
    standardCoords T z E ∧ IsPositive (o.val z) (exteriorPower.ιMulti ℝ _ e) ∧
    normalSign ((e.map E).reindex finSumFinEquiv.symm) ψ (alpha r)
      (A (alpha r)) (B (alpha r)) = σ

theorem corner_orientation (hf : IsSmooth S T f) (hc : Collar T f g h U ψ)
    (hu : LiftArc g u) {t : unitInterval} (ht : t.val = 0 ∨ t.val = 1)
    (hs : SignAt o f (u t) (v t) s)
    (ha : orientedSheet T f g u (A ∘ alpha) t)
    (hb : orientedSheet T f h v (B ∘ beta) t) :
    ∃ σ, s = (-1:ℝ)^d * Real.sign (deriv height t.val) * σ ∧ NormalAt o ψ A B t.val σ := by
  obtain ⟨E,e,hE,he,es⟩ := sheet_sign hf hs ha hb
  obtain ⟨ho,hr,hd,_,_,ca,cb,_⟩ := hc
  have eq : alpha t.val = beta t.val := by
    rcases ht with h|h <;> simp [beta,alpha,height,h]
  have hm : alpha t.val ∈ U := hr (.inl ⟨_,t.property,rfl⟩)
  have ha' : HasDerivAt alpha (1,0) t.val :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ 0)
  have hb' : HasDerivAt beta (1,deriv height t.val) t.val :=
    (hasDerivAt_id' _).prodMk (((hasDerivAt_id' t.val).mul
      ((hasDerivAt_id' t.val).sub_const 1)).differentiableAt.hasDerivAt)
  have diff := (hd.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)
  have ea : f ∘ arc g =ᶠ[𝓝 t.val] ψ ∘ alpha :=
    (ha'.continuousAt.eventually (ho.mem_nhds hm)).mono fun r h => (ca r h).1.symm
  have eb : f ∘ arc h =ᶠ[𝓝 t.val] ψ ∘ beta :=
    (hb'.continuousAt.eventually (ho.mem_nhds (eq ▸ hm))).mono fun r h => (cb r h).1.symm
  have da := ((diff.hasFDerivAt.comp_hasDerivAt _ ha').congr_of_eventuallyEq ea).deriv
  have diff' : DifferentiableAt ℝ ψ (beta t.val) := eq ▸ diff
  have db := ((diff'.hasFDerivAt.comp_hasDerivAt _ hb').congr_of_eventuallyEq eb).deriv
  rw [da,db,← eq] at es
  have ez : ψ (alpha t.val) = f (u t).1 := (ca _ hm).1.trans (congrArg f (hu.2 t).symm)
  refine ⟨_,es.trans (corner_sign _ ψ _ _ t.val ht),?_⟩
  unfold NormalAt
  rw [ez]
  exact ⟨E,e,hE,he,rfl⟩

theorem matching (hf : IsSmooth S T f) (hc : Collar T f g h U ψ)
    (hu : LiftArc g u) (hs : s ≠ 0)
    (h₀ : SignAt o f (u 0) (v 0) s) (h₁ : SignAt o f (u 1) (v 1) (-s))
    (hAB : ∀ t, orientedSheet T f g u (A ∘ alpha) t ∧ orientedSheet T f h v (B ∘ beta) t) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ r : ℝ, r = 0 ∨ r = 1 →
      (if r = 0 then s else -s) = (-1:ℝ)^d * Real.sign (deriv height r) * σ ∧
      NormalAt o ψ A B r σ := by
  obtain ⟨x,ex,hx⟩ := corner_orientation hf hc hu (.inl rfl) h₀ (hAB 0).1 (hAB 0).2
  obtain ⟨y,ey,hy⟩ := corner_orientation hf hc hu (.inr rfl) h₁ (hAB 1).1 (hAB 1).2
  have hn : x ≠ 0 := fun e => hs (ex.trans (by rw [e,mul_zero]))
  have e : x = y := by
    have h := ey
    rw [ex] at h
    norm_num [deriv_height,Real.sign_neg] at h
    exact h
  subst y
  refine ⟨x,hn,?_⟩
  rintro r (rfl|rfl)
  · rw [ite_eq_left rfl]
    exact ⟨ex,hx⟩
  · rw [ite_eq_right one_ne_zero]
    exact ⟨ey,hy⟩


theorem quotient_frame {V : Type} [AddCommGroup V] [Module ℝ V]
    {x : V} {C : Fin d → V} {P K : Submodule ℝ V}
    (hi : LinearIndependent ℝ (Fin.cons x C : Fin (d+1) → V))
    (hk : Submodule.span ℝ (range (Fin.cons x C : Fin (d+1) → V)) = K)
    (hc : P ⊓ K = Submodule.span ℝ {x}) :
    (∀ i, C i ∈ K) ∧ LinearIndependent ℝ (P.mkQ ∘ C) ∧
    Submodule.span ℝ (range (P.mkQ ∘ C)) = K.map P.mkQ := by
  rw [Fin.range_cons,Submodule.span_insert] at hk
  have hle : Submodule.span ℝ (range C) ≤ K := hk ▸ le_sup_right
  obtain ⟨hC,hx⟩ := linearIndependent_finCons.mp hi
  refine ⟨fun i => hle (Submodule.subset_span (mem_range_self i)),hC.map ?_,?_⟩
  · rw [Submodule.ker_mkQ]
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    have hd := Submodule.disjoint_span_singleton_of_notMem hx
    rw [← hc,disjoint_iff] at hd
    rw [← hd]
    exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hle))
  · have hxp : x ∈ P := (show Submodule.span ℝ {x} ≤ P by rw [← hc]; exact inf_le_left)
      (Submodule.subset_span (mem_singleton x))
    rw [range_comp, ← hk, Submodule.map_sup, Submodule.map_span,
      image_singleton,Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hxp]
    rw [Submodule.span_zero_singleton,bot_sup_eq,Submodule.map_span]


theorem along_of_sheet_basis (γ : ℝ → Plane)
    (hc : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), clean T f g γ ψ t)
    (hb : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1),
      let b : Fin (d+1) → W d := Fin.cons (deriv (f ∘ arc g) t) (A (γ t))
      LinearIndependent ℝ b ∧ ∀ K, sheetRange S T f (arc g t) K →
        Submodule.span ℝ (range b) = K) :
    along T f g γ ψ A := by
  unfold along
  filter_upwards [hc,hb] with t ht h
  obtain ⟨_,_,K,hK,he⟩ := ht
  exact ⟨K,hK,quotient_frame h.1 (h.2 K hK) he⟩


theorem normal_iff {ι κ : Type} (b : Basis ι ℝ Plane)
    (D : Plane →L[ℝ] W d) (hi : Function.Injective D) (C : κ → W d) :
    LinearIndependent ℝ ((LinearMap.range D.toLinearMap).mkQ ∘ C) ↔
    LinearIndependent ℝ (Sum.elim C (D ∘ b)) := by
  have hs : Submodule.span ℝ (range (D ∘ b)) = LinearMap.range D.toLinearMap := by
    change Submodule.span ℝ (range (D.toLinearMap ∘ b)) = _
    rw [range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  constructor
  · intro h
    have hd := Submodule.range_ker_disjoint h
    refine (((LinearMap.range D.toLinearMap).mkQ.linearIndependent_iff_of_disjoint hd).mp h).sum_type
      (b.linearIndependent.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr hi)) ?_
    rw [hs]; rwa [Submodule.ker_mkQ] at hd
  · intro h
    obtain ⟨hC,_,hd⟩ := linearIndependent_sum.mp h
    change Disjoint (Submodule.span ℝ (range C)) (Submodule.span ℝ (range (D ∘ b))) at hd
    exact (show LinearIndependent ℝ C from hC).map (by rwa [Submodule.ker_mkQ,← hs])

theorem normal_near {κ : Type} [Finite κ] {C : Plane → κ → W d} {p : Plane}
    (hd : ContinuousAt (fderiv ℝ ψ) p)
    (hi : ∀ᶠ q in 𝓝 p, Function.Injective (fderiv ℝ ψ q))
    (hc : ∀ i, ContinuousAt (fun q => C q i) p)
    (h : LinearIndependent ℝ (normalMap ψ p ∘ C p)) :
    ∀ᶠ q in 𝓝 p, LinearIndependent ℝ (normalMap ψ q ∘ C q) := by
  let b := Module.finBasis ℝ Plane
  let H := fun q => Sum.elim (C q) (fderiv ℝ ψ q ∘ b)
  have hh : ContinuousAt H p := by
    apply continuousAt_pi.mpr
    rintro (i|i)
    · exact hc i
    · exact hd.clm_apply continuousAt_const
  have hp : LinearIndependent ℝ (H p) := (normal_iff b _ hi.self_of_nhds _).mp h
  filter_upwards [hi,hh.eventually hp.eventually] with q hq hH
  exact (normal_iff b _ hq _).mpr hH


theorem shrink (hc : Collar T f g h U ψ)
    (ha : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ A q)
    (hb : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ B q)
    (hi : ∀ p ∈ rim, LinearIndependent ℝ (normalMap ψ p ∘ A p)) :
    ∃ V, IsOpen V ∧ rim ⊆ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ B V ∧
      ∀ p ∈ V, LinearIndependent ℝ (normalMap ψ p ∘ A p) := by
  obtain ⟨ho,hr,hd,_,hj,_⟩ := hc
  let V := {p | p ∈ U ∧ ContDiffAt ℝ ∞ A p ∧ ContDiffAt ℝ ∞ B p ∧
    LinearIndependent ℝ (normalMap ψ p ∘ A p)}
  refine ⟨interior V,isOpen_interior,?_,fun _ h => (interior_subset h).1,
    fun _ h => (interior_subset h).2.1.contDiffWithinAt,
    fun _ h => (interior_subset h).2.2.1.contDiffWithinAt,fun _ h => (interior_subset h).2.2.2⟩
  intro p hp
  have hu := ho.mem_nhds (hr hp)
  have hn := normal_near (C := A) ((hd.contDiffAt hu).continuousAt_fderiv (by simp))
    (Filter.eventually_of_mem hu hj)
    (fun i => (continuous_apply i).continuousAt.comp (ha p hp).self_of_nhds.continuousAt) (hi p hp)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hu,ha p hp,hb p hp,hn]
    with q hq hA hB hiq
  exact ⟨hq,hA,hB,hiq⟩


section Interpolation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine correction vanishes identically on full corner neighborhoods. -/
def interpolate (G : Plane → E) (a b : ℝ → E) (p : Plane) :=
  let x := a p.1 - G (alpha p.1)
  let y := b p.1 - G (beta p.1)
  G p + x + (p.2 / height p.1) • (y - x)

theorem interpolate_arcs (G : Plane → E) (a b : ℝ → E)
    (h : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, a t = G (alpha t) ∧ b t = G (beta t)) :
    interpolate G a b ∘ alpha = a ∧ interpolate G a b ∘ beta = b ∧
    ∀ r, r = 0 ∨ r = 1 → interpolate G a b =ᶠ[𝓝 (alpha r)] G := by
  have atEnd (r : ℝ) (hr : r = 0 ∨ r = 1) :
      ∀ᶠ p in 𝓝 (alpha r), interpolate G a b p = G p := by
    have hf : ContinuousAt Prod.fst (alpha r) := continuousAt_fst
    filter_upwards [hf.eventually (h r hr)] with p hp
    simp [interpolate,hp.1,hp.2]
  refine ⟨?_,?_,atEnd⟩
  · funext t
    simp [interpolate,alpha]
  · funext t
    by_cases ht : t = 0 ∨ t = 1
    · have e : beta t = alpha t := by rcases ht with rfl|rfl <;> simp [alpha,beta,height]
      exact ((e.symm ▸ atEnd t ht : ∀ᶠ p in 𝓝 (beta t), interpolate G a b p = G p).self_of_nhds).trans
        (h t ht).self_of_nhds.2.symm
    · have hn : height t ≠ 0 := mul_ne_zero (mt Or.inl ht) (sub_ne_zero.mpr (mt Or.inr ht))
      simp only [Function.comp_apply,interpolate,beta,div_self hn,one_smul]
      abel

theorem interpolate_smooth (G : Plane → E) (a b : ℝ → E)
    (h : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, a t = G (alpha t) ∧ b t = G (beta t))
    (hg : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ G q)
    (ha : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ a t)
    (hb : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ b t) :
    ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (interpolate G a b) q := by
  intro p hp
  have hm : p.1 ∈ Icc (0:ℝ) 1 := by
    rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩ <;> exact ht
  by_cases ht : p.1 = 0 ∨ p.1 = 1
  · have eq : alpha p.1 = p := by
      rcases hp with ⟨t,_,rfl⟩|⟨t,_,rfl⟩
      · rfl
      · change t = 0 ∨ t = 1 at ht
        rcases ht with rfl|rfl <;> simp [alpha,beta,height]
    have e := (interpolate_arcs G a b h).2.2 p.1 ht
    rw [eq] at e
    filter_upwards [hg p hp,eventually_eventually_nhds.mpr e] with q hq eq'
    exact hq.congr_of_eventuallyEq eq'
  have hn : height p.1 ≠ 0 := mul_ne_zero (mt Or.inl ht) (sub_ne_zero.mpr (mt Or.inr ht))
  have ca : ContDiff ℝ ∞ alpha := by unfold alpha; fun_prop
  have cb : ContDiff ℝ ∞ beta := by unfold beta height; fun_prop
  have ch : ContDiff ℝ ∞ height := by unfold height; fun_prop
  have hf : ContinuousAt Prod.fst p := continuousAt_fst
  filter_upwards [hg p hp,hf.eventually (ha.filter_mono (nhds_le_nhdsSet hm)),
    hf.eventually (hb.filter_mono (nhds_le_nhdsSet hm)),
    hf.eventually (ca.continuous.continuousAt.eventually (hg _ (.inl ⟨_,hm,rfl⟩))),
    hf.eventually (cb.continuous.continuousAt.eventually (hg _ (.inr ⟨_,hm,rfl⟩))),
    hf.eventually (ch.continuous.continuousAt.eventually_ne hn)] with q hq aq bq ga gb nq
  have x := (aq.comp q contDiffAt_fst).sub (ga.comp q (ca.contDiffAt.comp q contDiffAt_fst))
  have y := (bq.comp q contDiffAt_fst).sub (gb.comp q (cb.contDiffAt.comp q contDiffAt_fst))
  exact (hq.add x).add ((contDiffAt_snd.div (ch.contDiffAt.comp q contDiffAt_fst) nq).smul (y.sub x))

end Interpolation

theorem corner_congr {G H : Plane → Columns d} {r : ℝ} (hr : r = 0 ∨ r = 1)
    (hg : cornerFrames f g h ψ G H r)
    (ha : A =ᶠ[𝓝 (alpha r)] G) (hb : B =ᶠ[𝓝 (alpha r)] H) :
    cornerFrames f g h ψ A B r := by
  obtain ⟨X,Y,hX,hY,ht,hF,hi,ε,δ,he,hd,hp⟩ := hg
  refine ⟨X,Y,hX,hY,ht,hF,hi,ε,δ,he,hd,?_⟩
  have ht' : Tendsto (planar r) (𝓝 (r,r)) (𝓝 (alpha r)) := by
    have eq : planar r (r,r) = alpha r := by
      rcases hr with rfl|rfl <;> simp [planar,alpha,beta,height]; rfl
    have hc : Continuous (planar r) := by unfold planar alpha beta height; fun_prop
    simpa only [eq] using hc.tendsto (r,r)
  filter_upwards [hp,ht'.eventually ha,ht'.eventually hb] with p hp' e₁ e₂
  rw [e₁,e₂]
  exact hp'

theorem along_congr {γ : ℝ → Plane} (ha : along T f g γ ψ A)
    (he : A ∘ γ = B ∘ γ) : along T f g γ ψ B := by
  unfold along at *
  filter_upwards [ha] with t ht
  rw [← show A (γ t) = B (γ t) from congrFun he t]
  exact ht

def Complementary (ψ : Plane → W d) (a b : ℝ → Columns d) : Prop :=
  ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1),
    let C := normalMap ψ (beta t) ∘ Sum.elim (a t) (b t)
    LinearIndependent ℝ C ∧ Submodule.span ℝ (range C) = ⊤

/-- The data needed before passing from the two intervals to the collar.
G and H are smooth extensions of the coordinate germs. -/
structure ArcFrames (T : Ambient (d+1)) (f : M → W d) (g h : SmoothMaps L S)
    (ψ : Plane → W d) (u v : unitInterval → Space S) where
  G : Plane → Columns d
  H : Plane → Columns d
  a : ℝ → Columns d
  b : ℝ → Columns d
  c : ℝ → Columns d
  smoothG : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ G q
  smoothH : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q
  smoothA : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ a t
  smoothB : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ b t
  smoothC : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ c t
  corner : ∀ r, r = 0 ∨ r = 1 → cornerFrames f g h ψ G H r
  endsA : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, a t = G (alpha t) ∧ c t = G (beta t)
  endsB : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, b t = H (beta t)
  sheetA : along T f g alpha ψ (a ∘ Prod.fst)
  sheetB : along T f h beta ψ (b ∘ Prod.fst)
  positive : ∀ t, orientedSheet T f g u a t ∧ orientedSheet T f h v b t
  full : Complementary ψ c b

theorem extend_arcs (hc : Collar T f g h U ψ) (w : ArcFrames T f g h ψ u v) :
    ∃ (V : Set Plane) (A B : Plane → Columns d),
      IsOpen V ∧ rim ⊆ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ B V ∧
      (∀ p ∈ V, LinearIndependent ℝ (normalMap ψ p ∘ A p)) ∧
      along T f g alpha ψ A ∧ along T f h beta ψ B ∧
      (∀ t, orientedSheet T f g u (A ∘ alpha) t ∧ orientedSheet T f h v (B ∘ beta) t) ∧
      Complementary ψ (A ∘ beta) (B ∘ beta) ∧
      ∀ r, r = 0 ∨ r = 1 → cornerFrames f g h ψ A B r := by
  let A := interpolate w.G w.a w.c
  let B := interpolate w.H (w.H ∘ alpha) w.b
  have hB : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r,
      (w.H ∘ alpha) t = w.H (alpha t) ∧ w.b t = w.H (beta t) :=
    fun r hr => (w.endsB r hr).mono fun _ h => ⟨rfl,h⟩
  obtain ⟨ea,ec,eg⟩ := interpolate_arcs w.G w.a w.c w.endsA
  obtain ⟨_,eb,eh⟩ := interpolate_arcs w.H (w.H ∘ alpha) w.b hB
  have hh : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ (w.H ∘ alpha) t := by
    have ca : ContDiff ℝ ∞ alpha := by unfold alpha; fun_prop
    apply mem_nhdsSet_iff_forall.mpr
    intro t ht
    filter_upwards [ca.continuous.continuousAt.eventually (w.smoothH _ (.inl ⟨t,ht,rfl⟩))]
      with x hx
    exact hx.comp x ca.contDiffAt
  have sa : along T f g alpha ψ A := along_congr w.sheetA ea.symm
  have sb : along T f h beta ψ B := along_congr w.sheetB eb.symm
  have full : Complementary ψ (A ∘ beta) (B ∘ beta) := by
    unfold A B
    rw [ec,eb]
    exact w.full
  have hi : ∀ p ∈ rim, LinearIndependent ℝ (normalMap ψ p ∘ A p) := by
    rintro p (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · obtain ⟨_,_,_,h,_⟩ := (sa.filter_mono (nhds_le_nhdsSet ht)).self_of_nhds
      exact h
    · have hfull := (full.filter_mono (nhds_le_nhdsSet ht)).self_of_nhds
      have hlin := linearIndependent_sum.mp hfull.1
      exact hlin.1
  obtain ⟨V,ho,hr,hs,hA,hB',hn⟩ := shrink hc
    (interpolate_smooth _ _ _ w.endsA w.smoothG w.smoothA w.smoothC)
    (interpolate_smooth _ _ _ hB w.smoothH hh w.smoothB) hi
  refine ⟨V,A,B,ho,hr,hs,hA,hB',hn,sa,sb,?_,full,
    fun r h => corner_congr h (w.corner r h) (eg r h) (eh r h)⟩
  unfold A B
  rw [ea,eb]
  exact w.positive


section Paths
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def step (t : ℝ) := Real.smoothTransition (3*t-1)

theorem step_zero : step =ᶠ[𝓝 0] 0 := by
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)] with t ht
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_one : step =ᶠ[𝓝 1] 1 := by
  filter_upwards [lt_mem_nhds (show (2:ℝ)/3 < 1 by norm_num)] with t ht
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem smooth_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

def AccessibleMatrix (M : Matrix ι ι ℝ) : Prop :=
  ∃ P : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ (fun t => P t i j)) ∧
    (∀ t, 0 < (P t).det) ∧ P =ᶠ[𝓝 0] (fun _ => 1) ∧ P =ᶠ[𝓝 1] (fun _ => M)

theorem AccessibleMatrix.mul {M N : Matrix ι ι ℝ}
    (h : AccessibleMatrix M) (k : AccessibleMatrix N) : AccessibleMatrix (M*N) := by
  obtain ⟨P,hP,hp,p₀,p₁⟩ := h
  obtain ⟨Q,hQ,hq,q₀,q₁⟩ := k
  refine ⟨fun t => P t * Q t,?_,fun t => by rw [det_mul]; exact mul_pos (hp t) (hq t),?_,?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (hP i k).mul (hQ k j)
  · filter_upwards [p₀,q₀] with t ht hu
    rw [ht,hu,one_mul]
  · filter_upwards [p₁,q₁] with t ht hu
    rw [ht,hu]

theorem shear_path {i j : ι} (h : i ≠ j) (c : ℝ) :
    AccessibleMatrix (transvection i j c) := by
  refine ⟨fun t => transvection i j (step t * c),?_,fun t => by simp [h],?_,?_⟩
  · intro a b
    simp only [transvection,Matrix.add_apply,Matrix.single_apply]
    split_ifs
    · exact contDiff_const.add (smooth_step.mul contDiff_const)
    · exact contDiff_const
  · filter_upwards [step_zero] with t ht
    simp [ht]
  · filter_upwards [step_one] with t ht
    simp [ht]

theorem diagonal_pair {i j : ι} (h : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
    (SpecialLinearGroup.diag2n h c hc).1 =
    transvection i j (c-1) * (transvection j i 1 *
      (transvection i j (c⁻¹-1) * (transvection j i (-c) * 1))) := by
  ext a b
  rw [SpecialLinearGroup.diag2n_coe]
  by_cases ai : a = i
  · subst a
    simp only [transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm, Matrix.one_apply,diagonal_apply]
    by_cases bi : i = b
    · subst b; simp [h.symm]; field_simp; ring
    by_cases bj : j = b
    · subst b; simp [h]; field_simp; ring
    simp [bi,bj]
  by_cases aj : a = j
  · subst a
    simp only [transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ h,
      transvection_mul_apply_of_ne _ _ _ _ h.symm, Matrix.one_apply,diagonal_apply]
    by_cases bi : i = b
    · subst b; simp [h.symm]; field_simp; ring
    by_cases bj : j = b
    · subst b; simp [h,h.symm]
    simp [bi,bj]
  simp only [transvection_mul_apply_of_ne _ _ _ _ ai,transvection_mul_apply_of_ne _ _ _ _ aj,
    Matrix.one_apply,diagonal_apply,ite_eq_right ai,ite_eq_right aj]

theorem sl_path [Nontrivial ι] (M : SpecialLinearGroup ι ℝ) : AccessibleMatrix M.1 := by
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun N : SpecialLinearGroup ι ℝ => AccessibleMatrix N.1) M ?_ ?_ ?_
  · intro i j hij c hc
    rw [diagonal_pair,Matrix.mul_one]
    exact (shear_path hij _).mul ((shear_path hij.symm _).mul
      ((shear_path hij _).mul (shear_path hij.symm _)))
  · exact fun _ _ hij c => shear_path hij c
  · exact fun _ _ ha hb => ha.mul hb


def scaleEntry (i : ι) (x : ℝ) : Matrix ι ι ℝ :=
  diagonal fun j => if j = i then x else 1

theorem det_scaleEntry (i : ι) (x : ℝ) : (scaleEntry i x).det = x := by
  simp [scaleEntry,det_diagonal]

theorem scale_path (i : ι) {x : ℝ} (hx : 0 < x) : AccessibleMatrix (scaleEntry i x) := by
  refine ⟨fun t => scaleEntry i (1 - step t + step t*x),?_,?_,?_,?_⟩
  · intro a b
    simp only [scaleEntry,diagonal_apply]
    split_ifs <;> first | exact contDiff_const |
      exact (contDiff_const.sub smooth_step).add (smooth_step.mul contDiff_const)
  · intro t
    rw [det_scaleEntry]
    have h : 0 ≤ step t := Real.smoothTransition.nonneg _
    have k : step t ≤ 1 := Real.smoothTransition.le_one _
    rcases h.eq_or_lt with e|e
    · simp [← e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr k) (mul_pos e hx)
  · filter_upwards [step_zero] with t ht
    simp [ht,scaleEntry]
  · filter_upwards [step_one] with t ht
    simp [ht]

theorem positive_path [Nontrivial ι] (M : Matrix ι ι ℝ) (hm : 0 < M.det) :
    AccessibleMatrix M := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let N := scaleEntry i M.det⁻¹ * M
  have hn : N.det = 1 := by unfold N; rw [det_mul,det_scaleEntry,inv_mul_cancel₀ hm.ne']
  have he : scaleEntry i M.det * scaleEntry i M.det⁻¹ = 1 := by
    rw [scaleEntry,scaleEntry,diagonal_mul_diagonal]
    have eq : (fun j : ι => (if j = i then M.det else 1) *
        (if j = i then M.det⁻¹ else 1)) = fun _ => (1:ℝ) := by
      funext j
      split <;> simp [hm.ne']
    rw [eq,diagonal_one]
  have h := (scale_path i hm).mul (sl_path (⟨N,hn⟩ : SpecialLinearGroup ι ℝ))
  change AccessibleMatrix (scaleEntry i M.det * (scaleEntry i M.det⁻¹ * M)) at h
  rwa [← Matrix.mul_assoc,he,Matrix.one_mul] at h


theorem connect [Nontrivial ι] (M N : Matrix ι ι ℝ) (hm : M.det ≠ 0)
    (he : Real.sign M.det = Real.sign N.det) :
    ∃ P : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ (fun t => P t i j)) ∧
    (∀ t, (P t).det ≠ 0) ∧ P =ᶠ[𝓝 0] (fun _ => M) ∧ P =ᶠ[𝓝 1] (fun _ => N) := by
  have h : 0 < (N * M⁻¹).det := by
    have hN : N.det ≠ 0 := by
      intro h
      rw [h, Real.sign_zero,Real.sign_eq_zero_iff] at he
      exact hm he
    have e : (N * M⁻¹).det * M.det = N.det := by
      rw [← det_mul,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hm)]
    have pos : 0 < N.det * M.det := by
      rcases hm.lt_or_gt with h|h <;> rcases hN.lt_or_gt with k|k
      · exact mul_pos_of_neg_of_neg k h
      · rw [Real.sign_of_neg h,Real.sign_of_pos k] at he; norm_num at he
      · rw [Real.sign_of_pos h,Real.sign_of_neg k] at he; norm_num at he
      · exact mul_pos k h
    rw [← e, mul_assoc] at pos
    exact pos_of_mul_pos_left pos (mul_self_nonneg _)
  obtain ⟨P,hP,hp,p₀,p₁⟩ := positive_path _ h
  refine ⟨fun t => P t * M,?_,fun t => by rw [det_mul]; exact mul_ne_zero (hp t).ne' hm,?_,?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (hP i k).mul contDiff_const
  · filter_upwards [p₀] with t ht
    rw [ht,Matrix.one_mul]
  · filter_upwards [p₁] with t ht
    rw [ht,Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hm)]

theorem compress {P : ℝ → Prop} {r s : ℝ} (hrs : s ≠ r) (h : ∀ᶠ t in 𝓝 r, P t) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, P (q t)) ∧
      q =ᶠ[𝓝 r] id ∧ q =ᶠ[𝓝 s] (fun _ => r) := by
  obtain ⟨ε,he,hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.and (eventually_ne_nhds hrs.symm))
  let b : ContDiffBump r := ⟨ε/2,ε,half_pos he,half_lt_self he⟩
  have hs : ε < dist s r := lt_of_not_ge fun h => (hε (Metric.mem_closedBall.mpr h)).2 rfl
  refine ⟨fun t => r + b t * (t-r),contDiff_const.add
    (b.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_,?_⟩
  · intro t
    apply (show ∀ x ∈ Metric.closedBall r ε, P x from fun _ hx => (hε hx).1)
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul,abs_of_nonneg b.nonneg]
    by_cases ht : dist t r ≤ ε
    · exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (by rwa [Real.dist_eq] at ht)
    · rw [b.zero_of_le_dist (le_of_not_ge ht),zero_mul]
      exact he.le
  · filter_upwards [b.eventuallyEq_one] with t ht
    simp [ht]
  · filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hs)] with t ht
    change ε < dist t r at ht
    rw [b.zero_of_le_dist (le_of_lt ht),zero_mul,add_zero]

def SmoothGL (P : ℝ → Matrix ι ι ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun t => P t i j)) ∧ ∀ t, (P t).det ≠ 0

theorem SmoothGL.mul {P Q : ℝ → Matrix ι ι ℝ} (hp : SmoothGL P) (hq : SmoothGL Q) :
    SmoothGL (fun t => P t * Q t) := by
  refine ⟨?_,fun t => by rw [det_mul]; exact mul_ne_zero (hp.2 t) (hq.2 t)⟩
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hp.1 i k).mul (hq.1 k j)

theorem inverse_const {M : Matrix ι ι ℝ} (h : M.det ≠ 0) :
    SmoothGL (fun _ => M⁻¹) := by
  refine ⟨fun _ _ => contDiff_const,fun t e => ?_⟩
  have H := M.det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr h)
  rw [e,zero_mul] at H
  exact zero_ne_one H

theorem connect_germs [Nontrivial ι] (M : ℝ → Matrix ι ι ℝ)
    (h : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r,
      (M t).det ≠ 0 ∧ ∀ i j, ContDiffAt ℝ ∞ (fun u => M u i j) t)
    (he : Real.sign (M 0).det = Real.sign (M 1).det) :
    ∃ P, SmoothGL P ∧ P =ᶠ[𝓝 0] M ∧ P =ᶠ[𝓝 1] M := by
  obtain ⟨a,ha,pa,a₀,a₁⟩ := compress one_ne_zero (h 0 (.inl rfl))
  obtain ⟨b,hb,pb,b₁,b₀⟩ := compress zero_ne_one (h 1 (.inr rfl))
  have h₀ := (h 0 (.inl rfl)).self_of_nhds.1
  have h₁ := (h 1 (.inr rfl)).self_of_nhds.1
  obtain ⟨P,hP,hp,p₀,p₁⟩ := connect (M 0) (M 1) h₀ he
  have ha' : SmoothGL (M ∘ a) :=
    ⟨fun i j => contDiff_iff_contDiffAt.mpr fun t => ((pa t).2 i j).comp t ha.contDiffAt,
      fun t => (pa t).1⟩
  have hb' : SmoothGL (M ∘ b) :=
    ⟨fun i j => contDiff_iff_contDiffAt.mpr fun t => ((pb t).2 i j).comp t hb.contDiffAt,
      fun t => (pb t).1⟩
  refine ⟨_,((ha'.mul (inverse_const h₀)).mul (show SmoothGL P from ⟨hP,hp⟩)).mul
    ((inverse_const h₁).mul hb'),?_,?_⟩
  · filter_upwards [a₀,b₀,p₀] with t at' bt pt
    simp only [Function.comp_apply,at',bt,pt,id_eq]
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h₀),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h₁),Matrix.mul_one]
  · filter_upwards [a₁,b₁,p₁] with t at' bt pt
    simp only [Function.comp_apply,at',bt,pt,id_eq]
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₀),Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h₁)]

end Paths
end JointTopology.DFrameBoundary
namespace JointTopology.DFrameBoundary
open FrameBoundary DiskCollar Module Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
section Moving
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Completes (K : Submodule ℝ E) (X : ι → E) (C : κ → E) :=
  LinearIndependent ℝ (Sum.elim X C) ∧ Submodule.span ℝ (range (Sum.elim X C)) = K

variable {K : Submodule ℝ E} {X : ι → E} {C D : κ → E}

omit [FiniteDimensional ℝ E] in
theorem Completes.mem (h : Completes K X C) (i) : Sum.elim X C i ∈ K :=
  h.2 ▸ Submodule.subset_span (mem_range_self i)

theorem Completes.of_mem (h : Completes K X C) (hi : LinearIndependent ℝ (Sum.elim X D))
    (hm : ∀ i, D i ∈ K) : Completes K X D := by
  refine ⟨hi,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i|j,rfl⟩
    · exact h.mem (.inl i)
    · exact hm j
  · rw [← h.2,finrank_span_eq_card hi,finrank_span_eq_card h.1]

def move (X : ι → E) (C : κ → E) (R : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) (j : κ) :=
  (∑ i, R i j • X i) + ∑ i, P i j • C i

theorem move_block (X : ι → E) (C : κ → E) (R : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) :
    Sum.elim X (move X C R P) =
      Fintype.linearCombination ℝ (Sum.elim X C) ∘ (fromBlocks 1 R 0 P).col := by
  funext i
  rw [Function.comp_apply,Fintype.linearCombination_apply]
  cases i <;> simp [Fintype.sum_sum_type,
    Matrix.col,fromBlocks,Matrix.one_apply,move,ite_smul]

theorem move_iff (h : Completes K X C) (R : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) :
    Completes K X (move X C R P) ↔ P.det ≠ 0 := by
  have hd : (fromBlocks 1 R 0 P).det = P.det := by rw [det_fromBlocks_zero₂₁,det_one,one_mul]
  constructor
  · intro hg
    have hl := hg.1
    rw [move_block] at hl
    have hx := LinearIndependent.of_comp _ hl
    rwa [Matrix.linearIndependent_col_iff_isUnit,Matrix.isUnit_iff_isUnit_det,hd,isUnit_iff_ne_zero] at hx
  · intro hp
    refine h.of_mem ?_ ?_
    · rw [move_block]
      rw [← hd] at hp
      exact (Matrix.linearIndependent_cols_of_det_ne_zero hp).map' _
        (LinearMap.ker_eq_bot.mpr h.1.fintypeLinearCombination_injective)
    · intro j
      exact K.add_mem (K.sum_mem fun i _ => K.smul_mem _ (h.mem (.inl i)))
        (K.sum_mem fun i _ => K.smul_mem _ (h.mem (.inr i)))

theorem transition (hc : Completes K X C) (hd : Completes K X D) :
    ∃ R P, P.det ≠ 0 ∧ move X C R P = D := by
  have h (j : κ) : D j ∈ LinearMap.range (Fintype.linearCombination ℝ (Sum.elim X C)) := by
    rw [Fintype.range_linearCombination,hc.2]
    exact hd.mem (.inr j)
  choose w hw using h
  let R := Matrix.of fun i j => w j (.inl i)
  let P := Matrix.of fun i j => w j (.inr i)
  have e : move X C R P = D := by
    funext j
    simpa [Fintype.linearCombination_apply,Fintype.sum_sum_type,R,P,move] using hw j
  exact ⟨R,P,(move_iff hc R P).mp (by rwa [e]),e⟩

variable {K' : ℝ → Submodule ℝ E} {Y : ℝ → ι → E} {A B : ℝ → κ → E} {r : ℝ}

def good (K : ℝ → Submodule ℝ E) (Y : ℝ → ι → E) (A : ℝ → κ → E) (r : ℝ) :=
  ContDiffAt ℝ ∞ Y r ∧ ContDiffAt ℝ ∞ A r ∧ Completes (K r) (Y r) (A r)

theorem good.moveBy (h : good K' Y A r) {R : ℝ → Matrix ι κ ℝ} {P : ℝ → Matrix κ κ ℝ}
    (hr : ∀ i j, ContDiffAt ℝ ∞ (fun t => R t i j) r)
    (hp : ∀ i j, ContDiffAt ℝ ∞ (fun t => P t i j) r)
    (hn : (P r).det ≠ 0) :
    good K' Y (fun t => move (Y t) (A t) (R t) (P t)) r := by
  refine ⟨h.1,contDiffAt_pi.mpr fun j => ?_,(move_iff h.2.2 _ _).mpr hn⟩
  exact (ContDiffAt.sum (s := Finset.univ) fun i _ =>
    (hr i j).smul (contDiffAt_pi.mp h.1 i)).add
    (ContDiffAt.sum (s := Finset.univ) fun i _ =>
    (hp i j).smul (contDiffAt_pi.mp h.2.1 i))

theorem good.congr (h : good K' Y A r) (he : B =ᶠ[𝓝 r] A) : good K' Y B r :=
  ⟨h.1,h.2.1.congr_of_eventuallyEq he,he.eq_of_nhds.symm ▸ h.2.2⟩

def blend (A B : ℝ → κ → E) (t w : ℝ) := A t + w • (B t - A t)

theorem blend_near (ha : ∀ᶠ t in 𝓝 r, good K' Y A t)
    (hb : ∀ᶠ t in 𝓝 r, good K' Y B t) (he : A r = B r) :
    ∀ᶠ t in 𝓝 r, ∀ w ∈ Icc (0:ℝ) 1, Completes (K' t) (Y t) (blend A B t w) := by
  let H (q : ℝ × ℝ) := Sum.elim (Y q.1) (blend A B q.1 q.2)
  let U := {q | LinearIndependent ℝ (H q)}
  have hs : {r} ×ˢ Icc (0:ℝ) 1 ⊆ interior U := by
    rintro ⟨t,w⟩ ⟨(ht : t = r),_⟩
    subst t
    have h := ha.self_of_nhds
    have hc : ContinuousAt H (r,w) := by
      apply continuousAt_pi.mpr
      rintro (i|j)
      · exact (continuousAt_pi.mp h.1.continuousAt i).comp (continuousAt_fst (p := (r,w)))
      have a := (continuousAt_pi.mp h.2.1.continuousAt j).comp
        (continuousAt_fst (p := (r,w)))
      have b := (continuousAt_pi.mp hb.self_of_nhds.2.1.continuousAt j).comp
        (continuousAt_fst (p := (r,w)))
      exact a.add (continuousAt_snd.smul (b.sub a))
    have hi : LinearIndependent ℝ (H (r,w)) := by
      simpa [H,blend,← he] using h.2.2.1
    exact mem_interior_iff_mem_nhds.mpr (hc.eventually hi.eventually)
  obtain ⟨V,_,ho,_,hv,hw,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [ha,hb,ho.mem_nhds (hv (mem_singleton r))] with t h₁ h₂ ht
  intro w h
  have hi : (t,w) ∈ U := interior_subset (hsub (show (t,w) ∈ _ from ⟨ht,hw h⟩))
  refine h₁.2.2.of_mem hi fun j => ?_
  have a : A t j ∈ K' t := h₁.2.2.mem (.inr j)
  have b : B t j ∈ K' t := h₂.2.2.mem (.inr j)
  exact (K' t).add_mem a ((K' t).smul_mem _ ((K' t).sub_mem b a))

def valid (K : ℝ → Submodule ℝ E) (Y : ℝ → ι → E) (A : ℝ → κ → E) (r : ℝ) :=
  ∀ᶠ t in 𝓝 r, good K Y A t

theorem splice {m : ℝ} (hm : 0 < m) (hr : r ∈ Icc 0 m)
    (ha : ∀ t ∈ Icc 0 r, valid K' Y A t)
    (hb : ∀ t ∈ Icc r m, valid K' Y B t) (he : A r = B r) :
    ∃ C, (∀ t ∈ Icc 0 m, valid K' Y C t) ∧ C =ᶠ[𝓝 0] A ∧ C =ᶠ[𝓝 m] B := by
  have aa := ha r ⟨hr.1,le_rfl⟩
  have bb := hb r ⟨le_rfl,hr.2⟩
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.Eventually.and (Filter.Eventually.and aa bb) (blend_near aa bb he))
  let p := max l 0
  let q := min u m
  have hp : p ≤ r := max_le hl.le hr.1
  have hq : r ≤ q := le_min hu.le hr.2
  have hpq : p < q := max_lt (lt_min (hl.trans hu) (hl.trans_le hr.2))
    (lt_min (hr.1.trans_lt hu) hm)
  let w := fun t => step ((t-p)/(q-p))
  have hw : ContDiff ℝ ∞ w := smooth_step.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  let C := fun t => blend A B t (w t)
  have left (t) (ht : t ≤ p) : C =ᶠ[𝓝 t] A := by
    have lt : 3*((t-p)/(q-p))-1 < 0 := by
      have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hpq.le)
      linarith
    have cont : Continuous (fun t => 3*((t-p)/(q-p))-1) := by fun_prop
    filter_upwards [cont.continuousAt.eventually (gt_mem_nhds lt)] with x hx
    have eq : w x = 0 := Real.smoothTransition.zero_of_nonpos hx.le
    simp [C,blend,eq]
  have right (t) (ht : q ≤ t) : C =ᶠ[𝓝 t] B := by
    have lt : 1 < 3*((t-p)/(q-p))-1 := by
      have := (one_le_div (sub_pos.mpr hpq)).mpr (show q-p ≤ t-p by linarith)
      linarith
    have cont : Continuous (fun t => 3*((t-p)/(q-p))-1) := by fun_prop
    filter_upwards [cont.continuousAt.eventually (lt_mem_nhds lt)] with x hx
    have eq : w x = 1 := Real.smoothTransition.one_of_one_le hx.le
    simp [C,blend,eq]
  refine ⟨C,?_,left 0 (le_max_right _ _),right m (min_le_right _ _)⟩
  intro t ht
  rcases le_or_gt t p with ht'|ht'
  · filter_upwards [ha t ⟨ht.1,ht'.trans hp⟩,eventually_eventually_nhds.mpr (left t ht')]
      with x hx ex
    exact hx.congr ex
  rcases le_or_gt q t with ht''|ht''
  · filter_upwards [hb t ⟨hq.trans ht'',ht.2⟩,eventually_eventually_nhds.mpr (right t ht'')]
      with x hx ex
    exact hx.congr ex
  filter_upwards [Ioo_mem_nhds ((le_max_left _ _).trans_lt ht')
    (ht''.trans_le (min_le_left _ _))] with x hx
  obtain ⟨⟨a,b⟩,h⟩ := hsub hx
  exact ⟨a.1,a.2.1.add (hw.contDiffAt.smul (b.2.1.sub a.2.1)),
    h _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩⟩

theorem extend_from (ha : valid K' Y A 0)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∃ B : ℝ → κ → E, valid K' Y B t) :
    ∃ C : ℝ → κ → E, (∀ t ∈ Icc (0:ℝ) 1, valid K' Y C t) ∧ C =ᶠ[𝓝 0] A := by
  let V (C : ℝ → κ → E) : Set unitInterval := {t | valid K' Y C t.val}
  have ho (C) : IsOpen (V C) := by
    have e : V C = Subtype.val ⁻¹' interior {t | good K' Y C t} := by
      ext t; exact mem_interior_iff_mem_nhds.symm
    rw [e]; exact isOpen_interior.preimage continuous_subtype_val
  have hc : univ ⊆ ⋃ C, V C := by
    intro t _
    obtain ⟨C,h⟩ := hl t t.property
    exact mem_iUnion.mpr ⟨C,h⟩
  obtain ⟨t,ht,hmono,⟨m,hm⟩,hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hc
  have H (n : ℕ) : ∃ C : ℝ → κ → E, (∀ s ∈ Icc (0:ℝ) (t n).val, valid K' Y C s) ∧ C =ᶠ[𝓝 0] A := by
    induction n with
    | zero =>
      refine ⟨A,?_,.refl _ _⟩
      rw [ht,show (0:unitInterval).val = 0 from rfl,Icc_self]
      rintro _ (rfl : _ = (0:ℝ))
      exact ha
    | succ n ih =>
      obtain ⟨C,hC,eC⟩ := ih
      have le : (t n).val ≤ (t (n+1)).val := hmono (Nat.le_succ n)
      rcases le.eq_or_lt with e|hlt
      · rw [← e]; exact ⟨C,hC,eC⟩
      obtain ⟨D,hD⟩ := hsub n
      have hd : ∀ s ∈ Icc (t n).val (t (n+1)).val, valid K' Y D s := by
        intro s hs
        exact hD (a := ⟨s,(t n).property.1.trans hs.1,hs.2.trans (t (n+1)).property.2⟩)
          ⟨hs.1,hs.2⟩
      have h₁ := hC _ ⟨(t n).property.1,le_rfl⟩
      have h₂ := hd _ ⟨le_rfl,le⟩
      obtain ⟨R,P,hp,eq⟩ := transition h₂.self_of_nhds.2.2 h₁.self_of_nhds.2.2
      let D' := fun x => move (Y x) (D x) R P
      have hd' : ∀ s ∈ Icc (t n).val (t (n+1)).val, valid K' Y D' s := by
        intro s hs
        filter_upwards [hd s hs] with x hx
        exact hx.moveBy (P := fun _ => P) (R := fun _ => R)
          (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) hp
      obtain ⟨F,hF,ef,_⟩ := splice ((t n).property.1.trans_lt hlt)
        ⟨(t n).property.1,le⟩ hC hd' eq.symm
      exact ⟨F,hF,ef.trans eC⟩
  simpa only [hm m le_rfl,show (1:unitInterval).val = 1 from rfl] using H m

theorem move_id (X : ι → E) (C : κ → E) : move X C 0 1 = C := by
  funext j
  simp [move,Matrix.one_apply,ite_smul]

theorem finish_path [Nontrivial κ]
    (ha : ∀ t ∈ Icc (0:ℝ) 1, valid K' Y A t) (hb : valid K' Y B 1)
    {R : Matrix ι κ ℝ} {P : Matrix κ κ ℝ} (hp : 0 < P.det)
    (he : move (Y 1) (A 1) R P = B 1) :
    ∃ C : ℝ → κ → E, (∀ t ∈ Icc (0:ℝ) 1, valid K' Y C t) ∧
      C =ᶠ[𝓝 0] A ∧ C =ᶠ[𝓝 1] B := by
  obtain ⟨Q,hq,hd,q₀,q₁⟩ := positive_path P hp
  let D := fun t => move (Y t) (A t) (step t • R) (Q t)
  have hv : ∀ t ∈ Icc (0:ℝ) 1, valid K' Y D t := by
    intro t ht
    filter_upwards [ha t ht] with x hx
    exact hx.moveBy (R := fun t => step t • R) (P := Q)
      (fun i j => smooth_step.contDiffAt.smul contDiffAt_const)
      (fun i j => (hq i j).contDiffAt) (hd x).ne'
  have h₀ : D =ᶠ[𝓝 0] A := by
    filter_upwards [q₀,step_zero] with t qt st
    simp [D,qt,st,move_id]
  have h₁ : D 1 = B 1 := by
    simpa [D,q₁.eq_of_nhds,step_one.eq_of_nhds] using he
  have hB : ∀ t ∈ Icc (1:ℝ) 1, valid K' Y B t := by simpa using hb
  obtain ⟨C,hC,e₀,e₁⟩ := splice zero_lt_one ⟨zero_le_one,le_rfl⟩ hv hB h₁
  exact ⟨C,hC,e₀.trans h₀,e₁⟩

theorem move_scale (X : ι → E) (C : κ → E) (R : Matrix ι κ ℝ) (P : Matrix κ κ ℝ)
    (e : κ → ℝ) :
    move X C (R * diagonal e) (P * diagonal e) = fun j => e j • move X C R P j := by
  funext j
  simp only [move,Matrix.mul_diagonal,smul_add,Finset.smul_sum,← mul_smul,mul_comm]

theorem extend_signed [Nontrivial κ]
    (ha : valid K' Y A 0) (hb : valid K' Y B 1)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∃ B : ℝ → κ → E, valid K' Y B t) :
    ∃ (C : ℝ → κ → E) (e : κ → ℝ), (∀ j, e j = 1 ∨ e j = -1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, valid K' Y C t) ∧
      C =ᶠ[𝓝 0] A ∧ C =ᶠ[𝓝 1] (fun t j => e j • B t j) := by
  obtain ⟨D,hD,h₀⟩ := extend_from ha hl
  obtain ⟨R,P,hp,he⟩ := transition (hD _ ⟨zero_le_one,le_rfl⟩).self_of_nhds.2.2
    hb.self_of_nhds.2.2
  rcases hp.lt_or_gt with h|h
  · obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    let e : κ → ℝ := fun j => if j = i then -1 else 1
    have hd : (diagonal e).det = -1 := det_scaleEntry i _
    have hB : valid K' Y (fun t j => e j • B t j) 1 := by
      filter_upwards [hb] with t ht
      have H := ht.moveBy (P := fun _ => diagonal e) (R := fun _ => 0)
        (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) (by rw [hd]; norm_num)
      have heq (s : ℝ) : move (Y s) (B s) 0 (diagonal e) = fun j => e j • B s j := by
        simpa only [Matrix.zero_mul,Matrix.one_mul,move_id] using
          move_scale (Y s) (B s) 0 1 e
      simpa only [heq] using H
    have pos : 0 < (P * diagonal e).det := by rw [det_mul,hd]; simpa using h
    obtain ⟨C,hC,h₁,h₂⟩ := finish_path hD hB (R := R * diagonal e) pos
      (by rw [move_scale,he])
    exact ⟨C,e,by intro j; unfold e; split <;> simp,hC,h₁.trans h₀,h₂⟩
  · obtain ⟨C,hC,h₁,h₂⟩ := finish_path hD hb h he
    exact ⟨C,fun _ => 1,fun _ => .inl rfl,hC,h₁.trans h₀,by simpa using h₂⟩

theorem complete_at (hX : LinearIndependent ℝ X)
    (hx : ∀ i, X i ∈ K)
    (hd : finrank ℝ K = Fintype.card ι + Fintype.card κ) :
    ∃ C : κ → E, Completes K X C := by
  let Z := Submodule.span ℝ (range X)
  have hz : Z ≤ K := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hx i)
  obtain ⟨J,hj⟩ := Z.exists_isCompl
  let Q := J ⊓ K
  have he : Z ⊔ Q = K := by
    unfold Q
    rw [← sup_inf_assoc_of_le J hz,hj.sup_eq_top,top_inf_eq]
  have hq : Disjoint Z Q := hj.disjoint.mono_right inf_le_left
  have hdim : finrank ℝ Q = Fintype.card κ := by
    have eq := Submodule.finrank_sup_add_finrank_inf_eq Z Q
    rw [he,hq.eq_bot,finrank_bot,add_zero,hd,show finrank ℝ Z = _ from finrank_span_eq_card hX] at eq
    exact Nat.add_left_cancel eq.symm
  let b := (Module.finBasisOfFinrankEq ℝ Q hdim).reindex (Fintype.equivFin κ).symm
  let C := Q.subtype ∘ b
  have hs : Submodule.span ℝ (range C) = Q := by
    unfold C
    rw [range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  have hC : LinearIndependent ℝ C :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Q.subtype_injective)
  refine ⟨C,hX.sum_type hC (by rwa [hs]),?_⟩
  rw [Sum.elim_range,Submodule.span_union,hs]
  exact he

theorem local_complete (hX : LinearIndependent ℝ (Y r))
    (hy : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ Y t ∧ (∀ i, Y t i ∈ K' t) ∧
      finrank ℝ (K' t) = Fintype.card ι + Fintype.card κ)
    (hk : ∀ z ∈ K' r, ∃ c : ℝ → E, c r = z ∧
      ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ c t ∧ c t ∈ K' t) :
    ∃ C : ℝ → κ → E, valid K' Y C r := by
  obtain ⟨C,hC⟩ := complete_at hX hy.self_of_nhds.2.1 hy.self_of_nhds.2.2
  choose c hc hm using fun j : κ => hk (C j) (hC.mem (.inr j))
  let D := fun t j => c j t
  have ct : ContinuousAt (fun t => Sum.elim (Y t) (D t)) r := by
    apply continuousAt_pi.mpr
    rintro (i|j)
    · exact continuousAt_pi.mp hy.self_of_nhds.1.continuousAt i
    · exact (hm j).self_of_nhds.1.continuousAt
  have hi : LinearIndependent ℝ (Sum.elim (Y r) (D r)) := by
    rw [show D r = C from funext hc]
    exact hC.1
  refine ⟨D,?_⟩
  filter_upwards [hy,eventually_all.mpr hm,ct.eventually hi.eventually] with t ht hmt hit
  refine ⟨ht.1,contDiffAt_pi.mpr (fun j => (hmt j).1),hit,
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i|j,rfl⟩
    · exact ht.2.1 i
    · exact (hmt j).2
  · rw [finrank_span_eq_card hit,ht.2.2,Fintype.card_sum]

theorem det_continuous (e : Basis ι ℝ E) : Continuous e.det := by
  change Continuous fun v => (e.toMatrix v).det
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Basis.toMatrix_apply]
  exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

theorem move_det (e : Basis (ι ⊕ κ) ℝ E) (X : ι → E) (C : κ → E)
    (R : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) :
    e.det (Sum.elim X (move X C R P)) = e.det (Sum.elim X C) * P.det := by
  let M := fromBlocks (1 : Matrix ι ι ℝ) R 0 P
  have h : e.toMatrix (Sum.elim X (move X C R P)) = e.toMatrix (Sum.elim X C) * M := by
    rw [move_block]
    ext i j
    rw [Basis.toMatrix_apply,Function.comp_apply,Fintype.linearCombination_apply]
    change e.coord i (∑ k, M.col j k • Sum.elim X C k) = _
    rw [map_sum,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm,Basis.toMatrix_apply]
    rfl
  rw [Basis.det_apply,h,det_mul,show M.det = P.det by
    unfold M; rw [det_fromBlocks_zero₂₁,det_one,one_mul],Basis.det_apply]

theorem sign_const {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) : Real.sign (f 0) = Real.sign (f 1) := by
  rcases (hn 0 ⟨le_rfl,zero_le_one⟩).lt_or_gt with h|h <;>
    rcases (hn 1 ⟨zero_le_one,le_rfl⟩).lt_or_gt with k|k
  · rw [Real.sign_of_neg h,Real.sign_of_neg k]
  · obtain ⟨x,hx,hf⟩ := intermediate_value_Icc zero_le_one hc (show (0:ℝ) ∈ _ from ⟨h.le,k.le⟩)
    exact (hn _ hx hf).elim
  · obtain ⟨x,hx,hf⟩ := intermediate_value_Icc' zero_le_one hc (show (0:ℝ) ∈ _ from ⟨k.le,h.le⟩)
    exact (hn _ hx hf).elim
  · rw [Real.sign_of_pos h,Real.sign_of_pos k]

theorem extend_oriented [Nontrivial κ] (e : Basis (ι ⊕ κ) ℝ E)
    (ha : valid (fun _ => ⊤) Y A 0) (hb : valid (fun _ => ⊤) Y B 1)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∃ B : ℝ → κ → E, valid (fun _ => ⊤) Y B t)
    (he : Real.sign (e.det (Sum.elim (Y 0) (A 0))) =
      Real.sign (e.det (Sum.elim (Y 1) (B 1)))) :
    ∃ C : ℝ → κ → E, (∀ t ∈ Icc (0:ℝ) 1, valid (fun _ => ⊤) Y C t) ∧
      C =ᶠ[𝓝 0] A ∧ C =ᶠ[𝓝 1] B := by
  obtain ⟨D,hD,e₀⟩ := extend_from ha hl
  let f := fun t => e.det (Sum.elim (Y t) (D t))
  have hne (t) (ht : t ∈ Icc (0:ℝ) 1) : f t ≠ 0 :=
    isUnit_iff_ne_zero.mp ((e.is_basis_iff_det).mp (hD t ht).self_of_nhds.2.2)
  have hc : ContinuousOn f (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply (det_continuous e).continuousAt.comp (f := fun t => Sum.elim (Y t) (D t))
    have h := (hD t ht).self_of_nhds
    apply continuousAt_pi.mpr
    rintro (i|j)
    · exact continuousAt_pi.mp h.1.continuousAt i
    · exact continuousAt_pi.mp h.2.1.continuousAt j
  obtain ⟨R,P,hp,eq⟩ := transition (hD 1 ⟨zero_le_one,le_rfl⟩).self_of_nhds.2.2
    hb.self_of_nhds.2.2
  rw [← e₀.eq_of_nhds,← eq,move_det] at he
  have hs : Real.sign (f 1) = Real.sign (f 1 * P.det) := (sign_const hc hne).symm.trans he
  have pos : 0 < P.det := by
    rcases hp.lt_or_gt with h|h
    · rcases (hne 1 ⟨zero_le_one,le_rfl⟩).lt_or_gt with k|k
      · rw [Real.sign_of_neg k,Real.sign_of_pos (mul_pos_of_neg_of_neg k h)] at hs
        norm_num at hs
      · rw [Real.sign_of_pos k,Real.sign_of_neg (mul_neg_of_pos_of_neg k h)] at hs
        norm_num at hs
    · exact h
  obtain ⟨C,hC,e₁,e₂⟩ := finish_path hD hb pos eq
  exact ⟨C,hC,e₁.trans e₀,e₂⟩
end Moving
end JointTopology.DFrameBoundary
namespace JointTopology.DFrameBoundary
open FrameBoundary DiskCollar Module Set Filter Topology
open SmoothManifolds ModelData OrientationData OrientationCoverData PairData RegularLevelData TangentBundleData
open scoped ContDiff
variable {d : ℕ}
abbrev OneIdx := PUnit.{1}
abbrev TwoIdx := OneIdx ⊕ OneIdx
abbrev Fixed (d : ℕ) := Fin d ⊕ TwoIdx

def splitFirst (d : ℕ) : Fin (d+1) ≃ Fin d ⊕ OneIdx :=
  (finSuccEquiv d).trans (Equiv.optionEquivSumPUnit _)

def groupCols (d : ℕ) : Idx d ≃ Fixed d ⊕ Fin d :=
  (Equiv.sumCongr (splitFirst d) (splitFirst d)).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumAssoc _ _ _).trans (Equiv.sumComm _ _)))

def planarBasis : Basis TwoIdx ℝ Plane :=
  (Basis.singleton OneIdx ℝ).prod (Basis.singleton OneIdx ℝ)

def fixedCols (ψ : Plane → W d) (p : Plane) (b : Columns d) : Fixed d → W d :=
  Sum.elim b (fderiv ℝ ψ p ∘ planarBasis)

theorem reorder (ψ : Plane → W d) (p : Plane) (a b : Columns d) :
    Sum.elim (fixedCols ψ p b) a ∘ groupCols d =
      cols (fderiv ℝ ψ p (1,0)) (fderiv ℝ ψ p (0,1)) a b := by
  funext i
  rcases i with i|i <;> cases i using Fin.cases <;>
    simp [groupCols,splitFirst,cols,fixedCols,planarBasis]

def groupedBasis (e : Basis (Idx d) ℝ (W d)) :=
  e.reindex ((planeFirst d).trans (groupCols d))

theorem grouped_sign (e : Basis (Idx d) ℝ (W d)) (ψ : Plane → W d)
    (p : Plane) (a b : Columns d) :
    Real.sign ((groupedBasis e).det (Sum.elim (fixedCols ψ p b) a)) = normalSign e ψ p a b := by
  unfold groupedBasis
  rw [Basis.det_reindex,Equiv.coe_trans,← Function.comp_assoc,reorder]
  rfl

theorem complementary_of_full {ψ : Plane → W d} {p : Plane} {a b : Columns d}
    (hi : Function.Injective (fderiv ℝ ψ p))
    (hc : Completes ⊤ (fixedCols ψ p b) a) :
    let C := normalMap ψ p ∘ Sum.elim a b
    LinearIndependent ℝ C ∧ Submodule.span ℝ (range C) = ⊤ := by
  let D := fderiv ℝ ψ p
  let e : (Fin d ⊕ Fin d) ⊕ TwoIdx ≃ Fixed d ⊕ Fin d :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumComm _ _)
  have eq : Sum.elim (Sum.elim a b) (D ∘ planarBasis) = Sum.elim (fixedCols ψ p b) a ∘ e := by
    funext i
    rcases i with (i|j)|k <;> rfl
  have hf : LinearIndependent ℝ (Sum.elim (Sum.elim a b) (D ∘ planarBasis)) :=
    eq.symm ▸ hc.1.comp _ e.injective
  refine ⟨(normal_iff planarBasis _ hi _).mpr hf,?_⟩
  have hsp := hc.2
  rw [← e.surjective.range_comp (Sum.elim (fixedCols ψ p b) a),← eq,Sum.elim_range,
    Submodule.span_union,show Submodule.span ℝ (range (D ∘ planarBasis)) = _ from
      (show Submodule.span ℝ (range (D.toLinearMap ∘ planarBasis)) = LinearMap.range D.toLinearMap by
        rw [range_comp,← Submodule.map_span,planarBasis.span_eq,Submodule.map_top])] at hsp
  let K := LinearMap.range D.toLinearMap
  change Submodule.span ℝ (range (K.mkQ ∘ Sum.elim a b)) = ⊤
  rw [range_comp,← Submodule.map_span]
  have h := congrArg (Submodule.map K.mkQ) hsp
  have hz : K.map K.mkQ = ⊥ := by
    apply le_bot_iff.mp
    rw [Submodule.map_le_iff_le_comap]
    change K ≤ LinearMap.ker K.mkQ
    rw [Submodule.ker_mkQ]
  rw [Submodule.map_sup,hz,sup_bot_eq,Submodule.map_top,LinearMap.range_eq_top.mpr
    (Submodule.mkQ_surjective K)] at h
  exact h

variable {T : Ambient (d+1)} {o : DetData.SmoothOrientation T}

theorem coord_positive {n : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold n a M} (K : FiberCoordinates S) (c : ModelData.ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (p : c.source)
    {r : DeterminantRay S p.val} (e : Basis (Fin n) ℝ (TangentData.TangentSpace S p.val))
    (he : IsPositive r (exteriorPower.ιMulti ℝ n e)) :
    IsPositive (Module.Ray.map (determinantCoordinates K c hc p) r)
      (exteriorPower.ιMulti ℝ n (e.map (K.equiv c hc p.val p.property))) := by
  obtain ⟨hn,rfl⟩ := he
  have eq : exteriorPower.ιMulti ℝ n (e.map (K.equiv c hc p.val p.property)) =
      determinantCoordinates K c hc p (exteriorPower.ιMulti ℝ n e) := by
    change _ = exteriorPower.map n _ (exteriorPower.ιMulti ℝ n e)
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  rw [eq,Module.Ray.map_apply]
  exact ⟨_,rfl⟩

theorem ambient_ray (ht : HasStandardEuclideanChart T) (o : DetData.SmoothOrientation T) :
    ∃ r : Module.Ray ℝ (⋀[ℝ]^((d+1)+(d+1)) (W d)), ∀ (z : W d)
      (E : TangentData.TangentSpace T z ≃ₗ[ℝ] W d)
      (e : Basis (Fin ((d+1)+(d+1))) ℝ (TangentData.TangentSpace T z)),
      standardCoords T z E → IsPositive (o.val z) (exteriorPower.ιMulti ℝ _ e) →
      IsPositive r (exteriorPower.ιMulti ℝ _ (e.map E)) := by
  obtain ⟨c,hc,hu,hid⟩ := ht
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists T
  let i : W d → c.source := fun z => ⟨z,by rw [hu]; trivial⟩
  have ci : Continuous i := continuous_id.subtype_mk _
  have hr := (o.property K c hc).comp_continuous ci
  refine ⟨Module.Ray.map (determinantCoordinates K c hc (i 0)) (o.val 0),?_⟩
  intro z E e hE he
  have eq := hr.apply_eq_of_preconnectedSpace 0 z
  change Module.Ray.map (determinantCoordinates K c hc (i 0)) (o.val 0) =
    Module.Ray.map (determinantCoordinates K c hc (i z)) (o.val z) at eq
  have heq : E = K.equiv c hc z (i z).property := standard_unique hE
    ⟨c,hc,hu,hid,K.isCoordinates c hc z (i z).property⟩
  rw [eq,heq]
  exact coord_positive K c hc (i z) e he

theorem positive_det {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {r : Module.Ray ℝ (⋀[ℝ]^n V)} {b c : Basis (Fin n) ℝ V}
    (hb : IsPositive r (exteriorPower.ιMulti ℝ n b))
    (hc : IsPositive r (exteriorPower.ιMulti ℝ n c)) :
    0 < b.det c := by
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := hc
  obtain ⟨s,hs,e⟩ := ((ray_eq_iff u v).mp (hu.trans hv.symm)).exists_pos_left u v
  have h := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) e
  simp only [map_smul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Basis.det_self,smul_eq_mul,mul_one] at h
  exact hs.trans_eq h

theorem same_sign {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    {b c : Basis (Fin n) ℝ V} (hp : 0 < b.det c) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin n ≃ ι) (F : ι → V) :
    Real.sign ((b.reindex e).det F) = Real.sign ((c.reindex e).det F) := by
  rw [Basis.det_reindex,Basis.det_reindex,AlternatingMap.eq_smul_basis_det c b.det,
    smul_apply,smul_eq_mul]
  rcases lt_trichotomy (c.det (F ∘ e)) 0 with h|h|h
  · rw [Real.sign_of_neg h,Real.sign_of_neg (mul_neg_of_pos_of_neg hp h)]
  · rw [h,mul_zero]
  · rw [Real.sign_of_pos h,Real.sign_of_pos (mul_pos hp h)]

theorem common_basis (ht : HasStandardEuclideanChart T)
    {ψ : Plane → W d} {A B : Plane → Columns d} {σ : ℝ}
    (h : ∀ r, r = 0 ∨ r = 1 → NormalAt o ψ A B r σ) :
    ∃ b : Basis (Idx d) ℝ (W d), ∀ r, r = 0 ∨ r = 1 →
      normalSign b ψ (alpha r) (A (alpha r)) (B (alpha r)) = σ := by
  obtain ⟨ray,hr⟩ := ambient_ray ht o
  obtain ⟨E,e,hE,he,_⟩ := h 0 (.inl rfl)
  refine ⟨(e.map E).reindex finSumFinEquiv.symm,?_⟩
  intro r h'
  obtain ⟨F,b,hF,hb,eq⟩ := h r h'
  have hp := positive_det (V := W d) (b := e.map E) (c := b.map F)
    (hr _ E e hE he) (hr _ F b hF hb)
  let D := fderiv ℝ ψ (alpha r)
  exact (same_sign hp finSumFinEquiv.symm
    (cols (D (1,0)) (D (0,1)) (A (alpha r)) (B (alpha r)) ∘ planeFirst d)).trans eq

theorem constant_rank_top (Y : ℝ → Fixed d → W d) (A : ℝ → Columns d) {r : ℝ}
    (hy : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ Y t)
    (ha : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ A t)
    (hi : LinearIndependent ℝ (Sum.elim (Y r) (A r))) :
    valid (fun _ => ⊤) Y A r := by
  have hc : ContinuousAt (fun t => Sum.elim (Y t) (A t)) r := by
    apply continuousAt_pi.mpr
    rintro (i|j)
    · exact continuousAt_pi.mp hy.self_of_nhds.continuousAt i
    · exact continuousAt_pi.mp ha.self_of_nhds.continuousAt j
  filter_upwards [hy,ha,hc.eventually hi.eventually] with t ht ha' h
  refine ⟨ht,ha',h,Submodule.eq_of_le_of_finrank_eq le_top ?_⟩
  rw [finrank_span_eq_card h,finrank_top]
  simp [Fixed,TwoIdx,OneIdx,W,World,ModelData.Euclidean]
  omega

theorem complete_beta [Nontrivial (Fin d)] (ψ : Plane → W d) (b G : ℝ → Columns d)
    (hD : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1),
      ContDiffAt ℝ ∞ (fun t => fderiv ℝ ψ (beta t)) t ∧
      Function.Injective (fderiv ℝ ψ (beta t)))
    (hb : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ b t ∧
      LinearIndependent ℝ (normalMap ψ (beta t) ∘ b t))
    (hg : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ G t)
    (e : Basis (Idx d) ℝ (W d)) {σ : ℝ} (hn : σ ≠ 0)
    (he : ∀ r, r = 0 ∨ r = 1 → normalSign e ψ (beta r) (G r) (b r) = σ) :
    ∃ c, (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ c t) ∧ Complementary ψ c b ∧
      ∀ r, r = 0 ∨ r = 1 → c =ᶠ[𝓝 r] G := by
  let Y := fun t => fixedCols ψ (beta t) (b t)
  have hy : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ Y t := by
    filter_upwards [hD,hb] with t h k
    apply contDiffAt_pi.mpr
    rintro (i|j)
    · exact contDiffAt_pi.mp k.1 i
    · exact h.1.clm_apply contDiffAt_const
  have hl (r) (hr : r ∈ Icc (0:ℝ) 1) :
      ∃ A : ℝ → Columns d, valid (fun _ => ⊤) Y A r := by
    have hi : LinearIndependent ℝ (Y r) := (normal_iff planarBasis _
      (hD.filter_mono (nhds_le_nhdsSet hr)).self_of_nhds.2 _).mp
      (hb.filter_mono (nhds_le_nhdsSet hr)).self_of_nhds.2
    apply local_complete hi
    · filter_upwards [hy.filter_mono (nhds_le_nhdsSet hr)] with t h
      refine ⟨h,fun _ => trivial,?_⟩
      simp [Fixed,TwoIdx,OneIdx,W,World,ModelData.Euclidean]
      omega
    · exact fun z _ => ⟨fun _ => z,rfl,Eventually.of_forall fun _ => ⟨contDiffAt_const,trivial⟩⟩
  have es (r) (hr : r = 0 ∨ r = 1) :
      Real.sign ((groupedBasis e).det (Sum.elim (Y r) (G r))) = σ :=
    (grouped_sign e ψ _ _ _).trans (he r hr)
  have hv (r) (hr : r = 0 ∨ r = 1) : valid (fun _ => ⊤) Y G r := by
    have h : r ∈ Icc (0:ℝ) 1 := by rcases hr with rfl|rfl <;> simp
    apply constant_rank_top Y G (hy.filter_mono (nhds_le_nhdsSet h)) (hg r hr)
    refine (((groupedBasis e).is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr ?_)).1
    exact fun eq => hn ((es r hr).symm.trans (Real.sign_eq_zero_iff.mpr eq))
  obtain ⟨C,hC,h₀,h₁⟩ := extend_oriented (groupedBasis e) (hv 0 (.inl rfl)) (hv 1 (.inr rfl))
    hl ((es 0 (.inl rfl)).trans (es 1 (.inr rfl)).symm)
  have hall : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), good (fun _ => ⊤) Y C t :=
    mem_nhdsSet_iff_forall.mpr hC
  refine ⟨C,hall.mono fun _ h => h.2.1,?_,?_⟩
  · unfold Complementary
    filter_upwards [hall,hD] with t h k
    exact complementary_of_full k.2 h.2.2
  · rintro _ (rfl|rfl)
    · exact h₀
    · exact h₁

variable {a : ModelKind} {M : Type} [TopologicalSpace M] {S : Manifold (d+1) a M}
  {L : Axis} {g h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → W d}
  {f : M → W d} {u v : unitInterval → Space S}

structure OrientedArcs (T : Ambient (d+1)) (f : M → W d) (g h : SmoothMaps L S)
    (ψ : Plane → W d) (u v : unitInterval → Space S) where
  G : Plane → Columns d
  H : Plane → Columns d
  a : ℝ → Columns d
  b : ℝ → Columns d
  smoothG : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ G q
  smoothH : ∀ p ∈ rim, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q
  smoothA : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ a t
  smoothB : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ b t
  corner : ∀ r, r = 0 ∨ r = 1 → cornerFrames f g h ψ G H r
  endsA : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, a t = G (alpha t)
  endsB : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, b t = H (beta t)
  sheetA : along T f g alpha ψ (a ∘ Prod.fst)
  sheetB : along T f h beta ψ (b ∘ Prod.fst)
  positive : ∀ t, orientedSheet T f g u a t ∧ orientedSheet T f h v b t

theorem complete_arcs (hd : 2 ≤ d) (ht : HasStandardEuclideanChart T)
    (hf : IsSmooth S T f) (hc : Collar T f g h U ψ)
    (hu : LiftArc g u) {s : ℝ} (hs : s ≠ 0)
    (h₀ : SignAt o f (u 0) (v 0) s) (h₁ : SignAt o f (u 1) (v 1) (-s))
    (w : OrientedArcs T f g h ψ u v) :
    Nonempty (ArcFrames T f g h ψ u v) := by
  let : Nontrivial (Fin d) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨σ,hσ,hend⟩ := matching (A := w.a ∘ Prod.fst) (B := w.b ∘ Prod.fst)
    hf hc hu hs h₀ h₁ w.positive
  obtain ⟨e,he⟩ := common_basis ht (o := o) (ψ := ψ) (A := w.a ∘ Prod.fst)
    (B := w.b ∘ Prod.fst) (σ := σ) fun r hr => (hend r hr).2
  have cb : ContDiff ℝ ∞ beta := by unfold beta height; fun_prop
  have hD : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1),
      ContDiffAt ℝ ∞ (fun t => fderiv ℝ ψ (beta t)) t ∧
      Function.Injective (fderiv ℝ ψ (beta t)) := by
    apply mem_nhdsSet_iff_forall.mpr
    intro t ht
    filter_upwards [cb.continuous.continuousAt.eventually
      (hc.1.mem_nhds (hc.2.1 (.inr ⟨t,ht,rfl⟩)))] with x hx
    exact ⟨((hc.2.2.1.contDiffAt (hc.1.mem_nhds hx)).fderiv_right (m := ∞)
      (by simp)).comp x cb.contDiffAt,hc.2.2.2.2.1 _ hx⟩
  have hb : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ w.b t ∧
      LinearIndependent ℝ (normalMap ψ (beta t) ∘ w.b t) := by
    filter_upwards [w.smoothB,w.sheetB] with t ht h
    obtain ⟨_,_,_,hi,_⟩ := h
    exact ⟨ht,hi⟩
  have hg (r : ℝ) (hr : r = 0 ∨ r = 1) :
      ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ (w.G ∘ beta) t := by
    have h : r ∈ Icc (0:ℝ) 1 := by rcases hr with rfl|rfl <;> simp
    filter_upwards [cb.continuous.continuousAt.eventually
      (w.smoothG _ (.inr ⟨r,h,rfl⟩))] with t ht
    exact ht.comp t cb.contDiffAt
  have he' (r : ℝ) (hr : r = 0 ∨ r = 1) :
      normalSign e ψ (beta r) ((w.G ∘ beta) r) (w.b r) = σ := by
    have er : beta r = alpha r := by rcases hr with rfl|rfl <;> simp [alpha,beta,height]
    rw [Function.comp_apply,er,← (w.endsA r hr).self_of_nhds]
    exact he r hr
  obtain ⟨c,hs,full,ec⟩ := complete_beta ψ w.b _ hD hb hg e hσ he'
  exact ⟨⟨w.G,w.H,w.a,w.b,c,w.smoothG,w.smoothH,w.smoothA,w.smoothB,hs,w.corner,
    fun r hr => (w.endsA r hr).and (ec r hr),w.endsB,w.sheetA,w.sheetB,w.positive,full⟩⟩

end JointTopology.DFrameBoundary
namespace JointTopology.DFrameBoundary
open FrameBoundary DiskCollar Module Set Filter Topology
open SmoothManifolds ModelData OrientationData OrientationCoverData PairData RegularLevelData
  TangentBundleData DifferentialData DoubleData
open scoped ContDiff
variable {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)}
  {g h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → W d}
  {f : M → W d} {u v : unitInterval → Space S}

theorem sheet_unique (hf : IsSmooth S T f) {x : M} {K J : Submodule ℝ (W d)}
    (hk : sheetRange S T f x K) (hj : sheetRange S T f x J) : K = J := by
  obtain ⟨A,ha,_⟩ := differential_exists S T f hf x
  have hv : AtValue S T f x (f x) A := ⟨rfl,ha⟩
  have hK := hk
  obtain ⟨_,_,_,c,hc,hu,he,_⟩ := hk
  obtain ⟨B⟩ := TangentBundle.fiberCoordinates_exists T
  have ec := B.isCoordinates c hc (f x) (by rw [hu]; trivial)
  ext z
  exact (DDiskCollar.sheet_transport hf hv hK hc hu he ec z).trans
    (DDiskCollar.sheet_transport hf hv hj hc hu he ec z).symm

def SheetBasis (T : Ambient (d+1)) (f : M → W d) (g : SmoothMaps L S)
    (t : ℝ) (A : Columns d) : Prop :=
  let b : Fin (d+1) → W d := Fin.cons (deriv (f ∘ arc g) t) A
  LinearIndependent ℝ b ∧ ∀ K, sheetRange S T f (arc g t) K →
    Submodule.span ℝ (range b) = K

theorem sheet_iff {t : ℝ} {A : Columns d} {K : Submodule ℝ (W d)}
    (hf : IsSmooth S T f) (hk : sheetRange S T f (arc g t) K) :
    SheetBasis T f g t A ↔ Completes K (fun _ : OneIdx => deriv (f ∘ arc g) t) A := by
  let e := (splitFirst d).trans (Equiv.sumComm _ _)
  let v : OneIdx ⊕ Fin d → W d := Sum.elim (fun _ => deriv (f ∘ arc g) t) A
  have he : (Fin.cons (deriv (f ∘ arc g) t) A : Fin (d+1) → W d) = v ∘ e := by
    funext i
    cases i using Fin.cases <;> simp [e,v,splitFirst]
  unfold SheetBasis Completes
  dsimp only
  rw [he,linearIndependent_equiv e,e.surjective.range_comp]
  exact and_congr_right fun _ => ⟨fun h => h K hk,fun h J hj => h.trans (sheet_unique hf hk hj)⟩

theorem sheet_local (hl : HasStandardEuclideanChart L) (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) {γ : ℝ → Plane} (cg : ContDiff ℝ ∞ γ)
    (hd : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hi : ∀ t, γ t ∈ U → clean T f g γ ψ t)
    {K : ℝ → Submodule ℝ (W d)} (hk : ∀ t, sheetRange S T f (arc g t) (K t))
    {r : ℝ} (hr : γ r ∈ U) :
    ∃ A : ℝ → Columns d, valid K (fun t (_ : OneIdx) => deriv (f ∘ arc g) t) A r := by
  obtain ⟨J,hj⟩ := DDiskCollar.moving_sheet hl ht hf.1 g r
  have eq : ∀ᶠ t in 𝓝 r, K t = LinearMap.range (J t).toLinearMap :=
    hj.mono fun t h => sheet_unique hf.1 (hk t) h.2
  have hu := cg.continuous.continuousAt.eventually (hd.mem_nhds hr)
  have hc : ∀ᶠ t in 𝓝 r, clean T f g γ ψ t := hu.mono hi
  have hdv : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ (deriv (f ∘ arc g)) t := by
    filter_upwards [hu,eventually_eventually_nhds.mpr hc] with t ht ht'
    have he : f ∘ arc g =ᶠ[𝓝 t] ψ ∘ γ := ht'.mono fun _ h => h.1.symm
    have h := ((hψ.contDiffAt (hd.mem_nhds ht)).comp t cg.contDiffAt).congr_of_eventuallyEq he
    exact (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  apply local_complete
  · rw [linearIndependent_unique_iff]
    exact hc.self_of_nhds.2.1
  · filter_upwards [hdv,hc,hj,eq] with t hs h k e
    refine ⟨contDiffAt_pi.mpr fun _ => hs,?_,?_⟩
    · obtain ⟨_,_,K',hK',ha⟩ := h
      intro _
      rw [sheet_unique hf.1 (hk t) hK']
      have hle : Submodule.span ℝ {deriv (f ∘ arc g) t} ≤ K' := by rw [← ha]; exact inf_le_right
      exact hle (Submodule.subset_span (mem_singleton _))
    · rw [e,LinearMap.finrank_range_of_inj (DDiskCollar.sheet_inj hf k.2)]
      simp [OneIdx,Nat.add_comm]
  · intro z hz
    rw [eq.self_of_nhds] at hz
    obtain ⟨x,rfl⟩ := hz
    refine ⟨fun t => J t x,rfl,?_⟩
    filter_upwards [hj,eq] with t h e
    rw [e]
    exact ⟨h.1.clm_apply contDiffAt_const, x,rfl⟩

theorem unsigned_sheet (hd : 2 ≤ d) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    {γ : ℝ → Plane} (cg : ContDiff ℝ ∞ γ) (ho : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hi : ∀ t, γ t ∈ U → clean T f g γ ψ t) (hu : MapsTo γ (Icc (0:ℝ) 1) U)
    (G : ℝ → Columns d)
    (he : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ G t ∧ SheetBasis T f g t (G t)) :
    ∃ (C : ℝ → Columns d) (e : Fin d → ℝ), (∀ i, e i = 1 ∨ e i = -1) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ C t ∧ SheetBasis T f g t (C t)) ∧
      C =ᶠ[𝓝 0] G ∧ C =ᶠ[𝓝 1] (fun t i => e i • G t i) := by
  have : Nontrivial (Fin d) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  have hk (t : ℝ) : ∃ K, sheetRange S T f (arc g t) K := by
    obtain ⟨J,hJ⟩ := DDiskCollar.moving_sheet hl ht hf.1 g t
    exact ⟨_,hJ.self_of_nhds.2⟩
  choose K hK using hk
  let Y := fun t (_ : OneIdx) => deriv (f ∘ arc g) t
  have localF (r) (hr : r ∈ Icc (0:ℝ) 1) :=
    sheet_local hl ht hf cg ho hψ hi hK (hu hr)
  have hg (r : ℝ) (hr : r = 0 ∨ r = 1) : valid K Y G r := by
    obtain ⟨C,hc⟩ := localF r (by rcases hr with rfl|rfl <;> simp)
    filter_upwards [he r hr,hc] with t h ht
    exact ⟨ht.1,h.1,(sheet_iff hf.1 (hK t)).mp h.2⟩
  obtain ⟨C,e,hs,hC,e₀,e₁⟩ := extend_signed (hg 0 (.inl rfl)) (hg 1 (.inr rfl)) localF
  refine ⟨C,e,hs,mem_nhdsSet_iff_forall.mpr ?_,e₀,e₁⟩
  intro r hr
  filter_upwards [hC r hr] with t h
  exact ⟨h.2.1,(sheet_iff hf.1 (hK t)).mpr h.2.2⟩

theorem basis_lift {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] W d) (hdim : finrank ℝ V = d+1)
    {b : Fin (d+1) → W d} (hb : LinearIndependent ℝ b)
    (h : ∀ i, b i ∈ LinearMap.range L) :
    ∃ p : Basis (Fin (d+1)) ℝ V, (fun i => L (p i)) = b := by
  choose v hv using h
  have eq : L ∘ v = b := funext hv
  have hi : LinearIndependent ℝ v := LinearIndependent.of_comp L (eq.symm ▸ hb)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hi ((Fintype.card_fin _).trans hdim.symm),?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank',Function.comp_def] using eq

theorem intrinsic_basis (ht : HasStandardEuclideanChart T) (hf : IsSmooth S T f)
    {x : M} {b : Fin (d+1) → W d} (hb : LinearIndependent ℝ b)
    {K : Submodule ℝ (W d)} (hk : sheetRange S T f x K) (hm : ∀ i, b i ∈ K) :
    ∃ (D : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T (f x))
      (E : TangentData.TangentSpace T (f x) ≃ₗ[ℝ] W d)
      (p : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S x)),
      IsDifferential S T f x D ∧ standardCoords T (f x) E ∧
      (fun i => E (D (p i))) = b := by
  obtain ⟨D,hD,_⟩ := differential_exists S T f hf x
  obtain ⟨c,hc,hu,he⟩ := ht
  obtain ⟨B⟩ := TangentBundle.fiberCoordinates_exists T
  have hx : f x ∈ c.source := by rw [hu]; trivial
  let E := B.equiv c hc _ hx
  have hE := B.isCoordinates c hc _ hx
  have h (i) : E.symm (b i) ∈ LinearMap.range D :=
    (DDiskCollar.sheet_transport hf (A := D) ⟨rfl,hD⟩ hk hc hu he hE (b i)).mp (hm i)
  obtain ⟨hfin,hdim⟩ := tangent_dimension S x
  have hm' (i) : b i ∈ LinearMap.range (E.toLinearMap.comp D) := by
    obtain ⟨v,hv⟩ := h i
    exact ⟨v,(congrArg E hv).trans (E.apply_symm_apply _)⟩
  obtain ⟨p,hp⟩ := basis_lift (V := TangentData.TangentSpace S x)
    (E.toLinearMap.comp D) hdim hb hm'
  exact ⟨D,E,p,hD,⟨c,hc,hu,he,hE⟩,hp⟩

end JointTopology.DFrameBoundary

namespace JointTopology.DFrameBoundary
open FrameBoundary DiskCollar Module Set Filter Topology
open SmoothManifolds ModelData OrientationData OrientationCoverData PairData RegularLevelData
  TangentBundleData DifferentialData DoubleData
open scoped ContDiff
variable {n d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]

section Rays
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def basisRay (b : Basis (Fin n) ℝ V) : Module.Ray ℝ (⋀[ℝ]^n V) :=
  rayOfNeZero ℝ _ (OrientationProducts.basisWedge_ne_zero b)

theorem basisRay_eq {b c : Basis (Fin n) ℝ V} (h : 0 < b.det c) : basisRay b = basisRay c := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have dim : finrank ℝ (⋀[ℝ]^n V) = 1 := by
    rw [exteriorPower.finrank_eq,finrank_eq_card_basis b,Fintype.card_fin,Nat.choose_self]
  have hn := OrientationProducts.basisWedge_ne_zero b
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hn).mp dim (exteriorPower.ιMulti ℝ n c)
  have he := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hr
  simp only [map_smul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Basis.det_self,smul_eq_mul,mul_one] at he
  exact (ray_eq_iff _ _).mpr <| (exists_pos_left_iff_sameRay hn
    (OrientationProducts.basisWedge_ne_zero c)).mp ⟨r,he.symm ▸ h,hr⟩

set_option maxHeartbeats 900000 in
theorem basisRay_image {S : Manifold n a M} (K : FiberCoordinates S)
    (c : ModelData.ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (x : c.source) (p : Basis (Fin n) ℝ (TangentData.TangentSpace S x.val)) :
    Module.Ray.map (determinantCoordinates K c hc x) (basisRay p) =
      basisRay (p.map (K.equiv c hc x.val x.property)) := by
  have h := coord_positive K c hc x (r := basisRay p) p
    ⟨OrientationProducts.basisWedge_ne_zero (V := TangentData.TangentSpace S x.val) p,rfl⟩
  exact h.choose_spec.symm

theorem lifted_ray_near {S : Manifold n a M} (K : FiberCoordinates S)
    (c : ModelData.ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (u : unitInterval → Space S) (hu : Continuous u) (t : unitInterval)
    (ht : (u t).1 ∈ c.source) :
    ∀ᶠ s in 𝓝 t, ∃ hs : (u s).1 ∈ c.source,
      Module.Ray.map (determinantCoordinates K c hc ⟨(u s).1,hs⟩) (u s).2 =
        Module.Ray.map (determinantCoordinates K c hc ⟨(u t).1,ht⟩) (u t).2 := by
  let R := Module.Ray.map (determinantCoordinates K c hc ⟨(u t).1,ht⟩) (u t).2
  let U := {z : Space S | ∃ hz : z.1 ∈ c.source,
    Module.Ray.map (determinantCoordinates K c hc ⟨z.1,hz⟩) z.2 = R}
  have ho : IsOpen U := by
    change IsOpen[⨆ L : LocalOrientation S, TopologicalSpace.coinduced L.lift inferInstance] U
    rw [isOpen_iSup_iff]
    intro L
    rw [isOpen_coinduced]
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,h⟩
    let z : ↥(L.domain ∩ c.source) := ⟨x.val,x.property,hx⟩
    obtain ⟨W,hw,hz,he⟩ := (L.continuous K c hc).exists_open z
    obtain ⟨V,hV,eq⟩ := isOpen_induced_iff.mp hw
    rw [← eq] at hz
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((hV.inter c.open_source).mem_nhds (show x.val ∈ V ∩ c.source from ⟨hz,hx⟩))] with y hy
    exact ⟨hy.2,(he ⟨y.val,y.property,hy.2⟩ (by rw [← eq]; exact hy.1)).trans h⟩
  exact hu.continuousAt.eventually (ho.mem_nhds (show u t ∈ U from ⟨ht,rfl⟩))
end Rays

/-- A continuous left inverse of the linear map at the base point
detects the signs of the nearby moving bases from their ambient images. -/
theorem continuous_basis_ray {X : Type} [TopologicalSpace X]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {t : X} (b : X → Basis (Fin n) ℝ Y) (J : X → Y →L[ℝ] E)
    (A : X → Fin n → E) (hi : Function.Injective (J t))
    (hj : ContinuousAt J t) (ha : ContinuousAt A t)
    (he : ∀ᶠ s in 𝓝 t, A s = J s ∘ b s) :
    ∀ᶠ s in 𝓝 t, basisRay (b s) = basisRay (b t) := by
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let F := fun s => L.comp (J s)
  have e : (F t).toLinearMap = LinearMap.id := LinearMap.ext hL
  have hF : ContinuousAt (fun s => LinearMap.det (F s).toLinearMap) t :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (f := F) (continuousAt_const.clm_comp hj)
  have pos : 0 < LinearMap.det (F t).toLinearMap := by rw [e,LinearMap.det_id]; exact zero_lt_one
  have hA : ContinuousAt (fun s => (b t).det (L ∘ A s)) t := by
    apply (det_continuous (b t)).continuousAt.comp (f := fun s => L ∘ A s)
    exact continuousAt_pi.mpr fun i => L.continuous.continuousAt.comp (continuousAt_pi.mp ha i)
  have hpos : 0 < (b t).det (L ∘ A t) := by
    rw [he.self_of_nhds,← Function.comp_assoc]
    change 0 < (b t).det ((F t).toLinearMap ∘ b t)
    rw [e]
    change 0 < (b t).det (b t)
    rw [Basis.det_self]; exact zero_lt_one
  filter_upwards [he,hA.eventually (lt_mem_nhds hpos),hF.eventually (lt_mem_nhds pos)] with s es hs hp
  rw [es,← Function.comp_assoc] at hs
  change 0 < (b t).det ((F s).toLinearMap ∘ b s) at hs
  rw [Basis.det_comp] at hs
  exact (basisRay_eq (pos_of_mul_pos_right hs hp.le)).symm

variable {S : Manifold (d+1) a M} {T : Ambient (d+1)}
  {f : M → W d} {u : unitInterval → Space S}

theorem ray_congr {X : Type} {a b c d : X} (h : a = b) (k : c = d) : a = c ↔ b = d := by rw [h,k]

set_option maxHeartbeats 1300000 in
/-- In one chart the given lift and the ray of the moving sheet basis
are both locally constant in determinant coordinates. -/
theorem transported_orientation (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) (hu : Continuous u)
    (D : ∀ t, TangentData.TangentSpace S (u t).1 →ₗ[ℝ] TangentData.TangentSpace T (f (u t).1))
    (E : ∀ t, TangentData.TangentSpace T (f (u t).1) ≃ₗ[ℝ] W d)
    (p : ∀ t, Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S (u t).1))
    (hd : ∀ t, IsDifferential S T f (u t).1 (D t))
    (he : ∀ t, standardCoords T (f (u t).1) (E t))
    (A : unitInterval → Fin (d+1) → W d) (ha : Continuous A)
    (hA : ∀ t, (fun i => E t (D t (p t i))) = A t) :
    IsLocallyConstant (fun t => basisRay (p t) = (u t).2) := by
  classical
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  let x := fun s => (u s).1
  have cx : Continuous x := OrientationCover.continuous_projection.comp hu
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (x t)
  obtain ⟨b,hb,hU,hb'⟩ := ht
  have hfm (s) : f (x s) ∈ b.source := by rw [hU]; trivial
  obtain ⟨V,ho,hV,P,hP,eP⟩ := (hf.1 (x t)).2 _ hc _ hb hx (hfm t)
  let C := fun z => (c z).val
  let J := fun s => fderiv ℝ P (C (x s))
  have hp := hP.contDiffAt (ho.mem_nhds hV)
  have cc : ContinuousAt C (x t) := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have hj : ContinuousAt J t :=
    (hp.continuousAt_fderiv (by simp)).comp (f := C ∘ x) (cc.comp cx.continuousAt)
  have hi : Function.Injective (J t) := by
    have hi' := (MapClasses.chart_invariants S T f
      (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1) (x t) c b hc hb hx (hfm t)).2.1.mp (hf.2 _)
    have eq : FiniteRegularityData.chartDerivative c b f (x t) = J t :=
      FiniteRegularity.coordinateDerivative_eq c _ _ hx _
        ⟨P,(hp.differentiableAt (by simp)).hasFDerivAt,eP⟩
    rwa [eq] at hi'
  let q (s) := if h : x s ∈ c.source then (p s).map (K.equiv c hc (x s) h)
    else Pi.basisFun ℝ (Fin (d+1))
  have eq : ∀ᶠ s in 𝓝 t, A s = J s ∘ q s := by
    filter_upwards [cx.continuousAt.eventually (c.open_source.eventually_mem hx),
      cx.continuousAt.eventually (cc.eventually (ho.eventually_mem hV)),
      cx.continuousAt.eventually eP.eventuallyEq_nhds] with s hs hv hP'
    have ec : IsChartCoordinates T (f (x s)) b (E s) := by
      obtain ⟨F⟩ := TangentBundle.fiberCoordinates_exists T
      have h := F.isCoordinates b hb _ (hfm s)
      have eq := standard_unique (he s) (show standardCoords T (f (x s)) _ from ⟨b,hb,hU,hb',h⟩)
      rw [eq]
      exact h
    have H := differential_jacobian S T f hf.1 (x s) (D s) (hd s) c b hc hb hs
      (hfm s) _ (E s) (K.isCoordinates c hc _ hs) ec V P ho hv hP hP'
    rw [← hA s,show q s = _ from dite_eq_left hs]
    funext i
    exact H (p s i)
  have hy := continuous_basis_ray q J A hi hj ha.continuousAt eq
  filter_upwards [hy,lifted_ray_near K c hc u hu t hx] with s hs h
  obtain ⟨hz,heq⟩ := h
  have hq (w) (hw : x w ∈ c.source) :
      Module.Ray.map (determinantCoordinates K c hc ⟨x w,hw⟩) (basisRay (p w)) =
        basisRay (q w) := by
    unfold q
    rw [dite_eq_left hw]
    exact basisRay_image K c hc ⟨x w,hw⟩ (p w)
  apply propext
  exact ((Module.Ray.map (determinantCoordinates K c hc ⟨x s,hz⟩)).injective.eq_iff.symm.trans
    ((ray_congr (hq s hz) heq).trans
      ((ray_congr (hs.trans (hq t hx).symm) rfl).trans
        (Module.Ray.map (determinantCoordinates K c hc ⟨x t,hx⟩)).injective.eq_iff)))

section Flip
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def flipBasis (b : Basis (Fin n) ℝ V) (j : Fin n) :=
  b.unitsSMul (fun i => if i = j then -1 else 1)

end Flip

variable {L : Axis} {g : SmoothMaps L S}

set_option maxHeartbeats 800000 in
theorem intrinsic_positive (u : Space S)
    (p : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S u.1))
    (h : basisRay p = u.2) : IsPositive u.2 (exteriorPower.ιMulti ℝ (d+1) p) := by
  have hn : exteriorPower.ιMulti ℝ (d+1) p ≠ 0 := by
    intro hz
    let φ := exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := TangentData.TangentSpace S u.1)
      (N := ℝ) (n := d+1) (Basis.det (M := TangentData.TangentSpace S u.1) p)
    have he := congrArg φ hz
    simp [φ] at he
    exact one_ne_zero ((Basis.det_self (M := TangentData.TangentSpace S u.1) p).symm.trans he)
  exact ⟨hn,h⟩

set_option maxHeartbeats 400000 in
theorem reverse_column (u : Space S) (z : W d)
    (D : TangentData.TangentSpace S u.1 →ₗ[ℝ] TangentData.TangentSpace T z)
    (E : TangentData.TangentSpace T z ≃ₗ[ℝ] W d)
    (p : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S u.1)) (j : Fin d)
    (x : W d) (C : Fin d → W d)
    (hp : (fun i => E (D (p i))) = Fin.cons x C)
    (hn : u.2 = -basisRay (V := TangentData.TangentSpace S u.1) p) :
    ∃ q : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S u.1),
      IsPositive u.2 (exteriorPower.ιMulti ℝ (d+1) q) ∧
      (fun i => E (D (q i))) = Fin.cons x (fun i => (if i = j then (-1:ℝ) else 1) • C i) := by
  let q : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S u.1) :=
    flipBasis (V := TangentData.TangentSpace S u.1) p j.succ
  have eq : ⇑q = Function.update (⇑p) j.succ (-p j.succ) := by
    funext i
    by_cases h : i = j.succ <;> simp [q,flipBasis,Basis.unitsSMul_apply,Units.smul_def,h]
  have hw : exteriorPower.ιMulti ℝ (d+1) q = -exteriorPower.ιMulti ℝ (d+1) p := by
    rw [eq,← neg_one_smul ℝ (p j.succ),AlternatingMap.map_update_smul,Function.update_eq_self,neg_one_smul]
  have hq : basisRay (V := TangentData.TangentSpace S u.1) q = -basisRay (V := TangentData.TangentSpace S u.1) p := by
    unfold basisRay
    rw [neg_rayOfNeZero]
    exact (ray_eq_iff _ _).mpr (hw ▸ SameRay.rfl)
  have heq : basisRay (V := TangentData.TangentSpace S u.1) q = u.2 := hq.trans hn.symm
  refine ⟨q,intrinsic_positive u q heq,?_⟩
  funext i
  have he := congrFun hp i
  rw [eq]
  cases i using Fin.cases with
  | zero => simpa [Function.update_of_ne (Fin.succ_ne_zero j).symm] using he
  | succ i =>
    by_cases h : i = j
    · subst i
      simp at he
      simp only [Function.update_self,Fin.cons_succ,ite_true]
      rw [← neg_one_smul ℝ (p j.succ),map_smul,map_smul,he]
    · simpa [h] using he

set_option maxHeartbeats 1200000 in
/-- On the connected interval it suffices to correct the sheet
orientation once. The leading tangent column is unchanged. -/
theorem orient_basis (hd : 2 ≤ d) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (hu : LiftArc g u) (C : ℝ → Columns d)
    (hb : ∀ t : unitInterval, SheetBasis T f g t.val (C t.val))
    (ha : Continuous (fun t : unitInterval =>
      (Fin.cons (deriv (f ∘ arc g) t.val) (C t.val) : Fin (d+1) → W d))) :
    ∃ e : Fin d → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ t, orientedSheet T f g u (fun s i => e i • C s i) t := by
  let A := fun t : unitInterval =>
    (Fin.cons (deriv (f ∘ arc g) t.val) (C t.val) : Fin (d+1) → W d)
  have H (t : unitInterval) : ∃ (D : TangentData.TangentSpace S (u t).1 →ₗ[ℝ] TangentData.TangentSpace T (f (u t).1))
      (E : TangentData.TangentSpace T (f (u t).1) ≃ₗ[ℝ] W d)
      (p : Basis (Fin (d+1)) ℝ (TangentData.TangentSpace S (u t).1)),
      IsDifferential S T f (u t).1 D ∧ standardCoords T (f (u t).1) E ∧
      (fun i => E (D (p i))) = A t := by
    obtain ⟨J,hJ⟩ := DDiskCollar.moving_sheet hl ht hf.1 g t.val
    have hk := hJ.self_of_nhds.2
    have hm (i) : A t i ∈ LinearMap.range (J t.val).toLinearMap := by
      rw [← (hb t).2 _ hk]
      exact Submodule.subset_span (mem_range_self i)
    have eq : (u t).1 = arc g t.val := hu.2 t
    rw [← eq] at hk
    exact intrinsic_basis ht hf.1 (b := A t) (hb t).1 hk hm
  choose D E p hD hE hp using H
  have hc := transported_orientation ht hf hu.1 D E p hD hE A ha hp
  by_cases h : basisRay (p 0) = (u 0).2
  · refine ⟨fun _ => 1,fun _ => Or.inl rfl,fun t => ⟨D t,E t,p t,hD t,hE t,?_,?_⟩⟩
    · exact intrinsic_positive (u t) (p t) ((hc.apply_eq_of_preconnectedSpace 0 t).mp h)
    · simpa only [one_smul] using hp t
  let j : Fin d := ⟨0,by omega⟩
  let e := fun i => if i = j then (-1:ℝ) else 1
  refine ⟨e,by intro i; unfold e; split <;> simp,?_⟩
  intro t
  have hn : (u t).2 = -basisRay (V := TangentData.TangentSpace S (u t).1) (p t) :=
    (OrientationResults.determinant_ray_eq_or_neg S (u t).1 (u t).2 (basisRay (p t))).resolve_left
      (fun ht => h ((hc.apply_eq_of_preconnectedSpace t 0).mp ht.symm))
  obtain ⟨q,hq,eq⟩ := reverse_column (u t) _ (D t) (E t) (p t) j
    (deriv (f ∘ arc g) t.val) (C t.val) (hp t) hn
  exact ⟨D t,E t,q,hD t,hE t,hq,eq⟩

variable {h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → W d}
  {v : unitInterval → Space S}

/-- Changing signs of the transverse vectors leaves the first vector
of the basis fixed and preserves its span. -/
theorem SheetBasis.signs {t : ℝ} {C : Columns d} (hb : SheetBasis T f g t C)
    (hf : IsSmooth S T f) {K : Submodule ℝ (W d)} (hk : sheetRange S T f (arc g t) K)
    {e : Fin d → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) :
    SheetBasis T f g t (fun i => e i • C i) := by
  let Y := fun _ : OneIdx => deriv (f ∘ arc g) t
  have hm : move Y C 0 (Matrix.diagonal e) = fun i => e i • C i := by
    simpa only [Matrix.zero_mul,Matrix.one_mul,move_id] using move_scale Y C 0 1 e
  rw [sheet_iff hf hk,← hm]
  apply (move_iff ((sheet_iff hf hk).mp hb) _ _).mpr
  rw [Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases he i with h|h <;> rw [h] <;> norm_num

theorem continuous_columns {γ : ℝ → Plane} (cg : ContDiff ℝ ∞ γ)
    (ho : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hi : ∀ t, γ t ∈ U → clean T f g γ ψ t) (hu : MapsTo γ (Icc (0:ℝ) 1) U)
    {C : ℝ → Columns d} (hC : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ C t) :
    Continuous (fun t : unitInterval =>
      (Fin.cons (deriv (f ∘ arc g) t.val) (C t.val) : Fin (d+1) → W d)) := by
  have hD : Continuous (fun t : unitInterval => deriv (f ∘ arc g) t.val) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hm := ho.mem_nhds (hu t.property)
    have he : f ∘ arc g =ᶠ[𝓝 t.val] ψ ∘ γ :=
      (cg.continuous.continuousAt.eventually hm).mono fun _ h => (hi _ h).1.symm
    have hs := ((hψ.contDiffAt hm).comp t.val cg.contDiffAt).congr_of_eventuallyEq he
    have hd : ContDiffAt ℝ ∞ (deriv (f ∘ arc g)) t.val :=
      (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    exact hd.continuousAt.comp (f := fun s : unitInterval => s.val)
      continuous_subtype_val.continuousAt
  have hc : Continuous (fun t : unitInterval => C t.val) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hC.filter_mono (nhds_le_nhdsSet t.property)).self_of_nhds.continuousAt.comp
      continuous_subtype_val.continuousAt
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hD
  | succ i => simpa only [Fin.cons_succ,Function.comp_def] using (continuous_apply i).comp hc

/-- Frame the sheet along one lifted arc. The signs at each end include
the orientation correction, which is constant on the whole interval. -/
theorem signed_sheet (hd : 2 ≤ d) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (hw : LiftArc g u) {γ : ℝ → Plane} (cg : ContDiff ℝ ∞ γ)
    (first : ∀ t, (γ t).1 = t)
    (ho : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hi : ∀ t, γ t ∈ U → clean T f g γ ψ t) (hu : MapsTo γ (Icc (0:ℝ) 1) U)
    (G : ℝ → Columns d)
    (hg : ∀ r, r = 0 ∨ r = 1 → ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ G t ∧ SheetBasis T f g t (G t)) :
    ∃ (A : ℝ → Columns d) (ε : ℝ → Fin d → ℝ),
      (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContDiffAt ℝ ∞ A t) ∧
      along T f g γ ψ (A ∘ Prod.fst) ∧ (∀ t, orientedSheet T f g u A t) ∧
      ∀ r, r = 0 ∨ r = 1 → (∀ i, ε r i = 1 ∨ ε r i = -1) ∧
        ∀ᶠ t in 𝓝 r, A t = fun i => ε r i • G t i := by
  obtain ⟨C,e,he,hC,h₀,h₁⟩ := unsigned_sheet hd hl ht hf cg ho hψ hi hu G hg
  have hs (t : unitInterval) := (hC.filter_mono (nhds_le_nhdsSet t.property)).self_of_nhds
  obtain ⟨b,hb,hpos⟩ := orient_basis hd hl ht hf hw C (fun t => (hs t).2)
    (continuous_columns cg ho hψ hi hu (hC.mono fun _ h => h.1))
  let A : ℝ → Columns d := fun t i => b i • C t i
  let ε := fun r : ℝ => if r = 0 then b else fun i => b i * e i
  refine ⟨A,ε,?_,?_,hpos,?_⟩
  · filter_upwards [hC] with t ht
    exact contDiffAt_pi.mpr fun i => (contDiffAt_const (c := b i)).smul (contDiffAt_pi.mp ht.1 i)
  · have hc : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), clean T f g γ ψ t := by
      apply mem_nhdsSet_iff_forall.mpr
      intro t h
      exact (cg.continuous.continuousAt.eventually (ho.mem_nhds (hu h))).mono hi
    apply along_of_sheet_basis γ hc
    filter_upwards [hc,hC] with t ht h
    obtain ⟨_,_,K,hk,_⟩ := ht
    change SheetBasis T f g t (A (γ t).1)
    rw [first]
    exact h.2.signs hf.1 hk hb
  · rintro r (rfl|rfl)
    · simp only [ε,ite_eq_left rfl]
      refine ⟨hb,?_⟩
      filter_upwards [h₀] with t heq
      simp only [A,heq]
    · simp only [ε,ite_eq_right one_ne_zero]
      constructor
      · intro i
        rcases hb i with h|h <;> rcases he i with k|k <;> simp [h,k]
      · filter_upwards [h₁] with t heq
        simp only [A,heq,mul_smul]

theorem oriented_arcs (hS : IsClosedManifold S) (hd : 2 ≤ d)
    (hl : HasStandardEuclideanChart L) (ht : HasStandardEuclideanChart T)
    (hf : IsSmoothImmersion S T f) (hc : Collar T f g h U ψ)
    (hu : LiftArc g u) (hv : LiftArc h v) : Nonempty (OrientedArcs T f g h ψ u v) := by
  obtain ⟨G,H,hGH⟩ := DFrameCornerGerms.corner_germs hS hd hl ht hf hc
  have ca : ContDiff ℝ ∞ alpha := by unfold alpha; fun_prop
  have cb : ContDiff ℝ ∞ beta := by unfold beta height; fun_prop
  have tb (r : ℝ) (hr : r = 0 ∨ r = 1) : Tendsto beta (𝓝 r) (𝓝 (alpha r)) := by
    rw [DDiskCollar.end_eq r hr]
    exact cb.continuous.tendsto _
  have ma : MapsTo alpha (Icc (0:ℝ) 1) U := fun t h => hc.2.1 (.inl ⟨t,h,rfl⟩)
  have mb : MapsTo beta (Icc (0:ℝ) 1) U := fun t h => hc.2.1 (.inr ⟨t,h,rfl⟩)
  have hg (r : ℝ) (hr : r = 0 ∨ r = 1) :
      ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ (G ∘ alpha) t ∧ SheetBasis T f g t (G (alpha t)) := by
    obtain ⟨_,hs,hb⟩ := hGH r hr
    filter_upwards [(ca.continuous.tendsto r).eventually hs,hb] with t ht h
    exact ⟨ht.1.comp t ca.contDiffAt,h.1⟩
  have hh (r : ℝ) (hr : r = 0 ∨ r = 1) :
      ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ (H ∘ beta) t ∧ SheetBasis T f h t (H (beta t)) := by
    obtain ⟨_,hs,hb⟩ := hGH r hr
    filter_upwards [(tb r hr).eventually hs,hb] with t ht h
    exact ⟨ht.2.comp t cb.contDiffAt,h.2⟩
  obtain ⟨a,ε,sa,ha,pa,ea⟩ := signed_sheet hd hl ht hf hu ca (fun _ => rfl)
    hc.1 hc.2.2.1 hc.2.2.2.2.2.1 ma (G ∘ alpha) hg
  obtain ⟨b,δ,sb,hb,pb,eb⟩ := signed_sheet hd hl ht hf hv cb (fun _ => rfl)
    hc.1 hc.2.2.1 hc.2.2.2.2.2.2.1 mb (H ∘ beta) hh
  obtain ⟨G',H',sG,sH,he⟩ := DFrameSignedPatch.patch hS hd hl ht hf hc G H
    (fun r hr => ⟨(hGH r hr).1,(hGH r hr).2.1⟩) ε δ
    (fun r hr => ⟨(ea r hr).1,(eb r hr).1⟩)
  refine ⟨⟨G',H',a,b,fun _ _ => Eventually.of_forall fun _ => sG.contDiffAt,
    fun _ _ => Eventually.of_forall fun _ => sH.contDiffAt,sa,sb,fun r hr => (he r hr).1,
    ?_,?_,ha,hb,fun t => ⟨pa t,pb t⟩⟩⟩
  · intro r hr
    filter_upwards [(ca.continuous.tendsto r).eventually (he r hr).2,(ea r hr).2] with t h k
    exact k.trans h.1.symm
  · intro r hr
    filter_upwards [(tb r hr).eventually (he r hr).2,(eb r hr).2] with t h k
    exact k.trans h.2.symm

/-- Compatible sheet frames and the common normal orientation at the two
corners, with a complementary extension along the second arc. -/
theorem boundary : FrameBoundary.boundaryType := by
  intro d a M _ S L T hS hd hl ht f hf g h U ψ hc u v hu hv o s hs h₀ h₁
  obtain ⟨w⟩ := oriented_arcs hS hd hl ht hf hc hu hv
  obtain ⟨w'⟩ := complete_arcs hd ht hf.1 hc hu hs h₀ h₁ w
  obtain ⟨V,A,B,ho,hr,hsub,hA,hB,hi,sa,sb,hor,hfull,hcorn⟩ := extend_arcs hc w'
  obtain ⟨σ,hσ,hend⟩ := matching (A := A) (B := B) hf.1 hc hu hs h₀ h₁ hor
  exact ⟨V,A,B,σ,ho,hr,hsub,hA,hB,hi,sa,sb,hor,hfull,hσ,fun r h => ⟨hcorn r h,hend r h⟩⟩

end JointTopology.DFrameBoundary
