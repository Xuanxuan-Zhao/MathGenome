import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullStable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullCancel

noncomputable section
namespace IndexGeometry.TOP08.OddNullCancel
open GEO12 IndexGeometry.TOP08.Geometry IntersectionSpec OddNullTraceSpec OddNullStableSpec OddNullStable
open Set Topology MeasureTheory Filter
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open private sard from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition

open OddNullRound
variable {M : Space} [CompactSpace M] {n : ℕ}

/-- Continuous selection for an affine inequality on a closed set. -/
lemma scalar {S : Set M} (hs : IsClosed S) (a b : M → ℝ)
    (ca : Continuous a) (cb : Continuous b)
    (ok : ∀ x ∈ S, b x = 0 → 0 < a x) :
    ∃ c : C(M,ℝ), ∀ x ∈ S, 0 < a x + c x * b x := by
  let U := fun x => {z : ℝ | x ∈ S → 0 < a x + z * b x}
  have cv (x) : Convex ℝ (U x) := by
    intro p hp q hq s t h k e hx
    simp only [smul_eq_mul]
    nlinarith [show 0 < s * (a x + p*b x) + t * (a x + q*b x) from
      by rcases h.eq_or_lt with rfl|h'
         · simpa [show t = 1 by linarith] using hq hx
         · exact add_pos_of_pos_of_nonneg (mul_pos h' (hp hx)) (mul_nonneg k (hq hx).le),
      congrArg (fun z => z * a x) e]
  have localU (x) : ∃ z, ∀ᶠ y in 𝓝 x, z ∈ U y := by
    by_cases h : x ∈ S
    · obtain ⟨z,hz⟩ : ∃ z, 0 < a x + z * b x := by
        by_cases e : b x = 0
        · exact ⟨0,by simpa using ok x h e⟩
        exact ⟨(1-a x)/b x,by rw [div_mul_cancel₀ _ e]; linarith⟩
      exact ⟨z, ((isOpen_lt continuous_const (ca.add (continuous_const.mul cb))).eventually_mem
        hz).mono (fun _ hy _ => hy)⟩
    exact ⟨0,(hs.isOpen_compl.eventually_mem h).mono fun _ hy e => (hy e).elim⟩
  obtain ⟨c,hc⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model (n:=⊤) cv localU
  exact ⟨⟨c,c.contMDiff.continuous⟩,hc⟩

/-- A positive test vector along the zero set of a, avoiding zero on the interior
by a small translation through regular values. -/
lemma direction (dim : M.dim < n) (a : M → ℝ) (ca : Continuous a)
    (b : M → E n →ₗ[ℝ] ℝ) (cb : Continuous fun p : M × E n => b p.1 p.2)
    (nz : ∀ x, a x = 0 → ∃ v, 0 < b x v) :
    ∃ g : C(M,E n), (∀ x, a x = 0 → 0 < b x (g x)) ∧
      ∀ x ∈ M.model.interior M, g x ≠ 0 := by
  let U := fun x => {z : E n | a x = 0 → 0 < b x z}
  have cv (x) : Convex ℝ (U x) := by
    intro p hp q hq s t h k e hx
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rcases h.eq_or_lt with rfl|h'
    · simpa [show t = 1 by linarith] using hq hx
    exact add_pos_of_pos_of_nonneg (mul_pos h' (hp hx)) (mul_nonneg k (hq hx).le)
  have localU (x) : ∃ z, ∀ᶠ y in 𝓝 x, z ∈ U y := by
    by_cases h : a x = 0
    · obtain ⟨z,hz⟩ := nz x h
      have c : Continuous fun y => b y z := cb.comp (continuous_id.prodMk continuous_const)
      exact ⟨z, ((isOpen_lt continuous_const c).eventually_mem hz).mono (fun _ hy _ => hy)⟩
    exact ⟨0, ((isOpen_ne_fun ca continuous_const).eventually_mem h).mono fun _ hy e => (hy e).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model (n:=⊤) cv localU
  let S := {x | a x = 0}
  have cs : IsCompact S := (isClosed_eq ca continuous_const).isCompact
  have c : Continuous fun p : M × E n => b p.1 (g p.1 - p.2) :=
    cb.comp (continuous_fst.prodMk ((g.contMDiff.continuous.comp continuous_fst).sub continuous_snd))
  obtain ⟨_,V,_,op,hs,hv,sub⟩ := generalized_tube_lemma cs (isCompact_singleton (x:=(0:E n)))
    (isOpen_lt (continuous_const (y:=(0:ℝ))) c) (by
      rintro ⟨x,z⟩ ⟨hx,hz⟩
      change z = 0 at hz
      subst z
      simpa using hg x hx)
  obtain ⟨p,hp,reg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (op.measure_pos volume ⟨0,hv rfl⟩).ne'
    (ae_restrict_of_ae (sard M.model g (M.model.interior M)
      (M.model.isOpen_interior (n:=∞) (by simp)) (Subset.rfl) (fun x _ => g.contMDiff x)))
  refine ⟨⟨fun x => g x - p,g.contMDiff.continuous.sub continuous_const⟩,
    fun x hx => sub (a:=(x,p)) ⟨hs hx,hp⟩,?_⟩
  intro x hx e
  have bd := LinearMap.finrank_le_finrank_of_surjective
    (f := (mvfderiv M.model g x).toLinearMap) (reg x hx (sub_eq_zero.mp e))
  change Module.finrank ℝ (E n) ≤ Module.finrank ℝ (E M.dim) at bd
  simp [E] at bd
  omega

def shear (u : E n →ₗ[ℝ] ℝ) (w : E n) : (E n × ℝ) →ₗ[ℝ] (E n × ℝ) where
  toFun p := (p.1 + p.2 • w, p.2 + u (p.1 + p.2 • w))
  map_add' := by intros; simp [add_smul]; abel; trivial
  map_smul' := by intros; simp [smul_add,smul_smul]; ring

lemma shear_inj (u : E n →ₗ[ℝ] ℝ) (w : E n) : Function.Injective (shear u w) := by
  rintro ⟨x,r⟩ ⟨y,s⟩ e
  change (x + r • w,r + u (x + r • w)) = (y + s • w,s + u (y + s • w)) at e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  rw [h] at k
  obtain rfl := add_right_cancel k
  exact Prod.ext (add_right_cancel h) rfl

/-- Two source shears give a positive last entry while fixing the boundary hyperplane. -/
lemma pivot (dim : M.dim < n) (r : M → (E n × ℝ) →ₗ[ℝ] ℝ)
    (cr : Continuous fun p : M × E n × ℝ => r p.1 p.2)
    (onto : ∀ x, Function.Surjective (r x))
    (bd : ∀ x ∈ M.model.boundary M, ∀ p, r x p = p.2) :
    ∃ H : M → (E n × ℝ) →ₗ[ℝ] (E n × ℝ),
      Continuous (fun p : M × E n × ℝ => H p.1 p.2) ∧
      (∀ x, Function.Injective (H x)) ∧ (∀ x, 0 < r x (H x (0,1))) ∧
      ∀ x ∈ M.model.boundary M, ∀ v, H x (v,0) = (v,0) := by
  let a := fun x => r x (0,1)
  let b := fun x => (r x).comp (LinearMap.inl ℝ (E n) ℝ)
  have eq (x) (v : E n) (s : ℝ) : r x (v,s) = b x v + s * a x := by
    change r x (v,s) = r x (v,0) + s * r x (0,1)
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp
  have ca : Continuous a := cr.comp (continuous_id.prodMk continuous_const)
  have cb : Continuous fun p : M × E n => b p.1 p.2 :=
    cr.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨g,pos,ne⟩ := direction dim a ca b cb (by
    intro x hx
    obtain ⟨⟨v,s⟩,h⟩ := onto x 1
    rw [eq,hx,mul_zero,add_zero] at h
    exact ⟨v,h.symm ▸ zero_lt_one⟩)
  have cg : Continuous fun x => b x (g x) := cb.comp (continuous_id.prodMk g.continuous)
  have cq : Continuous fun x => q (g x) := by unfold q; fun_prop
  obtain ⟨c,hc⟩ := scalar (isClosed_le ca (continuous_const (y:=(0:ℝ))))
    _ _ cg ((ca.min continuous_const |>.mul ca).mul cq) (by
      intro x hx e
      change a x ≤ 0 at hx
      have hi : x ∈ M.model.interior M := by
        apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
        intro h
        have he : a x = 1 := bd x h _
        linarith
      change min (a x) 0 * a x * q (g x) = 0 at e
      rw [min_eq_left hx] at e
      apply pos
      have := (q_pos (ne x hi)).ne'
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_right this))
  let f := fun x => b x (g x) + c x * (min (a x) 0 * a x * q (g x))
  have cf : Continuous f := cg.add (c.continuous.mul (((ca.min continuous_const).mul ca).mul cq))
  obtain ⟨d,hd⟩ := scalar isClosed_univ a f ca cf (by
    intro x _ h
    exact lt_of_not_ge fun h' => (hc x h').ne' h)
  let u := fun x => (c x * min (a x) 0) • cov (g x)
  refine ⟨fun x => shear (u x) (d x • g x),?_,fun x => shear_inj _ _,?_,?_⟩
  · simp only [shear,LinearMap.coe_mk,AddHom.coe_mk,u,LinearMap.smul_apply,cov_apply,dot]
    fun_prop
  · intro x
    change 0 < r x (0 + (1:ℝ) • (d x • g x), 1 + u x (0 + (1:ℝ) • (d x • g x)))
    simp only [one_smul,zero_add,eq,map_smul,u,LinearMap.smul_apply,cov_self,smul_eq_mul]
    have h := hd x trivial
    unfold f at h
    linarith
  · intro x hx v
    have ha : a x = 1 := bd x hx _
    simp [shear,u,ha]

/-- Pull back the graph parametrization of the last row kernel through the shears. -/
lemma kernelFrame (dim : M.dim < n) (r : M → (E n × ℝ) →ₗ[ℝ] ℝ)
    (cr : Continuous fun p : M × E n × ℝ => r p.1 p.2)
    (onto : ∀ x, Function.Surjective (r x))
    (bd : ∀ x ∈ M.model.boundary M, ∀ p, r x p = p.2) :
    ∃ K : M → E n →ₗ[ℝ] (E n × ℝ),
      Continuous (fun p : M × E n => K p.1 p.2) ∧
      (∀ x, Function.Injective (K x)) ∧ (∀ x v, r x (K x v) = 0) ∧
      ∀ x ∈ M.model.boundary M, ∀ v, K x v = (v,0) := by
  obtain ⟨H,ch,inj,pos,fix⟩ := pivot dim r cr onto bd
  let A := fun x => (r x).comp (H x)
  let p := fun x => A x (0,1)
  let l := fun x => (-(p x)⁻¹) • ((A x).comp (LinearMap.inl ℝ (E n) ℝ))
  have cA : Continuous fun z : M × E n × ℝ => A z.1 z.2 :=
    cr.comp (continuous_fst.prodMk ch)
  have cp : Continuous p := cA.comp (continuous_id.prodMk continuous_const)
  have cl : Continuous fun z : M × E n => l z.1 z.2 :=
    (((cp.inv₀ fun x => (pos x).ne').neg).comp continuous_fst).smul
      (cA.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  refine ⟨fun x => (H x).comp (LinearMap.id.prod (l x)),
    ch.comp (continuous_fst.prodMk (continuous_snd.prodMk cl)),
    fun x _ _ e => congrArg Prod.fst (inj x e),?_,?_⟩
  · intro x v
    change A x (v,l x v) = 0
    rw [show (v,l x v) = (v,(0:ℝ)) + l x v • ((0:E n),(1:ℝ)) by simp,
      map_add,map_smul,smul_eq_mul]
    change A x (v,0) + (-(p x)⁻¹ * A x (v,0)) * p x = 0
    have h : p x ≠ 0 := (pos x).ne'
    field_simp
    ring
  · intro x hx v
    have e : A x (v,0) = 0 := by change r x (H x (v,0)) = 0; rw [fix x hx,bd x hx]
    change H x (v,-(p x)⁻¹ * A x (v,0)) = _
    rw [e,mul_zero,fix x hx]

variable {Y : Type} [TopologicalSpace Y]
/-- The target coordinates carry their bundle topology via out. Only the added
coordinates are required to vary continuously in a fixed vector space. -/
def Stage (out : M → E n → Y) (B : M → E n → E n) (s : ℕ) : Prop :=
  ∃ L : M → (E n × E s) ≃ₗ[ℝ] (E n × E s),
    Continuous (fun z : M × E n × E s =>
      (out z.1 (L z.1 z.2).1,(L z.1 z.2).2)) ∧
    ∀ x ∈ M.model.boundary M, ∀ v w, L x (v,w) = (B x v,w)

lemma reduce {out : M → E n → Y} {B : M → E n → E n} {s : ℕ}
    (dim : M.dim < n) (h : Stage (M:=M) out B (s+1)) :
    Stage (M:=M) out B s := by
  obtain ⟨L,cl,bd⟩ := h
  let e : E (n+s) ≃L[ℝ] (E n × E s) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,Module.finrank_prod])
  let f : (E s × ℝ) ≃L[ℝ] E (s+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,Module.finrank_prod])
  let P := ((e.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    (LinearEquiv.prodAssoc ℝ (E n) (E s) ℝ)).trans
    ((LinearEquiv.refl ℝ (E n)).prodCongr f.toLinearEquiv)
  let A := fun x => (P.trans (L x)).trans P.symm
  let r := fun x => (LinearMap.snd ℝ (E (n+s)) ℝ).comp (A x).toLinearMap
  have cr : Continuous fun z : M × E (n+s) × ℝ => r z.1 z.2 :=
    (f.symm.continuous.comp (cl.comp (continuous_fst.prodMk
      (P.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd))).snd).snd
  have onto (x) : Function.Surjective (r x) := by
    intro z
    obtain ⟨u,hu⟩ := (A x).surjective (0,z)
    exact ⟨u, congrArg Prod.snd hu⟩
  have edge (x) (hx : x ∈ M.model.boundary M) (v : E (n+s)) (z : ℝ) :
      L x (P (v,z)) = (B x (e v).1,f ((e v).2,z)) := bd x hx _ _
  have rb (x) (hx : x ∈ M.model.boundary M) (p : E (n+s) × ℝ) : r x p = p.2 := by
    change (f.symm (L x (P (p.1,p.2))).2).2 = _
    rw [edge x hx]
    exact congrArg Prod.snd (f.symm_apply_apply _)
  obtain ⟨K,ck,inj,ker,fix⟩ := kernelFrame (M:=M) (by omega : M.dim < n+s) r cr onto rb
  let J := fun x => (K x).comp e.symm.toLinearEquiv.toLinearMap
  let D := fun x => (L x).toLinearMap.comp (P.toLinearMap.comp (J x))
  let R := (LinearMap.fst ℝ (E n) (E (s+1))).prod
    ((LinearMap.fst ℝ (E s) ℝ).comp
      (f.symm.toLinearEquiv.toLinearMap.comp (LinearMap.snd ℝ (E n) (E (s+1)))))
  have hi (x) : Function.Injective (R.comp (D x)) := by
    intro u v h
    apply e.symm.injective
    apply inj x
    apply P.injective
    apply (L x).injective
    change D x u = D x v
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext h1 (f.symm.injective (Prod.ext h2 ?_))
    exact (ker x (e.symm u)).trans (ker x (e.symm v)).symm
  refine ⟨fun x => LinearEquiv.ofInjectiveOfFinrankEq _ (hi x) rfl,?_,?_⟩
  · have cj : Continuous fun p : M × E n × E s => J p.1 p.2 :=
      ck.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    have c := cl.comp (continuous_fst.prodMk (P.toLinearMap.continuous_of_finiteDimensional.comp cj))
    exact c.fst.prodMk (f.symm.continuous.comp c.snd).fst
  · intro x hx v w
    change R (L x (P (K x (e.symm (v,w))))) = _
    rw [fix x hx,edge x hx,e.apply_symm_apply]
    exact Prod.ext rfl (congrArg Prod.fst (f.symm_apply_apply _))

lemma destage {out : M → E n → Y} {B : M → E n → E n} {s : ℕ}
    (dim : M.dim < n) (h : Stage (M:=M) out B s) :
    ∃ L : M → E n ≃ₗ[ℝ] E n,
      Continuous (fun z : M × E n => out z.1 (L z.1 z.2)) ∧
      ∀ x ∈ M.model.boundary M, ∀ v, L x v = B x v := by
  have h0 : Stage (M:=M) out B 0 := by
    induction s with
    | zero => exact h
    | succ s ih => exact ih (reduce dim h)
  obtain ⟨L,cl,bd⟩ := h0
  let D := fun x => (LinearMap.fst ℝ (E n) (E 0)).comp
    ((L x).toLinearMap.comp (LinearMap.inl ℝ (E n) (E 0)))
  have hi (x) : Function.Injective (D x) := by
    intro u v e
    exact congrArg Prod.fst ((L x).injective (show L x (u,0) = L x (v,0) from
      Prod.ext e (Subsingleton.elim _ _)))
  refine ⟨fun x => LinearEquiv.ofInjectiveOfFinrankEq _ (hi x) rfl,
    cl.fst.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)),?_⟩
  exact fun x hx v => congrArg Prod.fst (bd x hx v 0)

variable {F : Family} {t : Trace F}
abbrev Vec (t : Trace F) := E t.T.dim × E F.P.dim
abbrev TB (M : Space) := TangentBundle M.model M
abbrev V (F : Family) := E (W F).dim

lemma rank (F : Family) : (W F).dim = F.P.dim + F.P.dim + 1 := by
  rw [F.dim]; exact F.l.dim

lemma large (F : Family) : 3 ≤ F.P.dim := F.eqdim ▸ F.sphere.pos

structure SourceFrame (t : Trace F) where
  e : t.T → Vec t ≃ₗ[ℝ] V F
  forward : Continuous fun p : TB t.T × E F.P.dim => e p.1.1 (p.1.2,p.2)
  backward : Continuous fun p : t.T × V F =>
    ((⟨p.1,((e p.1).symm p.2).1⟩ : TB t.T),((e p.1).symm p.2).2)

/-- Use one of the normal coordinates for the radial line. -/
lemma frame (a : Coordinates t) : Nonempty (SourceFrame t) := by
  let f : E F.P.dim ≃L[ℝ] (ℝ × E (F.P.dim-1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_prod,E]
      have := large F
      omega)
  let g : (E (F.P.dim+2) × E (F.P.dim-1)) ≃L[ℝ] V F :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_prod,E,V,rank]
      have := large F
      omega)
  let e := fun x => (((LinearEquiv.refl ℝ (E t.T.dim)).prodCongr f.toLinearEquiv).trans
    (LinearEquiv.prodAssoc ℝ _ _ _).symm).trans
      (((a.rad x).prodCongr (LinearEquiv.refl ℝ _)).trans g.toLinearEquiv)
  refine ⟨e,?_,?_⟩
  · have c : Continuous fun p : TB t.T × E F.P.dim => f p.2 :=
      f.continuous.comp continuous_snd
    exact g.continuous.comp (((radial_cont _ a.sm).comp
      (continuous_fst.prodMk c.fst)).prodMk c.snd)
  · have c : Continuous fun p : t.T × V F => g.symm p.2 :=
      g.symm.continuous.comp continuous_snd
    have h := a.rad_inv _ continuous_fst _ c.fst
    exact h.fst.prodMk (f.symm.continuous.comp (h.snd.prodMk c.snd))

def output (t : Trace F) (x : t.T) (v : V F) : TB (W F) :=
  ⟨baseMap t.lift x,v⟩

lemma unstabilize (a : SourceFrame t) (h : Stable t) :
    ∃ L : t.T → Vec t ≃ₗ[ℝ] V F,
      Continuous (fun z : TB t.T × E F.P.dim => output t z.1.1 (L z.1.1 (z.1.2,z.2))) ∧
      ∀ x v r, L (t.j.incl x) (v,r) = derivative t.lift (t.j.incl x) v + ambientN F x r := by
  let := t.compact
  obtain ⟨s,L,cl,bd⟩ := h
  let A := fun x => (((a.e x).symm.prodCongr (LinearEquiv.refl ℝ (E s))).trans
    (LinearEquiv.prodAssoc ℝ _ _ _)).trans (L x)
  let B := fun x v => (A x (v,0)).1
  have edge (p : F.P) (v : V F) (w : E s) :
      A (t.j.incl p) (v,w) =
        (derivative t.lift (t.j.incl p) ((a.e (t.j.incl p)).symm v).1 +
          ambientN F p ((a.e (t.j.incl p)).symm v).2,w) := bd p _ _ _
  have st : Stage (M:=t.T) (output t) B s := by
    refine ⟨A,?_,?_⟩
    · have c := a.backward.comp (show Continuous fun z : t.T × V F × E s => (z.1,z.2.1)
        from continuous_fst.prodMk continuous_snd.fst)
      exact cl.comp (c.fst.prodMk (c.snd.prodMk continuous_snd.snd))
    · intro x hx v w
      rw [← t.full] at hx
      obtain ⟨p,rfl⟩ := hx
      unfold B
      rw [edge p v 0]
      exact edge p v w
  have dim : t.T.dim < (W F).dim := by rw [t.j.dim,rank]; have := large F; omega
  obtain ⟨G,cg,hg⟩ := destage dim st
  refine ⟨fun x => (a.e x).trans (G x),?_,?_⟩
  · have cx : Continuous (fun z : TB t.T × E F.P.dim => z.1.1) :=
      (FiberBundle.continuous_proj (E t.T.dim) (TangentSpace t.T.model : t.T → Type)).comp
        continuous_fst
    exact cg.comp (cx.prodMk a.forward)
  · intro p v r
    have hx : t.j.incl p ∈ t.T.model.boundary t.T := by rw [← t.full]; exact mem_range_self _
    change G _ (a.e _ (v,r)) = _
    rw [hg _ hx]
    unfold B
    rw [edge,LinearEquiv.symm_apply_apply]

lemma comparison (a : SourceFrame t) (h : Stable t) : Comparison t := by
  obtain ⟨L,cl,bd⟩ := unstabilize a h
  let D := fun x => ((L x).toLinearMap.comp
    (LinearMap.inl ℝ (E t.T.dim) (E F.P.dim))).toContinuousLinearMap
  let N := fun x => ((L x).toLinearMap.comp
    (LinearMap.inr ℝ (E t.T.dim) (E F.P.dim))).toContinuousLinearMap
  refine ⟨D,N,?_,?_,?_,?_,?_⟩
  · intro x
    have e : (fun z : Vec t => D x z.1 + N x z.2) = ⇑(L x) := by
      funext ⟨v,r⟩
      change L x (v,0) + L x (0,r) = L x (v,r)
      rw [← map_add]; simp
    exact (congrArg Function.Bijective e).mpr (L x).bijective
  · exact cl.comp (continuous_id.prodMk continuous_const)
  · let z : t.T → TB t.T := Bundle.zeroSection (E t.T.dim) (TangentSpace t.T.model)
    have cz : Continuous z := Bundle.Trivialization.continuous_zeroSection ℝ
    exact cl.comp ((cz.comp continuous_fst).prodMk continuous_snd)
  · intro x hx
    rw [← t.full] at hx
    obtain ⟨p,rfl⟩ := hx
    apply ContinuousLinearMap.ext
    intro v
    change L _ (v,0) = _
    rw [bd]
    simp [ambientN]
  · intro p r
    change L _ (0,r) = _
    rw [bd,map_zero,zero_add]

theorem cancel : OddNullCancelSpec.conclusion := by
  intro F m t ht hj h _
  cases m with
  | mk T l full compact o ind u centers r R pos small unit apart emb sm reg im hole iso onto common rim =>
    dsimp only at ht hj
    subst T
    obtain rfl := eq_of_heq hj
    let m : OddNullRoundSpec.Round F := ⟨t.T,t.j,full,compact,o,ind,u,centers,r,R,pos,small,
      unit,apart,emb,sm,reg,im,hole,iso,onto,common,rim⟩
    obtain ⟨a⟩ := frame (t:=t) ⟨u,sm,unit_u m,reg⟩
    exact comparison a h

end IndexGeometry.TOP08.OddNullCancel
