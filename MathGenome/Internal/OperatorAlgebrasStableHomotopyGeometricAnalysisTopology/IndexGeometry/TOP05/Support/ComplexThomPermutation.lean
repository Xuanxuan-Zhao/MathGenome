import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexThomPermutation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing

noncomputable section
open JointGeometry.Spectra.Specs Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ComplexThomPermutation
open ThomLevels JointTopology.Bundles JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass JointTopology.Bundles.Grass.Charts
variable {A : Utower} {a N M : ℕ}

theorem connected (n : ℕ) : PathConnectedSpace (Frame ℂ n n) := by
  obtain ⟨e,_⟩ := Stages.prove_comparison ℂ n n
  have hl : 0 < Module.finrank ℝ ℂ * (n+1-n) - 1 := by simp
  let := (Stages.conn ℂ n n le_rfl).2.1 hl
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

def present (A : Utower) (a N : ℕ) (v : OnePoint (Raw ℂ a N)) : A.level a :=
  (A.U a).inc N (OnePoint.map evaluate v)

theorem present_inf (A : Utower) (a N : ℕ) :
    present A a N ∞ = A.pt a := A.basedInc a N

theorem surj_eval (a N : ℕ) : Function.Surjective (@evaluate ℂ _ a ↑N) :=
  evaluationSurj (Models.standard ℂ a N) Charts.span_surjective

theorem eval_quotient (a N : ℕ) : IsQuotientMap (OnePoint.map (@evaluate ℂ _ a ↑N)) := by
  let : T2Space (OnePoint (Utotal a N)) := complexTotalHaus a N
  let : T2Space (Utotal a N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal a N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : CompactSpace (Frame ℂ a N) := frameCompact
  let : T2Space (Frame ℂ a N) := frameHausdorff
  have hp := properEvaluation (Models.standard ℂ a N) (complexTotalHaus a N)
  have hc : Continuous (OnePoint.map (@evaluate ℂ _ a ↑N)) :=
    OnePoint.continuous_map hp.continuous (by
      rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
      exact (isProperMap_iff_tendsto_cocompact.mp hp).2)
  apply hc.isClosedMap.isQuotientMap hc
  intro z
  cases z using OnePoint.rec with
  | infty => exact ⟨∞,rfl⟩
  | coe z =>
    obtain ⟨u,rfl⟩ := surj_eval a N z
    exact ⟨OnePoint.some u,rfl⟩

theorem present_cont (A : Utower) (a N : ℕ) : Continuous (present A a N) :=
  ((A.U a).emb N).continuous.comp (eval_quotient a N).continuous

theorem present_quotient (A : Utower) (a : ℕ) :
    IsQuotientMap (fun z : Σ n, OnePoint (Raw ℂ a n) => present A a z.1 z.2) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨?_,?_⟩
  · intro x
    obtain ⟨n,y,rfl⟩ := (A.U a).cover x
    obtain ⟨z,rfl⟩ := (eval_quotient a n).surjective y
    exact ⟨⟨n,z⟩,rfl⟩
  · intro S
    refine ⟨fun h => h.preimage (continuous_sigma_iff.mpr (present_cont A a)),fun h => ?_⟩
    apply ((A.U a).finalTopology S).mpr
    intro n
    exact (eval_quotient a n).isClosed_preimage.mp
      (h.preimage (continuous_sigmaMk (i := n)))

theorem row_ip (f : Frame ℂ a N) (v w : Std ℂ a) :
    ∑ d : Fin (N+1), pairing (ThomRing.row f d.val v) (ThomRing.row f d.val w) = pairing v w := by
  by_cases h : a = 0
  · subst a
    simp [JointTopology.Bundles.Frames.pairing]
  have le : N ≤ (N+1)*a :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  let g := JointTopology.Bundles.Grass.extend (WithTop.coe_le_coe.mpr le) f
  refine Eq.trans ?_ (finitePair g v w)
  unfold JointTopology.Bundles.Frames.pairing
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (finProdFinEquiv (m := N+1) (n := a)) (fun i => star (g.eval v i.val) * g.eval w i.val)

def rowMap (f : Frame ℂ a N) (d : ℕ) : Std ℂ a →ₗ[ℂ] Std ℂ a where
  toFun := ThomRing.row f d
  map_add' x y := by unfold ThomRing.row; rw [map_add]; rfl
  map_smul' r x := by unfold ThomRing.row; rw [map_smul]; rfl

def stack (g : ℕ → Std ℂ a →ₗ[ℂ] Std ℂ a) : Std ℂ a →ₗ[ℂ] (ℕ → ℂ) where
  toFun x k := if h : k%a < a then g (k/a) x ⟨k%a,h⟩ else 0
  map_add' x y := by funext k; simp only [Pi.add_apply]; split <;> simp
  map_smul' z x := by funext k; simp only [Pi.smul_apply]; split <;> simp

theorem stack_row (g : ℕ → Std ℂ a →ₗ[ℂ] Std ℂ a) (d) (x : Std ℂ a) (i : Fin a) :
    stack g x (i.val+a*d) = g d x i := by
  have h := Nat.mod_lt (i.val+a*d) (show 0 < a from Nat.zero_lt_of_lt i.isLt)
  obtain ⟨e,he⟩ := ThomRing.index_unique (i := ⟨_,h⟩) (j := i)
    (d := (i.val+a*d)/a) (e := d) (Nat.mod_add_div _ _)
  change (if h : _ then g ((i.val+a*d)/a) x ⟨_,h⟩ else 0) = _
  rw [dite_eq_left h,e,he]

/- In the moving frame the vector coordinate stays fixed. Reparametrizing
by the inverse unitary gives the conjugated frame and forward vector,
as checked at the permutation endpoint in op_perm. -/
def extendedRow (p : Frame ℂ a a) (f : Frame ℂ a N) (d : ℕ) :=
  (rowMap p 0).comp (rowMap f d)

theorem extended_ip (p : Frame ℂ a a) (f : Frame ℂ a N) (x y : Std ℂ a) :
    ∑ d : Fin (N+1), pairing (extendedRow p f d.val x) (extendedRow p f d.val y) =
      pairing x y := by
  refine Eq.trans ?_ (row_ip f x y)
  apply Finset.sum_congr rfl
  intro d _
  exact finitePair p (ThomRing.row f d.val x) (ThomRing.row f d.val y)

theorem extended_out (p : Frame ℂ a a) (f : Frame ℂ a N)
    (d : ℕ) (hd : N+1 ≤ d) (x : Std ℂ a) :
    extendedRow p f d x = 0 := by
  have h : ThomRing.row f d x = 0 := by
    funext i
    apply ThomRing.outside
    have : d ≤ a*d := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
    omega
  change rowMap p 0 (ThomRing.row f d x) = 0
  rw [h,map_zero]

theorem stack_ip (p : Frame ℂ a a) (f : Frame ℂ a N) (x y : Std ℂ a) :
    JointTopology.Bundles.Frames.pairing (n := (N+1)*a) (fun k => stack (extendedRow p f) x k.val)
      (fun k => stack (extendedRow p f) y k.val) = pairing x y := by
  refine Eq.trans ?_ (extended_ip p f x y)
  unfold JointTopology.Bundles.Frames.pairing
  rw [← Equiv.sum_comp (finProdFinEquiv (m := N+1) (n := a)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  change star (stack _ x (i.val+a*d.val)) * stack _ y (i.val+a*d.val) = _
  rw [stack_row,stack_row]

def frame (p : Frame ℂ a a) (f : Frame ℂ a N) : Frame ℂ a ((N+1)*a) where
  eval := stack (extendedRow p f)
  inj := by
    intro x y h
    apply eu.injective
    apply ext_inner_right ℂ
    intro z
    obtain ⟨v,rfl⟩ := eu.surjective z
    rw [eu_pair,eu_pair,← stack_ip p f x v,← stack_ip p f y v,h]
  orth := by
    refine ⟨(N+1)*a,le_rfl,?_,stack_ip p f⟩
    intro x k hk
    simp only [stack,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · have h : N+1 ≤ k/a := (Nat.le_div_iff_mul_le (by omega)).mpr hk
      rw [extended_out p f _ h]
      rfl
    · rfl

theorem frame_row (p : Frame ℂ a a) (f : Frame ℂ a N) (d) (x : Std ℂ a) :
    ThomRing.row (frame p f) d x = extendedRow p f d x :=
  funext fun _i => stack_row _ _ _ _

theorem frame_congr (p : Frame ℂ a a) {f : Frame ℂ a N} {g : Frame ℂ a M}
    {v w : Std ℂ a} (h : f.eval v = g.eval w) :
    (frame p f).eval v = (frame p g).eval w := by
  funext k
  change stack _ _ _ = stack _ _ _
  simp only [stack,extendedRow,LinearMap.comp_apply,rowMap,LinearMap.coe_mk,
    AddHom.coe_mk,ThomRing.row]
  unfold ThomRing.row
  rw [h]

theorem frame_mono (p : Frame ℂ a a) {f : Frame ℂ a N} {g : Frame ℂ a M}
    (h : LinearMap.range f.eval ≤ LinearMap.range g.eval) :
    LinearMap.range (frame p f).eval ≤ LinearMap.range (frame p g).eval := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h (show f.eval x ∈ LinearMap.range f.eval from ⟨_,rfl⟩)
  exact ⟨y,frame_congr p (f := g) (g := f) hy⟩

theorem respects (A : Utower) (p : Frame ℂ a a) {f : Frame ℂ a N} {g : Frame ℂ a M}
    {v w : Std ℂ a} (h : A.rep f v = A.rep g w) :
    A.rep (frame p f) v = A.rep (frame p g) w := by
  have hh := ThomRing.common A h
  have he : LinearMap.range f.eval = LinearMap.range g.eval :=
    congrArg (fun t => t.base.space) hh
  have hv : f.eval v = g.eval w := congrArg (fun t => t.vector.val) hh
  let i := (N+1)*a
  let j := (M+1)*a
  rw [← ThomRing.extend_rep A (Nat.le_add_right i j),← ThomRing.extend_rep A (Nat.le_add_left j i)]
  exact ThomRing.equalComplex
    (le_antisymm (frame_mono p (f := f) (g := g) he.le)
      (frame_mono p (f := g) (g := f) he.ge))
    (frame_congr p (f := f) (g := g) hv)

theorem frame_cont :
    Continuous (fun z : Frame ℂ a a × Frame ℂ a N => frame z.1 z.2) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun k => ?_
  let v : Std ℂ a := Pi.single i 1
  change Continuous (fun z : Frame ℂ a a × Frame ℂ a N => stack (extendedRow z.1 z.2) v k)
  simp only [stack,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · have hr : Continuous (fun z : Frame ℂ a a × Frame ℂ a N =>
        ThomRing.row z.2 (k/a) v) :=
      continuous_pi fun j => (continuous_apply (j.val+a*(k/a))).comp
        (Models.vector_cont.comp (continuous_snd.prodMk (continuous_const (y := v))))
    exact (continuous_apply (k%a+a*0)).comp (Models.vector_cont.comp (continuous_fst.prodMk hr))
  · exact continuous_const

def raw (z : Frame ℂ a a × Raw ℂ a N) : Raw ℂ a ((N+1)*a) :=
  (frame z.1 z.2.1,z.2.2)

def lifted (A : Utower) (N : ℕ) (p : Frame ℂ a a) (x : OnePoint (Raw ℂ a N)) :=
  present A a ((N+1)*a) (OnePoint.map (fun d => raw (p,d)) x)

theorem lifted_cont (A : Utower) (N : ℕ) :
    Continuous (fun z : Frame ℂ a a × OnePoint (Raw ℂ a N) => lifted A N z.1 z.2) := by
  let : CompactSpace (Frame ℂ a a) := frameCompact
  let : T2Space (Frame ℂ a a) := frameHausdorff
  let : CompactSpace (Frame ℂ a N) := frameCompact
  let : T2Space (Frame ℂ a N) := frameHausdorff
  let : CompactSpace (Frame ℂ a ((N+1)*a)) := frameCompact
  let : T2Space (Frame ℂ a ((N+1)*a)) := frameHausdorff
  have hp : IsProperMap (@raw a N) := by
    refine isProperMap_of_comp_of_t2 ?_ continuous_snd ?_
    · exact (frame_cont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
    · change IsProperMap (fun z : Frame ℂ a a × Raw ℂ a N => z.2.2)
      have h : IsProperMap (Prod.snd : Raw ℂ a N → Std ℂ a) := isProperMap_snd_of_compactSpace
      exact h.comp (show IsProperMap (Prod.snd : Frame ℂ a a × Raw ℂ a N → Raw ℂ a N) from isProperMap_snd_of_compactSpace)
  exact (present_cont A a _).comp (properFamily _ hp)

theorem lifted_eq (A : Utower) (p : Frame ℂ a a)
    (x : OnePoint (Raw ℂ a N)) (y : OnePoint (Raw ℂ a M))
    (h : present A a N x = present A a M y) : lifted A N p x = lifted A M p y := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · exact (A.basedInc a _).trans (A.basedInc a _).symm
  · rename_i y
    exact (ThomRing.rep_ne A y.1 y.2 (h.symm.trans (present_inf A a N))).elim
  · rename_i x
    exact (ThomRing.rep_ne A x.1 x.2 (h.trans (present_inf A a M))).elim
  · rename_i x y
    exact respects A p (f := x.1) (g := y.1) (v := x.2) (w := y.2) h

def op (A : Utower) (p : Frame ℂ a a) (x : A.level a) : A.level a :=
  let u := Function.surjInv (present_quotient A a).surjective x
  lifted A u.1 p u.2

theorem op_present (A : Utower) (p : Frame ℂ a a) (N) (x : OnePoint (Raw ℂ a N)) :
    op A p (present A a N x) = lifted A N p x :=
  lifted_eq A p _ _ (Function.surjInv_eq (present_quotient A a).surjective _)

theorem op_cont (A : Utower) : Continuous (fun z : Frame ℂ a a × A.level a => op A z.1 z.2) := by
  let : CompactSpace (Frame ℂ a a) := frameCompact
  let : T2Space (Frame ℂ a a) := frameHausdorff
  apply (present_quotient A a).continuous_lift_prod_right
  let e : ((Σ n, OnePoint (Raw ℂ a n)) × Frame ℂ a a) ≃ₜ
      (Σ n, OnePoint (Raw ℂ a n) × Frame ℂ a a) :=
    Homeomorph.sigmaProdDistrib
  have h : Continuous (fun z : Σ n, OnePoint (Raw ℂ a n) × Frame ℂ a a =>
      lifted A z.1 z.2.2 z.2.1) :=
    continuous_sigma_iff.mpr fun n => (lifted_cont A n).comp continuous_swap
  refine (h.comp (e.continuous.comp continuous_swap)).congr ?_
  rintro ⟨p,⟨n,x⟩⟩
  exact (op_present A p n x).symm

theorem op_base (A : Utower) (p : Frame ℂ a a) : op A p (A.pt a) = A.pt a := by
  rw [← present_inf A a 0,op_present,present_inf]
  exact A.basedInc a _

def permFrame (e : Equiv.Perm (Fin a)) : Frame ℂ a a :=
  frameOfLinear (ThomRing.relabel e).toLinearMap (ThomRing.pair_relabel e)

theorem op_perm (A : Utower) (e : Equiv.Perm (Fin a)) (D : ThomRing.Action A e)
    (x : A.level a) : op A (permFrame e) x = D.act x := by
  rcases ThomRing.level_cases A surj_eval x with h|⟨N,f,v,rfl⟩
  · rw [h,op_base,D.base]
  let b := frame (permFrame e) f
  let g : isometryGroup ℂ a := ⟨ThomRing.relabel e.symm,ThomRing.pair_relabel e.symm⟩
  have hr : ThomRing.Rename e f (Grass.right b g) := by
    intro w d i
    change stack (extendedRow (permFrame e) f) (w ∘ e) ((e i).val+a*d) = _
    rw [stack_row]
    change Models.zeroPad (ThomRing.relabel e (ThomRing.row f d (w ∘ e))) ((e i).val+a*0) = _
    rw [Nat.mul_zero,Nat.add_zero,Models.zeroPad_fin]
    change ThomRing.row f d (w ∘ e) (e.symm (e i)) = _
    rw [e.symm_apply_apply]
    rfl
  rw [D.rep hr]
  refine (op_present A (permFrame e) N (OnePoint.some (f,v))).trans ?_
  change A.rep b v = A.rep (Grass.right b g) (v ∘ e.symm)
  apply ThomRing.equalComplex
  · exact congrArg (fun t => t.space) (span_right b g).symm
  · change b.eval v = b.eval ((v ∘ e.symm) ∘ e)
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

theorem result (A : Utower) (n : ℕ) (e : Equiv.Perm (Fin n)) (D : ThomRing.Action A e) :
    D.act.hom.HomotopicRel (BasedMap.id (A.level n)).hom {(A.level n).point} := by
  let E : ThomRing.Action A (Equiv.refl (Fin n)) := {
    act := BasedMap.id (A.level n)
    rep := by
      intro N M f b h v
      exact ThomRing.rename_well_defined A (ThomRing.standardRespects ℂ)
        (a := f) (b := f) (a' := f) (b' := b) (v := v) (w := v)
        (fun _ _ _ => rfl) h rfl }
  let := connected n
  obtain ⟨γ⟩ := PathConnectedSpace.joined (permFrame e) (permFrame (Equiv.refl (Fin n)))
  let : CompactSpace (Frame ℂ n n) := frameCompact
  let : T2Space (Frame ℂ n n) := frameHausdorff
  refine ⟨{ toFun := fun z => op A (γ z.1) z.2
            continuous_toFun := (op_cont A).comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    change op A (γ 0) x = D.act x
    rw [γ.source,op_perm A e D]
  · intro x
    change op A (γ 1) x = E.act x
    rw [γ.target,op_perm A _ E]
  · rintro t x (rfl : x = (A.level n).point)
    exact (op_base A (γ t)).trans D.act.point_eq.symm

theorem unpacked : ComplexThomPermutationSpec.result := by
  intro A n e act rep
  exact result A n e ⟨act,rep⟩

end IndexGeometry.TOP05.ComplexThomPermutation
