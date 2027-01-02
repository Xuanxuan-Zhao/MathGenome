import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottRotationTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationBlock
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantIndex

noncomputable section
namespace IndexGeometry.GEO12.Support.BottRotationTrace
open D01_03 LiftBundleGeometry Vertical Equivariant Equivariant.Relative RotationBlock BottKoszul
open scoped _root_.Manifold ContDiff InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000

private lemma subsets (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0,1} := by revert s; decide

private lemma ne : ({0} : Finset (Fin 2)) ≠ {0,1} := by decide

private def turn (g : Circle) (w : Fiber 2) : Fiber 2 :=
  even (w ∅, w {0,1}) + odd (rotate g (w {0},w {1}))

private lemma unit (g : Circle) :
    ((g : ℂ).re : ℂ)^2 + ((g : ℂ).im : ℂ)^2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (g : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  exact_mod_cast (show (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 by simpa [sq] using h)

private lemma norm_turn (g : Circle) (w : Fiber 2) : ‖turn g w‖ = ‖w‖ := by
  have u : (Finset.univ : Finset (Finset (Fin 2))) = {∅,{0},{1},{0,1}} := by decide
  have expand (f : Finset (Fin 2) → ℂ) :
      ∑ i, f i = f ∅ + (f {0} + (f {1} + f {0,1})) := by
    rw [u, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have h : ⟪turn g w, turn g w⟫_ℂ = ⟪w,w⟫_ℂ := by
    simp only [PiLp.inner_apply,expand,RCLike.inner_apply]
    simp [turn,even,odd,rotate,ne,Ne.symm ne]
    linear_combination (w {0} * conj (w {0}) + w {1} * conj (w {1})) * unit g
  rw [@norm_eq_sqrt_re_inner ℂ, h, ← @norm_eq_sqrt_re_inner ℂ]

private lemma turn_one (w : Fiber 2) : turn 1 w = w := by
  ext s
  rcases subsets s with rfl|rfl|rfl|rfl <;>
    simp [turn,even,odd,rotate,ne,Ne.symm ne]

private lemma turn_mul (g h : Circle) (w : Fiber 2) :
    turn (g*h) w = turn g (turn h w) := by
  ext s
  rcases subsets s with rfl|rfl|rfl|rfl <;>
    simp [turn,even,odd,rotate,ne,Ne.symm ne,Complex.mul_re,Complex.mul_im] <;> ring

private def exterior : Action Circle (Fiber 2) where
  toFun g := {
    toFun := turn g
    invFun := turn g⁻¹
    left_inv := fun w => by rw [← turn_mul,inv_mul_cancel,turn_one]
    right_inv := fun w => by rw [← turn_mul,mul_inv_cancel,turn_one]
    map_add' := by
      intro x y
      ext s
      rcases subsets s with rfl|rfl|rfl|rfl <;>
        simp [turn,even,odd,rotate,ne,Ne.symm ne] <;> ring
    map_smul' := by
      intro c x
      ext s
      rcases subsets s with rfl|rfl|rfl|rfl <;>
        simp [turn,even,odd,rotate,ne,Ne.symm ne] <;> ring
    norm_map' := norm_turn g }
  map_one' := LinearIsometryEquiv.ext turn_one
  map_mul' g h := LinearIsometryEquiv.ext (turn_mul g h)

private lemma covariance (g : Circle) (x y : ℂ) (w : Fiber 2) :
    turn g (bott Complex.orthonormalBasisOneI x y w) =
    bott Complex.orthonormalBasisOneI ((g : ℂ)*x) ((g : ℂ)*y) (turn g w) := by
  ext s
  have sw : ({1,0} : Finset (Fin 2)) = {0,1} := by decide
  have er : ({0,1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have fi : ({0} : Finset (Fin 2)).filter (· = 0) = {0} := by decide
  rcases subsets s with rfl|rfl|rfl|rfl <;>
    simp [turn,even,odd,rotate,ne,Ne.symm ne,bott,c,cHat,
      Fin.sum_univ_two,Complex.orthonormalBasisOneI_repr_apply,eps_val,iota_val,
      Vertical.sign,sw,er,fi,Complex.mul_re,Complex.mul_im] <;> try ring1
  all_goals
    apply (show ∀ a b : ℂ, a * (((g : ℂ).re : ℂ)^2 + ((g : ℂ).im : ℂ)^2) = b → a = b by simp [unit g])
    ring

private lemma liftFrame {U : Manifold} {D : Psi.Summand U}
    {E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair} (h : RotationBlock.Frame D E)
    (L : Pair →ₗ[ℂ] Fiber 2) (a : ℂ) (inj : Function.Injective L)
    (ran : ∀ w, grading 2 w = a • w ↔ ∃ v, L v = w) :
    frame D (fun x => L.comp (E x).toLinearMap) a := by
  refine ⟨fun x => ⟨inj.comp (E x).injective,?_⟩,
    fun u v => L.continuous_of_finiteDimensional.comp_continuousOn (h.1 u v),?_⟩
  · ext w
    change (∃ v, L (E x v) = w) ↔ grading 2 w = a • w
    rw [ran]
    exact ⟨fun ⟨v,hv⟩ => ⟨_,hv⟩, fun ⟨v,hv⟩ => ⟨(E x).symm v,by simpa using hv⟩⟩
  · intro w hw
    obtain ⟨v,rfl⟩ := (ran w).mp hw
    exact ⟨fun x => (E x).symm v,fun x => by simp,fun u => h.2 u v⟩

private def evenMap : Pair →ₗ[ℂ] Fiber 2 where
  toFun := even
  map_add' := by
    intro x y
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [even,ne]
  map_smul' := by
    intro c x
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [even,ne]

private lemma evenInj : Function.Injective evenMap := by
  intro v w h
  change even v = even w at h
  apply Prod.ext
  · simpa [even,PiLp.single_apply,ne,Ne.symm ne] using congrArg (fun t : Fiber 2 => t ∅) h
  · simpa [even,PiLp.single_apply,ne,Ne.symm ne] using congrArg (fun t : Fiber 2 => t {0,1}) h

private lemma evenRange (w : Fiber 2) :
    grading 2 w = (1 : ℂ) • w ↔ ∃ v, evenMap v = w := by
  constructor
  · intro h
    have hc : w {0} = 0 := by
      have t := congrArg (fun v : Fiber 2 => v {0}) h
      simp [grade_val] at t
      linear_combination -t / 2
    have hd : w {1} = 0 := by
      have t := congrArg (fun v : Fiber 2 => v {1}) h
      simp [grade_val] at t
      linear_combination -t / 2
    refine ⟨(w ∅, w {0,1}),?_⟩
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [evenMap,even,ne,hc,hd]
  · rintro ⟨v,rfl⟩
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [grade_val,evenMap,even,ne]

private def oddMap : Pair →ₗ[ℂ] Fiber 2 where
  toFun := odd
  map_add' := by
    intro x y
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [odd,Ne.symm ne]
  map_smul' := by
    intro c x
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [odd,Ne.symm ne]

private lemma oddInj : Function.Injective oddMap := by
  intro v w h
  change odd v = odd w at h
  apply Prod.ext
  · simpa [odd,PiLp.single_apply,ne,Ne.symm ne] using congrArg (fun t : Fiber 2 => t {0}) h
  · simpa [odd,PiLp.single_apply,ne,Ne.symm ne] using congrArg (fun t : Fiber 2 => t {1}) h

private lemma oddRange (w : Fiber 2) :
    grading 2 w = ((-1) : ℂ) • w ↔ ∃ v, oddMap v = w := by
  constructor
  · intro h
    have hc : w ∅ = 0 := by
      have t := congrArg (fun v : Fiber 2 => v ∅) h
      simp [grade_val] at t
      linear_combination t / 2
    have hd : w {0,1} = 0 := by
      have t := congrArg (fun v : Fiber 2 => v {0,1}) h
      simp [grade_val] at t
      linear_combination t / 2
    refine ⟨(w {0}, w {1}),?_⟩
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [oddMap,odd,Ne.symm ne,hc,hd]
  · rintro ⟨v,rfl⟩
    ext s
    rcases subsets s with rfl|rfl|rfl|rfl <;>
      simp [grade_val,oddMap,odd,Ne.symm ne]

private lemma singleZero (s : Finset (Fin 2)) :
    (EuclideanSpace.single s 0 : Fiber 2) = 0 := by
  ext t
  simp [PiLp.single_apply]

private lemma turn_even (g : Circle) (v : Pair) : turn g (even v) = even v := by
  simp [singleZero,turn,even,odd,rotate,ne]

private lemma turn_odd (g : Circle) (v : Pair) : turn g (odd v) = odd (rotate g v) := by
  simp [singleZero,turn,even,odd,rotate,Ne.symm ne]

private lemma transport {U : Manifold} {D : Psi.Summand U}
    (E : ∀ x, D.fiber x ≃ₗ[ℂ] Pair) {x y : U} (h : x = y) (v : D.fiber x) :
    E y (moveFiber D h v) = E x v := by subst y; rfl

theorem rotation_trace : Spec.rotation_trace := by
  intro K _ φ hφ j hj
  obtain ⟨U,mu,sm,D,T,a,b,p,⟨f,E,F,hf,fe,ff,ea,eb,core,sym⟩,hk⟩ := normalization
  let : ContMDiffMul K.G.model ∞ K.G := { contMDiff_mul := K.mul }
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  let : MulAction K.G U := MulAction.compHom U φ
  let : ContMDiffSMul K.G.model U.model ∞ K.G U := MulAction.contMDiffSMul_compHom hφ
  have base : ∀ (g : K.G) (x : U), g • x = φ g • x := fun _ _ => rfl
  refine ⟨2,Complex.orthonormalBasisOneI,U,inferInstance,inferInstance,D,T,_,_,
    ChangeGroup.seam φ hφ base p,
    ⟨f,fun x => evenMap.comp (E x).toLinearMap,fun x => oddMap.comp (F x).toLinearMap,
      exterior.comp φ,?_,liftFrame fe evenMap 1 evenInj evenRange,
      liftFrame ff oddMap (-1) oddInj oddRange,?_,?_,?_,?_,core,sym⟩,
    RotationBlock.trivial ∘ φ,ChangeGroup.value φ hφ base (show Value p RotationBlock.trivial from hk),fun _ => rfl⟩
  · intro g x
    rw [hj]
    exact hf (φ g) x
  · intro g
    change turn (φ g) (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1
    simpa [even,singleZero] using turn_even (φ g) (1,0)
  · intro g x y w
    rw [hj,hj]
    exact covariance (φ g) x y w
  · intro g x v
    change even (E x (a.act (φ g) x (moveFiber D _ v))) = turn (φ g) (even (E _ v))
    rw [ea,transport,turn_even]
  · intro g x v
    change odd (F x (b.act (φ g) x (moveFiber T _ v))) = turn (φ g) (odd (F _ v))
    rw [eb,transport,turn_odd]

end IndexGeometry.GEO12.Support.BottRotationTrace
