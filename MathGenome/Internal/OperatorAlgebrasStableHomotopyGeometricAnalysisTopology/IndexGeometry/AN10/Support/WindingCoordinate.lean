import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CircleGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.WindingCoordinate
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Toeplitz.MatrixLoopHomotopy

noncomputable section
namespace IndexGeometry.AN10.WindingCoordinate
open StableData.Spec InvertiblePicture.Spec CircleGroups.Spec D01.Groups.Spec
open ExpandedFA.Toeplitz.MatrixLoops
open IndexGeometry.AN10.WindingCoordinate.Spec
set_option maxHeartbeats 1600000
variable {m n : ℕ}

theorem argument : WindingCoordinate.Spec.argument := by
  intro f
  refine ⟨?_, winding_eq_lift f⟩
  let F : C(ℝ, Circle) := (phase.comp f).comp Circle.exp
  obtain ⟨r, hr, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F (0 : ℝ) (Complex.arg (F 0)) (Circle.exp_arg (F 0))
  exact ⟨⟨fun t => r (2 * Real.pi * (t : ℝ)), r.continuous.comp (by fun_prop)⟩,
    fun t => congrFun hr.2 (2 * Real.pi * (t : ℝ))⟩

lemma windMul (f g : Loop) : winding (f * g) = winding f + winding g := by
  obtain ⟨a, ha⟩ := (argument f).1
  obtain ⟨b, hb⟩ := (argument g).1
  have h := winding_eq_lift (f*g) (a+b) (by
    intro t
    rw [ContinuousMap.add_apply, Circle.exp_add, ha, hb]
    apply Subtype.ext
    have hp (u : ℂˣ) : (phase u : ℂ) = (u : ℂ) / ↑‖(u : ℂ)‖ := rfl
    simp only [hp, Circle.coe_mul, ContinuousMap.mul_apply,
      Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm])
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add, h, winding_eq_lift f a ha, winding_eq_lift g b hb]
  simp only [ContinuousMap.add_apply]
  ring

def ev (w : Circle) : B →+* ℂ where
  toFun u := u w
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def E (n : ℕ) (w : Circle) : Mat B n →+* Matrix (Fin n) (Fin n) ℂ :=
  (ev w).mapMatrix.comp CStarMatrix.ofMatrixRingEquiv.symm.toRingHom

lemma eval_ext {x y : Mat B n} (h : ∀ w, eval x w = eval y w) : x = y :=
  CStarMatrix.ext fun i j => ContinuousMap.ext fun w => congrArg (fun M => M i j) (h w)

theorem symbols : WindingCoordinate.Spec.symbols := by
  intro n F
  let pack (G : C(Circle, Matrix.GeneralLinearGroup (Fin n) ℂ)) : Mat B n :=
    CStarMatrix.ofMatrix fun i j => ⟨fun w => (G w).val i j,
      (Units.continuous_val.comp G.continuous).matrix_elem i j⟩
  refine ⟨pack F, ⟨⟨pack F, pack F⁻¹, ?_, ?_⟩, rfl⟩, fun w => rfl⟩
  · apply eval_ext
    intro w
    change E n w (pack F * pack F⁻¹) = E n w 1
    rw [map_mul, map_one]
    exact (F w).val_inv
  · apply eval_ext
    intro w
    change E n w (pack F⁻¹ * pack F) = E n w 1
    rw [map_mul, map_one]
    exact (F w).inv_val

lemma blockDet (x : Mat B m) (y : Mat B n) (w : Circle) :
    (eval (blockSum x y) w).det = (eval x w).det * (eval y w).det := by
  let e := (finSumFinEquiv (m := m) (n := n)).symm
  have h : eval (blockSum x y) w =
      (Matrix.fromBlocks (eval x w) 0 0 (eval y w)).submatrix e e := by
    ext i j
    change ev w ((Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x) 0 0
      (CStarMatrix.ofMatrix.symm y)) (e i) (e j)) =
      (Matrix.fromBlocks (eval x w) 0 0 (eval y w)) (e i) (e j)
    cases e i <;> cases e j <;> rfl
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

theorem additive : WindingCoordinate.Spec.additive := by
  intro m n x y f g h a b c
  have eq : h = f*g := by
    apply ContinuousMap.ext
    intro w
    apply Units.ext
    rw [c, blockDet, ContinuousMap.mul_apply, Units.val_mul, a, b]
  rw [eq, windMul]

lemma padDet {x : Mat B m} {f : Loop} (a : Det x f) (h : m ≤ n) :
    Det (identityPad B h x) f := by
  intro w
  let e := finCongr (Nat.add_sub_of_le h).symm
  change (f w : ℂ) = ((eval (blockSum x (1 : Mat B (n-m))) w).submatrix e e).det
  have one : eval (1 : Mat B (n-m)) w = 1 := map_one (E _ w)
  rw [Matrix.det_submatrix_equiv_self, blockDet, one, Matrix.det_one, mul_one, a]

lemma family {X : Type} [TopologicalSpace X] (x : X → Mat B n) (w : X → Circle)
    (cx : Continuous x) (cw : Continuous w) (u : ∀ t, IsUnit (x t)) :
    ∃ F : C(X, ℂˣ), ∀ t, (F t : ℂ) = (eval (x t) (w t)).det := by
  let d := fun t => (eval (x t) (w t)).det
  have cd : Continuous d := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact ((CStarMatrix.ofMatrixL.symm.continuous.comp cx).matrix_elem i j).eval cw
  have nd (t) : d t ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ((u t).map (E n (w t)))).ne_zero
  refine ⟨⟨fun t => Units.mk0 (d t) (nd t), Units.continuous_iff.mpr ⟨cd, ?_⟩⟩, fun _ => rfl⟩
  exact cd.inv₀ nd

lemma existsDet (x : Mat B n) (u : IsUnit x) : ∃ f, Det x f :=
  family (fun _ => x) id continuous_const continuous_id (fun _ => u)

theorem stable : WindingCoordinate.Spec.stable := by
  intro m n x y f g a b h
  obtain ⟨N, i, j, p, cp, p0, p1, u⟩ := h
  obtain ⟨F, hF⟩ := family (fun t : unitInterval × Circle => p t.1) Prod.snd
    (cp.comp continuous_fst) continuous_snd (fun t => u t.1)
  apply winding_homotopy
  refine ⟨⟨F, fun w => Units.ext ?_, fun w => Units.ext ?_⟩⟩
  · refine (hF (0,w)).trans ?_
    simp only [p0]
    exact (padDet a i w).symm
  · refine (hF (1,w)).trans ?_
    simp only [p1]
    exact (padDet b j w).symm

lemma windZ : winding unitEmbedding = 1 := by
  have e : unitEmbedding = powerLoop 1 := by
    apply ContinuousMap.ext
    intro w
    change Circle.toUnits w = Circle.toUnits (w ^ (1 : ℤ))
    rw [zpow_one]
  rw [e, winding_power]

lemma descent (L : StableOperations.Spec.UnitaryLaws B)
    (G : Picture B B L (fun x => IsUnit x)) :
    letI := L.group
    ∃ W : K1 B →+ ℤ, ∀ {n} (x : Mat B n) (b : IsUnit x) (f : Loop),
      Det x f → W (G.cls x b) = winding f := by
  let := L.group
  have rep (a : K1 B) : ∃ f : Loop, ∃ (n : ℕ) (x : Mat B n) (b : IsUnit x),
      G.cls x b = a ∧ Det x f := by
    obtain ⟨n,x,b,rfl⟩ := G.onto a
    obtain ⟨f,h⟩ := existsDet x b
    exact ⟨f,n,x,b,rfl,h⟩
  let W := fun a => winding (rep a).choose
  have hw {n} (x : Mat B n) (b : IsUnit x) (f : Loop) (hf : Det x f) :
      W (G.cls x b) = winding f := by
    obtain ⟨m,y,c,e,h⟩ := (rep (G.cls x b)).choose_spec
    exact stable h hf ((G.eq_iff c b).mp e)
  refine ⟨AddMonoidHom.mk' W ?_, @hw⟩
  intro a b
  obtain ⟨m,x,c,rfl⟩ := G.onto a
  obtain ⟨n,y,d,rfl⟩ := G.onto b
  obtain ⟨u,e⟩ := G.sum c d
  obtain ⟨f,hf⟩ := existsDet x c
  obtain ⟨g,hg⟩ := existsDet y d
  obtain ⟨h,hh⟩ := existsDet _ u
  rw [← e, hw _ u h hh, hw _ c f hf, hw _ d g hg]
  exact additive hf hg hh

lemma coordAux (cg : CircleGroups.Spec.circleGroups)
    (ord : InvertiblePicture.Spec.ordinary.{0}) : WindingCoordinate.Spec.coordinate := by
  obtain ⟨p,r,g,e₀,e,_,y,u,ey,hy⟩ := cg
  let := k1GroupWith g B
  obtain ⟨F,G,hG⟩ := ord B (Classical.choice (g B))
  have compat {n} {x : AugMat B n} (v : RelativeUnitary B x) :
      let z := amplify (fun a : Star.Spec.ForcedUnitization B => a.snd + a.fst • (1 : B)) x
      ∃ b : IsUnit z, G.cls z b = Quot.mk (StableUnitaryPath B) ⟨n,x,v⟩ := by
    obtain ⟨_,b,h,k⟩ := hG v
    exact ⟨b,k.trans h⟩
  let z := amplify (fun a : Star.Spec.ForcedUnitization B => a.snd + a.fst • (1 : B)) y
  obtain ⟨b,hb⟩ := compat u
  have hz (w : Circle) : z 0 0 w = (w : ℂ) := by
    change (y 0 0).snd w + (y 0 0).fst * 1 = _
    rw [mul_one, hy]
  have dz : Det z unitEmbedding := by
    intro w
    rw [Matrix.det_fin_one]
    exact (hz w).symm
  have ez : G.cls z b = e 1 := hb.trans ey.symm
  refine ⟨g,G,e,@compat,⟨z,b,hz,ez,dz,windZ⟩,?_⟩
  obtain ⟨W, hw⟩ := descent _ G
  have one : W (e 1) = 1 := by rw [← ez, hw _ b _ dz, windZ]
  have we (k : ℤ) : W (e k) = k := by
    calc
      W (e k) = W (e (k • (1 : ℤ))) := by simp
      _ = k := by rw [map_zsmul, map_zsmul, one]; simp
  intro n x c
  refine ⟨existsDet x c, fun f hf => ?_⟩
  obtain ⟨k,hk⟩ := e.surjective (G.cls x c)
  rw [← hw _ c f hf, ← hk, we]

theorem coordinate : WindingCoordinate.Spec.coordinate :=
  coordAux CircleGroups.circleGroups InvertiblePicture.ordinary

end IndexGeometry.AN10.WindingCoordinate
