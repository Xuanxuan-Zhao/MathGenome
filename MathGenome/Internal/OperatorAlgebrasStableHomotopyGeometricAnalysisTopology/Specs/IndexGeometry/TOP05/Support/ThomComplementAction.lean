import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IntegralBordism

noncomputable section
namespace IndexGeometry.TOP05.IntegralBordism
open StructuredBordismSpec OrthogonalSpec ConvolutionSpec
open scoped OnePoint RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
namespace Paired
def origin (m : ℕ) : V m ≃ₜ Total 0 m where
  toFun v := ⟨LinearMap.isometryOfInner (0 : V 0 →ₗ[ℝ] V m)
    (by intro x y; rw [Subsingleton.elim x 0]; simp),v,by
      intro x; rw [Subsingleton.elim x 0]; simp⟩
  invFun p := p.vec
  left_inv _ := rfl
  right_inv p := by
    apply closed_coords.injective
    refine Prod.ext ?_ rfl
    funext x
    rw [Subsingleton.elim x 0]
    exact (map_zero p.emb).symm
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_induced_dom
    (f := fun p : Total 0 m => ((p.emb : V 0 → V m),p.vec))).snd
end Paired
namespace LoopThom
variable {a b c d : ℕ}
/-- A real isometric embedding with both real and imaginary complementary vectors. -/
def perpendicular (a b : ℕ) : Set (Total a b × V b) :=
  {p | ∀ x, ⟪p.2,p.1.emb x⟫ = 0}

abbrev Doubled (a b : ℕ) := ↥(perpendicular a b)

def restore (D : Doubled a b) (v : V a) : V b := D.val.2 + D.val.1.emb v

def composeTotal (q : Total b c) (p : Total a b) : Total a c :=
  ⟨q.emb.comp p.emb,q.vec + q.emb p.vec,fun x => by
    change ⟪q.vec + q.emb p.vec, q.emb (p.emb x)⟫ = 0
    rw [inner_add_left,q.perp,q.emb.inner_map_map,p.perp,add_zero]⟩

private lemma splitVector (x : V (a+b)) : ∃ (y : V a) (z : V b), x = joinV y z :=
  ⟨(split a b x).ofLp.1,(split a b x).ofLp.2,((split a b).symm_apply_apply x).symm⟩

def sumTotal (p : Total a b) (q : Total c d) : Total (a+c) (b+d) :=
  ⟨(split b d).symm.toLinearIsometry.comp
    ((OrthogonalSpec.block p.emb q.emb).comp (split a c).toLinearIsometry),
    joinV p.vec q.vec,fun x => by
      obtain ⟨u,v,rfl⟩ := splitVector x
      change ⟪joinV p.vec q.vec, (split b d).symm
        (OrthogonalSpec.block p.emb q.emb (split a c (joinV u v)))⟫ = 0
      unfold joinV
      rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.inner_map_map,
        WithLp.prod_inner_apply]
      exact (congrArg₂ (· + ·) (p.perp u) (q.perp v)).trans (add_zero _)⟩

lemma sum_emb (p : Total a b) (q : Total c d) (u : V a) (v : V c) :
    (sumTotal p q).emb (joinV u v) = joinV (p.emb u) (q.emb v) := by
  change (split b d).symm (OrthogonalSpec.block p.emb q.emb (split a c (joinV u v))) = _
  unfold joinV
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

def compD (E : Doubled b c) (D : Doubled a b) : Doubled a c :=
  ⟨(composeTotal E.val.1 D.val.1,restore E D.val.2),fun x => by
    change ⟪E.val.2 + E.val.1.emb D.val.2,E.val.1.emb (D.val.1.emb x)⟫ = 0
    rw [inner_add_left,E.property,E.val.1.emb.inner_map_map,D.property,add_zero]⟩

def sumD (D : Doubled a b) (E : Doubled c d) : Doubled (a+c) (b+d) :=
  ⟨(sumTotal D.val.1 E.val.1,joinV D.val.2 E.val.2),fun x => by
    obtain ⟨u,v,rfl⟩ := splitVector x
    change ⟪joinV D.val.2 E.val.2,(sumTotal D.val.1 E.val.1).emb (joinV u v)⟫ = 0
    rw [sum_emb]
    unfold joinV
    rw [LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]
    exact (congrArg₂ (· + ·) (D.property u) (E.property v)).trans (add_zero _)⟩

def complexOrigin (v w : V a) : Doubled 0 a :=
  ⟨(Paired.origin a v,w),fun x => by
    change ⟪w,(Paired.origin a v).emb x⟫ = 0
    rw [Subsingleton.elim x 0,map_zero,inner_zero_right]⟩

def noImag (p : Total a b) : Doubled a b :=
  ⟨(p,0),fun _ => inner_zero_left _⟩

/-- Complement action before taking imaginary loops. -/
structure Extension (T : Thom) where
  lift : ∀ {a b}, OnePoint (Doubled a b) → T.A.level a → T.A.level b
  cont : ∀ a b, Continuous (fun p : OnePoint (Doubled a b) × T.A.level a => lift p.1 p.2)
  infinity : ∀ a b x, lift (a := a) (b := b) ∞ x = T.A.pt b
  based : ∀ {a b} (i : OnePoint (Doubled a b)), lift i (T.A.pt a) = T.A.pt b
  comp : ∀ {a b c} (E : Doubled b c) (D : Doubled a b) x,
    lift (OnePoint.some (compD E D)) x = lift (OnePoint.some E) (lift (OnePoint.some D) x)
  sum : ∀ {a b c d} (D : Doubled a b) (E : Doubled c d) x y,
    lift (OnePoint.some (sumD D E)) (T.R.mul _ _ x y) =
    T.R.mul _ _ (lift (OnePoint.some D) x) (lift (OnePoint.some E) y)
  perm : ∀ {a b} (p : Total a b) (e : Fin a ≃ Fin b),
    (∀ v : V a, ∃ t : Total a b, OnePoint.some p = OnePoint.some t ∧ t.vec + t.emb v = (WithLp.toLp 2 (v.ofLp ∘ e.symm) : V b)) → ∀ x, lift (OnePoint.some (noImag p)) x = T.R.act e x
  origin : ∀ a (v w : V a), lift (OnePoint.some (complexOrigin v w)) (T.R.η 0 (OnePoint.some 0)) =
    T.R.η a (OnePoint.some (fun k => (⟨v k,w k⟩ : ℂ)))

end LoopThom
def extensionStatement : Prop := ∃ T : Thom, Nonempty (LoopThom.Extension T)
def complexContStatement : Prop :=
  ∀ {B : Type} [TopologicalSpace B] {f g : B → ℝ},
    Continuous f → Continuous g → Continuous (fun b => (⟨f b,g b⟩ : ℂ))
end IndexGeometry.TOP05.IntegralBordism
