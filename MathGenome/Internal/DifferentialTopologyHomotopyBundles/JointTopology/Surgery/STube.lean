import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STube

namespace JointTopology.STube
open TubeData
noncomputable section
universe u v w z
def SmoothOnOpen : TubeContracts.SmoothOnOpenType.{u,v} := @TubeData.SmoothOnOpen.{u,v}
def normSq : TubeContracts.normSqType.{u,w,z} := @TubeData.normSq.{u,w,z}
def disk : TubeContracts.diskType.{u,w,z} := @TubeData.disk.{u,w,z}
def Tube : TubeContracts.TubeType.{u,v,w,z} := @TubeData.Tube.{u,v,w,z}
def pi : TubeContracts.piType.{u,v,w,z} := @TubeData.Tube.pi.{u,v,w,z}
def rho : TubeContracts.rhoType.{u,v,w,z} := @TubeData.Tube.rho.{u,v,w,z}

theorem containsCenter : TubeData.containsCenter.{u,v,w,z} := by
  intro n m r a b A M _ _ S T ι E _ _ _ B i g t
  have hz (x : A) : (⟨x, 0⟩ : Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)
      ∈ TubeData.disk g t.radius := by
    change g.form x 0 0 < (t.radius x)^2
    rw [map_zero]
    exact pow_pos (t.positive x) _
  constructor
  · rintro _ ⟨x,rfl⟩
    rw [← t.zero x (hz x)]
    exact Subtype.property _
  · intro x h
    have he : (⟨i x,h⟩ : t.domain) = t.chart ⟨⟨x,0⟩,hz x⟩ :=
      Subtype.ext (t.zero x (hz x)).symm
    unfold TubeData.Tube.pi TubeData.Tube.rho
    rw [he, t.chart.symm_apply_apply]
    exact ⟨rfl, show g.form x 0 0 = 0 by rw [map_zero]⟩

theorem restriction : TubeData.restriction.{u,v,w,z} := by
  intro n m r a b A M _ _ S T ι E _ _ _ B i g t s hs hle ho
  have sub : TubeData.disk g s ⊆ TubeData.disk g t.radius :=
    fun p hp => lt_of_lt_of_le hp (pow_le_pow_left₀ (hs p.proj).le (hle p.proj) 2)
  let V : Set M := {y | ∃ h : y ∈ t.domain,
    (t.chart.symm ⟨y,h⟩).val ∈ TubeData.disk g s}
  have vo : IsOpen V := by
    have eq : V = Subtype.val '' ((fun y : t.domain => (t.chart.symm y).val) ⁻¹'
        TubeData.disk g s) := by
      ext y
      constructor
      · rintro ⟨h,hp⟩
        exact ⟨⟨y,h⟩,hp,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p.property,hp⟩
    rw [eq]
    exact t.open_domain.isOpenMap_subtype_val _
      (ho.preimage (continuous_subtype_val.comp t.chart.symm.continuous))
  let j : TubeData.disk g s → TubeData.disk g t.radius := Set.inclusion sub
  let k : V → t.domain := Set.inclusion (fun _ h => h.choose)
  have jf (p : TubeData.disk g s) : (t.chart (j p)).val ∈ V := by
    refine ⟨(t.chart (j p)).property, ?_⟩
    change (t.chart.symm (t.chart (j p))).val ∈ TubeData.disk g s
    rw [t.chart.symm_apply_apply]
    exact p.property
  have kb (y : V) : (t.chart.symm (k y)).val ∈ TubeData.disk g s := y.property.choose_spec
  let e : TubeData.disk g s ≃ₜ V :=
    { toFun := fun p => ⟨(t.chart (j p)).val,jf p⟩
      invFun := fun y => ⟨(t.chart.symm (k y)).val,kb y⟩
      left_inv := by
        intro p
        apply Subtype.ext
        exact congrArg (fun x : TubeData.disk g t.radius => x.val) (t.chart.symm_apply_apply (j p))
      right_inv := by
        intro y
        apply Subtype.ext
        exact congrArg (fun x : t.domain => x.val) (t.chart.apply_symm_apply (k y))
      continuous_toFun := (continuous_subtype_val.comp
        (t.chart.continuous.comp (continuous_inclusion sub))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (t.chart.symm.continuous.comp (show Continuous k from continuous_inclusion _))).subtype_mk _ }
  let q : TubeData.Tube S T i g :=
    { center := t.center
      ambient := t.ambient
      embedded := t.embedded
      radius := s
      positive := hs
      open_disk := ho
      domain := V
      open_domain := vo
      chart := e
      forward := by
        intro p
        obtain ⟨F,hF,h⟩ := t.forward (j p)
        exact ⟨F,hF,fun x => h (j x)⟩
      backward := by
        intro y
        obtain ⟨F,hF,h⟩ := t.backward (k y)
        exact ⟨F,hF,fun x => h (k x)⟩
      zero := fun x h => t.zero x (sub h) }
  exact ⟨q,rfl,fun _ => Iff.rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

end
end JointTopology.STube
