import N64AlgLength

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {z : Tilt p} {n : ℕ} {ι : Type} [Fintype ι]
variable {U V : Submodule (Trunc p z n) (ι → (Trunc p z n))}

variable {X : Type} [AddCommGroup X] [Module (Trunc p z n) X]
variable {W : Type} [AddCommGroup W] [Module (Trunc p z n) W]

omit [Fintype ι] in
/-- A presentation of the preimage by a kernel in U × X. -/
theorem graph_exact (f : X →ₗ[(Trunc p z n)] (ι → Trunc p z n))
    (i : W →ₗ[(Trunc p z n)] X) (hi : Function.Injective i)
    (e : LinearMap.range i = U.comap f) :
    ∃ a : W →ₗ[(Trunc p z n)] (U × X),
    ∃ b : (U × X) →ₗ[(Trunc p z n)] (U ⊔ LinearMap.range f : Submodule _ _),
      (∀ w, (a w).2 = i w) ∧ Function.Injective a ∧ LinearMap.range a = LinearMap.ker b ∧
      Function.Surjective b := by
  let j : W →ₗ[(Trunc p z n)] U :=
    (f.comp i).codRestrict U (fun w => (show i w ∈ U.comap f from e ▸ ⟨w,rfl⟩))
  let k := LinearMap.coprod U.subtype (-f)
  let M := U ⊔ LinearMap.range f
  have hk (x : U × X) : k x = x.1.val - f x.2 := sub_eq_add_neg _ _ |>.symm
  let b := k.codRestrict M (fun x => by
    rw [hk]
    exact M.sub_mem (show x.1.val ∈ M from (show U ≤ M from le_sup_left) x.1.property)
      (show f x.2 ∈ M from (show LinearMap.range f ≤ M from le_sup_right) (LinearMap.mem_range_self f _)))
  refine ⟨j.prod i,b,fun _ => rfl,fun _ _ h => hi (congrArg Prod.snd h),?_,?_⟩
  · ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨w,rfl⟩
      apply Subtype.ext
      change k (j w,i w) = 0
      rw [hk]
      exact sub_self _
    · intro h
      have hx : x.1.val = f x.2 := sub_eq_zero.mp ((hk x).symm.trans (congrArg Subtype.val h))
      have h2 : x.2 ∈ LinearMap.range i := by
        rw [e,Submodule.mem_comap,← hx]
        exact x.1.property
      obtain ⟨w,hw⟩ := h2
      refine ⟨w,Prod.ext (Subtype.ext ?_) hw⟩
      exact (congrArg f hw).trans hx.symm
  · rintro ⟨y,hy⟩
    obtain ⟨u,hu,v,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨(⟨u,hu⟩,-x),Subtype.ext ?_⟩
    change k (⟨u,hu⟩,-x) = u + f x
    rw [hk]
    simp

theorem graph_fg [Module.Finite (Trunc p z n) X] (hz : z ≠ 0) (hu : U.FG)
    (f : X →ₗ[(Trunc p z n)] (ι → Trunc p z n)) : (U.comap f).FG := by
  obtain ⟨a,b,ha,_,he,hb⟩ := graph_exact f (U.comap f).subtype
    (U.comap f).injective_subtype (Submodule.range_subtype _)
  have := (coherent_power p z n ι hz).2 U hu
  have := (coherent_power p z n ι hz).2 _ (hu.sup (Submodule.fg_range f))
  have hg := (Module.FinitePresentation.fg_ker b hb).map (LinearMap.snd _ _ _)
  rw [← he,← LinearMap.range_comp,show (LinearMap.snd _ _ _).comp a =
    (U.comap f).subtype from LinearMap.ext ha,Submodule.range_subtype] at hg
  exact hg

theorem graph_length [Module.FinitePresentation (Trunc p z n) X]
    [Module.FinitePresentation (Trunc p z n) W] (hz : z ≠ 0) (hu : U.FG)
    (f : X →ₗ[(Trunc p z n)] (ι → Trunc p z n))
    (i : W →ₗ[(Trunc p z n)] X) (hi : Function.Injective i)
    (e : LinearMap.range i = U.comap f) :
    dlength p z n U + dlength p z n X =
      dlength p z n W + dlength p z n (U ⊔ LinearMap.range f : Submodule _ _) := by
  have := (coherent_power p z n ι hz).2 U hu
  have := (coherent_power p z n ι hz).2 _ (hu.sup (Submodule.fg_range f))
  obtain ⟨a,b,_,ha,he,hb⟩ := graph_exact f i hi e
  have h := additivity p z n hz U (U × X) X (LinearMap.inl ..) (LinearMap.snd ..)
    LinearMap.inl_injective (LinearMap.range_inl ..) LinearMap.snd_surjective
  exact h.symm.trans (additivity p z n hz _ _ _ a b ha he hb)

end
end Erdos366.Drop
